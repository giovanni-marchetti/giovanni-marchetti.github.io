#!/usr/bin/env python3
"""Encrypts the IBAN for the invitation and prints the link to send to guests.

Run it on your own computer, from the invitation folder:

    python3 backend/lock_iban.py

It writes the encrypted IBAN into script.js. The key is only in the link it
prints, so keep that link, and never put it in the repository.
"""

import re
import secrets
from pathlib import Path

try:
    from cryptography.hazmat.primitives.ciphers.aead import AESGCM
except ImportError:
    raise SystemExit('First install the encryption library:  pip install cryptography')

# Where the invitation is online. Change this if you publish it somewhere else.
PAGE = 'https://giovanni-marchetti.github.io/invitation/'

SCRIPT = Path(__file__).resolve().parent.parent / 'script.js'
SETTING = re.compile(r"const LOCKED_IBAN = '([0-9a-f]*)';")


def is_valid(iban):
    """The standard IBAN check, which catches mistyped and swapped characters."""
    if not re.fullmatch(r'[A-Z]{2}[0-9]{2}[A-Z0-9]{11,30}', iban):
        return False
    return int(''.join(str(int(c, 36)) for c in iban[4:] + iban[:4])) % 97 == 1


def main():
    script = SCRIPT.read_text(encoding='utf-8')
    settings = SETTING.findall(script)
    if len(settings) != 1:
        raise SystemExit('Could not find the LOCKED_IBAN line in script.js. Nothing was changed.')

    iban = re.sub(r'\s', '', input('IBAN: ')).upper()
    if not is_valid(iban):
        raise SystemExit('That is not a valid IBAN, so there may be a typo. Nothing was changed.')

    old_link = input('Link that guests already have (press Enter if none): ').strip()
    if old_link:
        found = re.search(r'#.*?([0-9a-f]{32})', old_link.lower())
        if not found:
            raise SystemExit('That link has no key at the end. Nothing was changed.')
        key = bytes.fromhex(found[1])
    else:
        key = secrets.token_bytes(16)

    shown = ' '.join(iban[i:i + 4] for i in range(0, len(iban), 4))
    nonce = secrets.token_bytes(12)
    locked = (nonce + AESGCM(key).encrypt(nonce, shown.encode(), None)).hex()
    SCRIPT.write_text(SETTING.sub(f"const LOCKED_IBAN = '{locked}';", script), encoding='utf-8')

    print(f'\nEncrypted into script.js: {shown}')
    print(f'\nSend guests this link, and keep a copy of it:\n\n    {PAGE}#{key.hex()}\n')
    if settings[0] and not old_link:
        print('Links you sent before this one still open the invitation, but no longer show the IBAN.\n')


if __name__ == '__main__':
    main()
