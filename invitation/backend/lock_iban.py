#!/usr/bin/env python3
"""Encrypts the bank details for the invitation and prints the link to send to guests.

Run it on your own computer, from the invitation folder:

    python3 backend/lock_iban.py

It asks for the IBAN, the account holder and the SWIFT/BIC, and writes them,
encrypted, into script.js. The key is only in the link it prints, so keep that
link, and never put it in the repository.
"""

import json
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
SETTING = re.compile(r"const LOCKED_BANK = '([0-9a-f]*)';")


def is_valid_iban(iban):
    """The standard IBAN check, which catches mistyped and swapped characters."""
    if not re.fullmatch(r'[A-Z]{2}[0-9]{2}[A-Z0-9]{11,30}', iban):
        return False
    return int(''.join(str(int(c, 36)) for c in iban[4:] + iban[:4])) % 97 == 1


def main():
    script = SCRIPT.read_text(encoding='utf-8')
    settings = SETTING.findall(script)
    if len(settings) != 1:
        raise SystemExit('Could not find the LOCKED_BANK line in script.js. Nothing was changed.')

    iban = re.sub(r'\s', '', input('IBAN: ')).upper()
    if not is_valid_iban(iban):
        raise SystemExit('That is not a valid IBAN, so there may be a typo. Nothing was changed.')

    name = ' '.join(input('Account holder, exactly as the bank has it: ').split())
    if not name:
        raise SystemExit('The account holder is missing. Nothing was changed.')

    # A SWIFT/BIC is 4 letters for the bank, 2 for its country, 2 letters or
    # digits for the place and, sometimes, 3 more for the branch.
    bic = re.sub(r'\s', '', input('SWIFT/BIC: ')).upper()
    if not re.fullmatch(r'[A-Z]{6}[A-Z0-9]{2}([A-Z0-9]{3})?', bic):
        raise SystemExit('That is not a valid SWIFT/BIC: it has 8 or 11 letters and digits. Nothing was changed.')
    if bic[4:6] != iban[:2]:
        raise SystemExit(f'That SWIFT/BIC is for a bank in {bic[4:6]}, but the IBAN is from {iban[:2]}, '
                         'so one of them may have a typo. Nothing was changed.')

    old_link = input('Link that guests already have (press Enter if none): ').strip()
    if old_link:
        found = re.search(r'#.*?([0-9a-f]{32})', old_link.lower())
        if not found:
            raise SystemExit('That link has no key at the end. Nothing was changed.')
        key = bytes.fromhex(found[1])
    else:
        key = secrets.token_bytes(16)

    details = {
        'name': name,
        'iban': ' '.join(iban[i:i + 4] for i in range(0, len(iban), 4)),
        'bic': bic,
    }
    nonce = secrets.token_bytes(12)
    plain = json.dumps(details, ensure_ascii=False).encode()
    locked = (nonce + AESGCM(key).encrypt(nonce, plain, None)).hex()
    SCRIPT.write_text(SETTING.sub(f"const LOCKED_BANK = '{locked}';", script), encoding='utf-8')

    print('\nEncrypted into script.js:')
    print(f'    Account holder  {details["name"]}')
    print(f'    IBAN            {details["iban"]}')
    print(f'    SWIFT/BIC       {details["bic"]}')
    print(f'\nSend guests this link, and keep a copy of it:\n\n    {PAGE}#{key.hex()}\n')
    if settings[0] and not old_link:
        print('Links you sent before this one still open the invitation, but no longer show the bank details.\n')


if __name__ == '__main__':
    main()
