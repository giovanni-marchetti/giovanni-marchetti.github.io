/* Serena & Giovanni · wedding invitation */
(() => {
  'use strict';

  /* ------------------------------------------------------------------------
     RSVP SETTINGS
     Paste the URL of your Google Apps Script web app between the quotes.
     It looks like https://script.google.com/macros/s/…/exec
     (README.md, "Collecting the replies", explains how to get one.)
     ------------------------------------------------------------------------ */
  const RSVP_ENDPOINT = 'https://script.google.com/macros/s/AKfycbzhqvHEZwAY2RDvFh_qplZHk_FJyKgFR-QSlXFImqp8irA_uWrlSBN9Kq3o9hhS6o8F/exec';

  /* ------------------------------------------------------------------------
     BANK DETAILS
     The IBAN, the account holder and the SWIFT/BIC, encrypted. Do not type
     them here: anyone can read this file. Run backend/lock_iban.py instead.
     It fills in this line and prints the link for guests, which has the key
     at the end. (README.md, "Bank details", explains how it works.)
     ------------------------------------------------------------------------ */
  const LOCKED_BANK = '5d713bca5d1b7c63721f1157d99e24b38308a04b0ed63fb0f252d18f437356f4425f96f30446cc0f97e6c0eee75fafa0767c7457f6a1adab6f4a04269d1da9fe8f1d86cc63e5c631a4d2128092dc04c7ee26ddf135fbccb6a2a83e9ba87686d8cfe0f6078c576eff56c68118b1621e9b353402b6248781ec14785753f1915360b12b';

  const root = document.documentElement;
  const card = document.getElementById('card');
  const sheet = document.getElementById('sheet');
  const reducedMotion = window.matchMedia('(prefers-reduced-motion: reduce)');

  /* ------------------------------------------------------------------------
     Opening the card
     ------------------------------------------------------------------------ */

  const AJAR_MS = 400;     // doors crack open
  const SWING_MS = 1400;   // doors swing wide and fade
  let peekTimer = 0;

  // Now and then the doors open a crack, to hint that the card can be opened.
  function peek() {
    if (card.dataset.state !== 'closed' || reducedMotion.matches || document.hidden) return;
    card.classList.add('is-peeking');
    setTimeout(() => card.classList.remove('is-peeking'), 950);
  }

  function openCard() {
    if (card.dataset.state !== 'closed') return;
    clearInterval(peekTimer);
    card.classList.remove('is-peeking');

    if (reducedMotion.matches) {
      card.dataset.state = 'opening';
      releaseSheet(false);
      setTimeout(finishOpening, 550);
      return;
    }

    card.dataset.state = 'ajar';
    setTimeout(() => {
      card.dataset.state = 'opening';
      scatterMotes();
    }, AJAR_MS);
    setTimeout(() => releaseSheet(true), AJAR_MS + 980);
    setTimeout(finishOpening, AJAR_MS + SWING_MS);
  }

  function finishOpening() {
    card.dataset.state = 'open';
    document.getElementById('names').focus({ preventScroll: true });
  }

  // While closed, the inside is cut to the size of the cover. Let it grow to
  // its full length once the doors are out of the way.
  function releaseSheet(animate) {
    const from = sheet.offsetHeight;
    sheet.classList.add('is-free');
    const to = sheet.offsetHeight;
    if (!animate || to - from < 2) return;

    let settled = false;
    const settle = () => {
      if (settled) return;
      settled = true;
      sheet.style.transition = '';
      sheet.style.height = '';
      sheet.style.overflow = '';
    };

    sheet.style.overflow = 'hidden';
    sheet.style.height = from + 'px';
    void sheet.offsetHeight; // apply the starting height before animating
    sheet.style.transition = 'height 950ms cubic-bezier(0.22, 0.8, 0.24, 1)';
    sheet.style.height = to + 'px';
    sheet.addEventListener('transitionend', (event) => {
      if (event.target === sheet && event.propertyName === 'height') settle();
    });
    setTimeout(settle, 1300);
  }

  // Specks of golden light drifting out from between the doors.
  function scatterMotes() {
    const width = card.offsetWidth;
    const height = width * 1.4;
    const box = document.createElement('div');
    box.className = 'motes';
    box.setAttribute('aria-hidden', 'true');

    for (let i = 0; i < 30; i++) {
      const mote = document.createElement('span');
      mote.className = 'mote';
      mote.style.left = 50 + (Math.random() - 0.5) * 34 + '%';
      mote.style.top = 18 + Math.random() * 62 + '%';
      mote.style.setProperty('--s', ((4 + Math.random() * 9) * width / 360).toFixed(1) + 'px');
      mote.style.setProperty('--x', ((Math.random() - 0.5) * width * 1.5).toFixed(0) + 'px');
      mote.style.setProperty('--y', (-(0.12 + Math.random() * 0.5) * height).toFixed(0) + 'px');
      mote.style.setProperty('--t', (2.4 + Math.random() * 2.2).toFixed(2) + 's');
      mote.style.setProperty('--d', (Math.random() * 0.7).toFixed(2) + 's');
      box.appendChild(mote);
    }

    card.appendChild(box);
    setTimeout(() => box.remove(), 6000);
  }

  document.getElementById('open').addEventListener('click', openCard);
  setTimeout(peek, 1500);
  peekTimer = setInterval(peek, 5200);

  /* ------------------------------------------------------------------------
     Collapsible sections
     ------------------------------------------------------------------------ */

  document.querySelectorAll('.fold__toggle').forEach((toggle) => {
    toggle.addEventListener('click', () => {
      const open = toggle.getAttribute('aria-expanded') !== 'true';
      toggle.setAttribute('aria-expanded', String(open));
      toggle.closest('.fold').classList.toggle('is-open', open);
    });
  });

  /* ------------------------------------------------------------------------
     Bank details: shown only when the link ends with the key (…/#key)
     ------------------------------------------------------------------------ */

  const unlockedGifts = document.getElementById('gifts-unlocked');

  function fromHex(hex) {
    return Uint8Array.from(hex.match(/../g), (pair) => parseInt(pair, 16));
  }

  async function unlockBank() {
    const key = location.hash.match(/[0-9a-f]{32}/i);
    if (!key || !LOCKED_BANK) return;
    try {
      const locked = fromHex(LOCKED_BANK);
      const aes = await crypto.subtle.importKey('raw', fromHex(key[0]), 'AES-GCM', false, ['decrypt']);
      const plain = await crypto.subtle.decrypt({ name: 'AES-GCM', iv: locked.slice(0, 12) }, aes, locked.slice(12));
      showBank(JSON.parse(new TextDecoder().decode(plain)));
    } catch (error) {
      // Not the right key: the page keeps saying "just ask us".
    }
  }

  function showBank(bank) {
    if (!unlockedGifts.isConnected) return; // already shown
    unlockedGifts.replaceWith(unlockedGifts.content);
    document.getElementById('gifts-locked').remove();

    document.getElementById('bank-name').textContent = bank.name;
    document.getElementById('bank-iban').textContent = bank.iban;
    document.getElementById('bank-bic').textContent = bank.bic;

    // Each Copy button copies the code just before it, without the spaces,
    // which some banks' forms do not accept in an IBAN.
    document.querySelectorAll('.bank__copy').forEach((button) => {
      const value = button.previousElementSibling;
      const text = value.textContent.replace(/\s/g, '');
      button.addEventListener('click', () => copy(text, value, button));
    });
  }

  async function copy(text, value, button) {
    let copied = false;
    try {
      await navigator.clipboard.writeText(text);
      copied = true;
    } catch (error) {
      // Older browsers: select the text and try the old copy command. If even
      // that fails, the text stays selected, ready to be copied by hand.
      selectText(value);
      try { copied = document.execCommand('copy'); } catch (ignored) { copied = false; }
    }
    // Only the visible word changes. The hidden words after it tell screen
    // readers which detail the button copies.
    const word = button.firstChild;
    word.nodeValue = copied ? 'Copied!' : 'Selected';
    button.classList.add('is-done');
    setTimeout(() => {
      word.nodeValue = 'Copy';
      button.classList.remove('is-done');
    }, 2200);
  }

  function selectText(element) {
    const range = document.createRange();
    range.selectNodeContents(element);
    const selection = window.getSelection();
    selection.removeAllRanges();
    selection.addRange(range);
  }

  unlockBank();
  window.addEventListener('hashchange', unlockBank);

  /* ------------------------------------------------------------------------
     RSVP
     ------------------------------------------------------------------------ */

  const dialog = document.getElementById('rsvp');
  const form = document.getElementById('rsvp-form');
  const donePanel = document.getElementById('rsvp-done');
  const sendButton = document.getElementById('rsvp-send');
  const formError = document.getElementById('form-error');
  const choiceError = document.getElementById('e-attending');
  const nameError = document.getElementById('e-name');
  const rsvpButton = document.getElementById('rsvp-open');
  const canShowModal = typeof dialog.showModal === 'function';

  let sending = false;
  let pressedBackdrop = false;

  if (!canShowModal) dialog.classList.add('is-polyfilled');

  function openDialog() {
    form.hidden = false;
    donePanel.hidden = true;
    formError.hidden = true;
    if (canShowModal) dialog.showModal();
    else dialog.setAttribute('open', '');
    root.classList.add('has-dialog');
  }

  function closeDialog() {
    if (!dialog.open || dialog.classList.contains('is-closing')) return;
    dialog.classList.add('is-closing');
    setTimeout(() => {
      dialog.classList.remove('is-closing');
      if (canShowModal) dialog.close();
      else dialog.removeAttribute('open');
      root.classList.remove('has-dialog');
      rsvpButton.focus({ preventScroll: true });
    }, reducedMotion.matches ? 0 : 170);
  }

  rsvpButton.addEventListener('click', openDialog);
  dialog.querySelectorAll('[data-close]').forEach((button) => button.addEventListener('click', closeDialog));
  dialog.addEventListener('cancel', (event) => { event.preventDefault(); closeDialog(); });
  dialog.addEventListener('close', () => root.classList.remove('has-dialog'));

  // A click on the dimmed area around the box closes it.
  dialog.addEventListener('pointerdown', (event) => { pressedBackdrop = event.target === dialog; });
  dialog.addEventListener('click', (event) => {
    if (event.target === dialog && pressedBackdrop) closeDialog();
    pressedBackdrop = false;
  });

  function validate() {
    const name = form.elements.name;
    const hasName = name.value.trim() !== '';
    const hasChoice = form.elements.attending.value !== '';

    name.setAttribute('aria-invalid', String(!hasName));
    nameError.hidden = hasName;
    choiceError.hidden = hasChoice;

    if (!hasName) name.focus();
    else if (!hasChoice) form.querySelector('input[name="attending"]').focus();
    return hasName && hasChoice;
  }

  form.elements.name.addEventListener('input', () => {
    form.elements.name.removeAttribute('aria-invalid');
    nameError.hidden = true;
  });

  form.addEventListener('change', (event) => {
    if (event.target.name === 'attending') choiceError.hidden = true;
  });

  async function sendReply(data) {
    if (!RSVP_ENDPOINT) throw new Error('not-configured');

    const controller = new AbortController();
    const timer = setTimeout(() => controller.abort(), 20000);
    try {
      // A plain form post: no custom headers, so the browser sends it to
      // Google without a CORS "preflight" (which Apps Script cannot answer).
      const response = await fetch(RSVP_ENDPOINT, { method: 'POST', body: data, signal: controller.signal });
      const result = await response.json();
      if (!response.ok || !result || result.ok !== true) throw new Error('rejected');
    } finally {
      clearTimeout(timer);
    }
  }

  function describeError(error) {
    if (error && error.message === 'not-configured') {
      return 'The RSVP form isn’t connected to a spreadsheet yet. (If this is your site: see “Collecting the replies” in README.md.)';
    }
    if (navigator.onLine === false) {
      return 'You seem to be offline. Check your connection and try again.';
    }
    return 'Hmm, that didn’t go through. Please try again in a moment, or just tell us in person!';
  }

  function celebrate() {
    const colours = ['#c15116', '#dc9105', '#7f9458', '#fce19f', '#5f7b46', '#f3d997'];
    const box = document.createElement('div');
    box.className = 'confetti';
    box.setAttribute('aria-hidden', 'true');

    for (let i = 0; i < 70; i++) {
      const piece = document.createElement('i');
      const round = Math.random() < 0.3;
      const width = 6 + Math.random() * 7;
      piece.style.setProperty('--l', (Math.random() * 100).toFixed(1) + 'vw');
      piece.style.setProperty('--w', width.toFixed(1) + 'px');
      piece.style.setProperty('--h', (round ? width : width * (0.4 + Math.random() * 0.5)).toFixed(1) + 'px');
      piece.style.setProperty('--r', round ? '50%' : '2px');
      piece.style.setProperty('--c', colours[i % colours.length]);
      piece.style.setProperty('--x', ((Math.random() - 0.5) * 30).toFixed(1) + 'vw');
      piece.style.setProperty('--a', ((Math.random() - 0.5) * 1440).toFixed(0) + 'deg');
      piece.style.setProperty('--t', (2.2 + Math.random() * 2).toFixed(2) + 's');
      piece.style.setProperty('--d', (Math.random() * 0.6).toFixed(2) + 's');
      box.appendChild(piece);
    }

    // Inside the dialog, so that it shows above the dimmed background.
    dialog.appendChild(box);
    setTimeout(() => box.remove(), 5500);
  }

  form.addEventListener('submit', async (event) => {
    event.preventDefault();
    if (sending || !validate()) return;

    const answer = form.elements.attending.value;
    const data = new URLSearchParams();
    data.set('name', form.elements.name.value.trim());
    data.set('attending', answer);
    data.set('dietary', form.elements.dietary.value.trim());
    data.set('website', form.elements.website.value);

    sending = true;
    formError.hidden = true;
    sendButton.disabled = true;
    sendButton.textContent = 'Sending…';

    try {
      await sendReply(data);

      form.hidden = true;
      donePanel.hidden = false;
      donePanel.focus();
      if (answer === 'yes' && !reducedMotion.matches) celebrate();
    } catch (error) {
      formError.textContent = describeError(error);
      formError.hidden = false;
    } finally {
      sending = false;
      sendButton.disabled = false;
      sendButton.textContent = 'Send my reply';
    }
  });
})();
