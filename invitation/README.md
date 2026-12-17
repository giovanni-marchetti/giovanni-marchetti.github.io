# Serena & Giovanni: wedding invitation

A one-page invitation. It loads as a folded card; a tap opens it like a pair of doors and reveals the details, an RSVP form and three collapsible sections.

It is plain HTML, CSS and JavaScript, with no build step, so it can be hosted as-is on GitHub Pages.

| File | What it is |
| --- | --- |
| `index.html` | All the text of the invitation |
| `style.css` | Colours, layout, animation |
| `script.js` | Opening the card, the sections, the RSVP form |
| `assets/` | The cover image, the villa photo and the two fonts |
| `backend/Code.gs` | The small script that saves replies to a Google Sheet |
| `backend/lock_iban.py` | Encrypts the bank details and prints the link to send to guests |

## Preview it on your computer

```
cd wedding_website
python3 -m http.server 8000
```

Then open <http://localhost:8000>.

## Change the text

Everything guests read is in `index.html`. The two things most likely to change:

- **Address**: search for `Via dei Metelli`. It is written in two pieces so that, on a narrow phone, it breaks after the street and never in the middle of it.
- **Bank details**: do not write the IBAN, the account holder or the SWIFT/BIC in any of these files, because anyone can read them. See "Bank details" below.

## Change the look

The main settings are at the top of `style.css`:

- **Page colour**: `--bg` is the flat colour around the card, and `--on-bg` is the colour of the "tap to open" line on it. If you change `--bg`, change two more places to match: `html.has-dialog` in `style.css` (the same colour, dimmed, shown behind the reply box) and `theme-color` in `index.html` (the browser's own bar on phones).
- **Text sizes**: `--text` is the running text. `--caps-size` is the one size shared by everything written in capitals; it follows the arched "You're invited".
- **Card size**: `--card-fit`. The card fills the width of a phone and the height of a computer screen, up to 760 px wide (the last number on that line), and everything inside scales with it.

## Collecting the replies

Replies are saved as rows in a Google Sheet that you own: one row per reply, with the time, name, answer and dietary notes. This takes about five minutes to set up, once.

Use a **personal Google account**. Work or university accounts often cannot share a web app with "Anyone", and then guests cannot reply.

1. Create a new spreadsheet at <https://sheets.new> and give it a name, for example "Wedding RSVPs".
2. In the menu, choose **Extensions > Apps Script**. A code editor opens.
3. Delete what is in the editor, paste in the contents of `backend/Code.gs`, and save.
4. Click **Deploy > New deployment**. Click the gear next to "Select type" and choose **Web app**. Then set:
   - **Execute as**: Me
   - **Who has access**: Anyone
5. Click **Deploy** and authorise it when asked. Google shows a "Google hasn't verified this app" warning, because the script is your own: click **Advanced**, then **Go to … (unsafe)**, then **Allow**.
6. Copy the **Web app URL**. It ends in `/exec`.
7. Open `script.js` and paste the URL between the quotes on this line, near the top:

   ```js
   const RSVP_ENDPOINT = '';
   ```

8. Test it: open the invitation, send a reply, and check that a row appears in a new tab called **RSVPs**. Do this before sending the link to anyone.

Until step 7 is done, the form tells the sender that it is not connected and saves nothing.

Good to know:

- If someone replies twice, you get two rows. The newer one is their current answer.
- If you edit the script later, publish the change with **Deploy > Manage deployments > edit (pencil) > Version: New version > Deploy**. The URL stays the same.
- To check that the web app is running, open its URL in a browser. You should see a short `"ok": true` message.

## Bank details

The page contains the bank details (IBAN, account holder and SWIFT/BIC) only in encrypted form. The key to read them is at the end of the link that you send to guests, after the `#`. Guests who open that link see the details. Anyone who opens the page without the key sees "just ask us for our bank details", and the page and the repository show only scrambled text.

To set them, run this from this folder, on your own computer:

```
python3 backend/lock_iban.py
```

It asks for the IBAN, the account holder (exactly as the bank has it) and the SWIFT/BIC. It checks the IBAN and the SWIFT/BIC for typos, writes the encrypted details into `script.js` and prints the link for guests. Until you do this, everyone sees the "just ask us" text.

Good to know:

- **Keep a copy of the link**, for example in a chat with yourself, but never in this folder. If you lose it, run the command again. That makes a new link, and the links you sent before stop showing the bank details (they still open the invitation).
- **Send the link only to guests.** Anyone they forward it to can see the bank details too. For public posts, use the address without the key.
- To change the details later, run the command again and paste the link that guests already have when it asks. Their link keeps working.
- To try it before it is online, add the `#` and the key to the preview address: `http://localhost:8000/#...`
- After the wedding, empty the quotes after `LOCKED_BANK` in `script.js`. Old versions stay in the repository's history, but they are encrypted too.

## Put it online with GitHub Pages

1. Create a new **public** repository on GitHub (free GitHub Pages needs a public repository).
2. From this folder:

   ```
   git init -b main
   git add .
   git commit -m "Wedding invitation"
   git remote add origin https://github.com/YOUR-USERNAME/YOUR-REPOSITORY.git
   git push -u origin main
   ```

3. On GitHub, open **Settings > Pages**. Under "Build and deployment", choose **Deploy from a branch**, branch **main**, folder **/ (root)**, and save.
4. After a minute or two the invitation is live at `https://YOUR-USERNAME.github.io/YOUR-REPOSITORY/`.

## Before you share the link

- **The page is public.** Anyone who finds the page or the repository can read everything in it, including the address. Only the bank details are encrypted (see "Bank details"). The page asks search engines not to list it, but treat the link as something you share only with guests.
- The two original images, `background.png` and `with_text.png`, are not used by the page. It loads `assets/cover.webp`, a compressed copy of `background.png` (111 KB instead of 2 MB), so that it opens quickly on a phone. If you change the artwork, export the new image as WebP to that same path and keep the 5:7 shape.
- Likewise, `assets/villa1.png` is the original villa photo (7 MB) and is not used by the page. It loads `assets/villa1.webp`, a cropped copy with its colours toned to match the invitation.

## Credits

Fonts: [Meow Script](https://fonts.google.com/specimen/Meow+Script) and [Josefin Sans](https://fonts.google.com/specimen/Josefin+Sans), both under the SIL Open Font License. The licence texts are in `assets/fonts/`.
