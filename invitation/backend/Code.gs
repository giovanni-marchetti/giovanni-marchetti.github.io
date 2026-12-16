/**
 * Wedding RSVP  ->  Google Sheet
 *
 * This script lives inside a Google Sheet (Extensions > Apps Script) and is
 * deployed as a "web app". The invitation page posts each reply to it, and it
 * adds one row per reply to a tab called "RSVPs".
 *
 * Setup steps are in README.md ("Collecting the replies").
 */

var SHEET_NAME = 'RSVPs';
var ANSWERS = { yes: 'Yes', no: 'No', maybe: 'Maybe' };

/** Receives a reply from the invitation page. */
function doPost(e) {
  try {
    var fields = (e && e.parameter) || {};

    // Spam trap: real guests never see this field, so only bots fill it in.
    if (fields.website) return reply({ ok: true });

    var name = tidy(fields.name, 120);
    var answer = ANSWERS[String(fields.attending || '').toLowerCase()];
    if (!name || !answer) return reply({ ok: false, error: 'Missing name or answer' });

    getSheet().appendRow([new Date(), name, answer, tidy(fields.dietary, 1000)]);
    return reply({ ok: true });
  } catch (error) {
    return reply({ ok: false, error: String(error) });
  }
}

/** Lets you check the web app in a browser: open its URL and you should see this message. */
function doGet() {
  return reply({ ok: true, message: 'The RSVP endpoint is up. Replies arrive here from the invitation page.' });
}

/** Finds the "RSVPs" tab, creating it (with a header row) the first time. */
function getSheet() {
  var spreadsheet = SpreadsheetApp.getActiveSpreadsheet();
  var sheet = spreadsheet.getSheetByName(SHEET_NAME) || spreadsheet.insertSheet(SHEET_NAME);
  if (sheet.getLastRow() === 0) {
    sheet.appendRow(['Received', 'Name', 'Attending', 'Dietary restrictions']);
    sheet.getRange(1, 1, 1, 4).setFontWeight('bold');
    sheet.setFrozenRows(1);
  }
  return sheet;
}

/**
 * Cleans up a piece of text: single spaces, trimmed, not too long.
 * Text starting with = + - or @ gets a leading apostrophe, so that Sheets
 * shows it as plain text instead of running it as a formula.
 */
function tidy(value, maxLength) {
  var text = String(value == null ? '' : value).replace(/\s+/g, ' ').trim().slice(0, maxLength);
  return /^[=+\-@]/.test(text) ? "'" + text : text;
}

function reply(data) {
  return ContentService.createTextOutput(JSON.stringify(data)).setMimeType(ContentService.MimeType.JSON);
}
