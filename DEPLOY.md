# Deploying Inflora to GitHub (GitHub Pages)

Everything here is static (HTML + JS), so **GitHub Pages** is the simplest way to put it
online: the docs become web pages, and the parser `*.html` runs live in the browser.
No build step, no server.

## Files to publish (11 + index)

Upload these together into the repository (root of the repo, or a `docs/` folder):

- `index.html`            ← landing page (links everything)
- `.nojekyll`             ← empty file; tells Pages to serve files as-is (skip Jekyll)
- `Inflora_设定_v0.3.8.html`
- `Inflora_词表_v0.3.7.html`
- `Inflora_课程_v0.7.8.html`
- `inflora_parser_v0.7.8.html`
- `inflora_parser_v0.7.8.js`
- `Inflora_Glossary_v0.3.8_en.html`
- `Inflora_Spec_v0.3.8_en.html`
- `Inflora_Vocabulary_v0.3.7_en.html`
- `Inflora_Course_v0.7.8_en.html`
- `inflora_parser_v0.7.8_en.html`
- `inflora_parser_v0.7.8_en.js`

> Keep all files in the **same folder** — `index.html` links them by relative name.
> Do **not** upload the `_…` build fragments; they aren't part of the site.

---

## Option A — Browser only (no command line)

1. Go to <https://github.com/new>, create a repository, e.g. `inflora` (Public).
2. On the new repo page click **“uploading an existing file”**
   (or **Add file → Upload files**).
3. Drag in all the files listed above (including `index.html` and `.nojekyll`).
   *To create `.nojekyll` in the browser:* upload any file first, then
   **Add file → Create new file**, name it exactly `.nojekyll`, leave it empty, commit.
4. Click **Commit changes**.
5. Go to **Settings → Pages** (left menu).
   - **Source:** *Deploy from a branch*
   - **Branch:** `main` , folder: `/ (root)` → **Save**
6. Wait ~1 minute. Your site appears at:
   `https://<your-username>.github.io/inflora/`
   (`index.html` shows automatically; the parser is at `.../inflora/inflora_parser_v0.7.8.html`).

## Option B — Command line (git)

```bash
# 1) create an empty repo "inflora" on github.com first, then:
mkdir inflora && cd inflora
#   copy all the files listed above into this folder (cp / drag), then:

git init
git add .
git commit -m "Inflora docs + parser"
git branch -M main
git remote add origin https://github.com/<your-username>/inflora.git
git push -u origin main
```

Then enable Pages once: **Settings → Pages → Branch: main / (root) → Save**.

If `/docs` layout is preferred instead of root: put the files in `docs/` and pick
**folder: `/docs`** in the Pages settings.

---

## Updating later

- Browser: **Add file → Upload files** to replace, commit. Pages redeploys automatically.
- CLI: edit files, then `git add . && git commit -m "update" && git push`.

## Notes / gotchas

- **Chinese filenames** (e.g. `Inflora_设定_v0.3.8.html`) work fine on Pages; the
  browser percent-encodes them in the address bar. Links inside `index.html` use the
  literal names and resolve correctly.
- **`.nojekyll` matters** here: without it, Jekyll skips files/folders starting with `_`
  and may mangle names. With `.nojekyll`, everything is served verbatim.
- **`.js` files** are served with the correct `text/javascript` type by Pages; the
  parser HTML embeds its engine inline anyway, so it runs regardless.
- **Custom domain / HTTPS**: Settings → Pages → *Custom domain*, plus *Enforce HTTPS*.
- Prefer a repo *Release* or a *ZIP* for archival instead of Pages? Pages is for the
  live site; the repo itself already stores all source.

## Quick check after deploy

Open `https://<you>.github.io/inflora/` → click **Parser ▸ Interactive** (or 解析器) →
type `kom le kat le pis` → you should see it parse to a logical form. That confirms the
whole static site + JS engine works on Pages.
