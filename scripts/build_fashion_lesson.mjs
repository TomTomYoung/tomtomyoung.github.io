#!/usr/bin/env node
// Rebuild only the marked contents and history blocks from the imported catalog.
// Usage: node scripts/build_fashion_lesson.mjs [--check] [--source path/to/sewing-wardrobe.js]
// Navigation, advertising and the rest of the page are preserved.
import { readFile, writeFile } from 'node:fs/promises';
import { dirname, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';

const root = resolve(dirname(fileURLToPath(import.meta.url)), '..');
const args = process.argv.slice(2);
const check = args.includes('--check');
const sourceIndex = args.indexOf('--source');
if (sourceIndex >= 0 && !args[sourceIndex + 1]) throw new Error('--source needs a file path');
const sourcePath = sourceIndex >= 0 ? resolve(args[sourceIndex + 1]) : resolve(root, 'library/engineering/sewing-wardrobe.js');
const pagePath = resolve(root, 'library/engineering/fashion.html');
const source = await readFile(sourcePath, 'utf8');
const start = source.search(/\bconst\s+catalog\s*=\s*\[/);
if (start < 0) throw new Error('The clothing catalog was not found');
const first = source.indexOf('[', start);
let depth = 0, quoted = false, escaped = false, last = -1;
for (let i = first; i < source.length; i++) {
  const c = source[i];
  if (quoted) {
    if (escaped) escaped = false;
    else if (c === '\\') escaped = true;
    else if (c === '"') quoted = false;
  } else if (c === '"') quoted = true;
  else if (c === '[') depth++;
  else if (c === ']' && --depth === 0) { last = i + 1; break; }
}
if (last < 0) throw new Error('The clothing catalog is incomplete');
const catalog = JSON.parse(source.slice(first, last));
if (catalog.length !== 18) throw new Error('Review the page headings before changing the 18-garment scope');
for (const [i, e] of catalog.entries()) {
  if (e.id !== i + 1 || !Array.isArray(e.refs)) throw new Error('Unexpected garment IDs or references');
  for (const key of ['date', 'area', 'title', 'focus', 'basis', 'body', 'how', 'limit']) {
    if (typeof e[key] !== 'string') throw new Error('Missing garment field: ' + key);
  }
  for (const r of e.refs) {
    if (typeof r.label !== 'string' || typeof r.url !== 'string' || !/^https?:\/\//.test(r.url)) throw new Error('Invalid source reference');
  }
}
const esc = value => String(value).replaceAll('&', '&amp;').replaceAll('<', '&lt;').replaceAll('>', '&gt;').replaceAll('"', '&quot;').replaceAll("'", '&#x27;');
const pad = value => String(value).padStart(2, '0');
const contents = '<ol>\n' + catalog.map(e => '<li><a href="#garment-' + pad(e.id) + '"><span>' + pad(e.id) + '</span>' + esc(e.title) + '</a></li>').join('\n') + '\n</ol>';
const chapters = catalog.map(e => {
  const n = pad(e.id);
  const refs = e.refs.map(r => '<li><a href="' + esc(r.url) + '" target="_blank" rel="noopener noreferrer" data-google-vignette="false">' + esc(r.label) + ' ↗</a></li>').join('\n');
  return [
    '<section class="fashion-chapter" id="garment-' + n + '" aria-labelledby="garment-title-' + n + '">',
    '  <div class="fashion-chapter-meta">',
    '    <div class="fashion-number" aria-hidden="true">' + n + '</div>',
    '    <p class="fashion-date">' + esc(e.date) + '</p>',
    '    <p class="fashion-area">' + esc(e.area) + '</p>',
    '    <span class="fashion-basis">' + esc(e.basis) + '</span>',
    '  </div>',
    '  <div class="fashion-chapter-body">',
    '    <h2 id="garment-title-' + n + '">' + esc(e.title) + '</h2>',
    '    <p class="fashion-focus">' + esc(e.focus) + '</p>',
    '    <p>' + esc(e.body) + '</p>',
    '    <h3>形と作り方</h3>',
    '    <p>' + esc(e.how) + '</p>',
    '    <div class="fashion-limit"><h3>復元模型の範囲</h3><p>' + esc(e.limit) + '</p></div>',
    '    <div class="fashion-chapter-actions">',
    '      <button class="fashion-button" type="button" data-fashion-open data-garment="' + e.id + '" aria-label="' + esc(e.title) + 'を3Dで見る">この服を3Dで見る</button>',
    '      <a class="fashion-back" href="#fashion-contents">18着の目次へ ↑</a>',
    '    </div>',
    '    <div class="fashion-sources"><h3>この服の資料</h3><ul>' + refs + '</ul></div>',
    '  </div>',
    '</section>'
  ].join('\n');
}).join('\n');
let page = await readFile(pagePath, 'utf8');
const original = page;
for (const [name, html] of [['CONTENTS', contents], ['CHAPTERS', chapters]]) {
  const begin = '<!-- FASHION:' + name + ':START -->';
  const end = '<!-- FASHION:' + name + ':END -->';
  if (page.split(begin).length !== 2 || page.split(end).length !== 2) throw new Error('Missing or duplicate fashion markers: ' + name);
  const a = page.indexOf(begin) + begin.length, b = page.indexOf(end);
  if (b < a) throw new Error('Fashion markers are out of order');
  const links = html.replace(/<a\b(?![^>]*data-google-vignette)/g, '<a data-google-vignette="false"');
  page = page.slice(0, a) + '\n' + links + '\n' + page.slice(b);
}
if (check && page !== original) throw new Error('The fashion lesson is out of sync with the clothing catalog');
if (!check && page !== original) await writeFile(pagePath, page);
console.log(JSON.stringify({ garments: catalog.length, references: catalog.reduce((sum, e) => sum + e.refs.length, 0), changed: page !== original, check }));
