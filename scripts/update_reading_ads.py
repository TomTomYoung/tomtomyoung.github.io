#!/usr/bin/env python3
"""Maintain the explicitly selected article-end ad slots in both repositories.

Run with --shared-root ../shared to update the shared reading articles too.
This does not change AdSense account settings, article content, or CSP.
"""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
STYLE = '<link rel="stylesheet" href="/assets/reading-ads.css?v=20261230-2">'
# AdSense supports responsive unit dimensions in the page itself; external
# stylesheets are used only for the surrounding layout and print treatment.
SIZE_STYLE = '<style data-reading-ad-size>body aside.reading-ad[data-reading-ad] > ins.reading-ad__unit{display:block;width:100%;height:100px}@media(min-width:800px){body aside.reading-ad[data-reading-ad] > ins.reading-ad__unit{height:90px}}</style>'
STYLE_BLOCK = '<!-- READING-AD:STYLE -->'+STYLE+SIZE_STYLE+'<!-- /READING-AD:STYLE -->'
BLOCK = '''<!-- READING-AD:START -->
<aside class="reading-ad" data-reading-ad hidden aria-label="広告">
  <p class="reading-ad__label">広告</p>
  <ins class="adsbygoogle reading-ad__unit"></ins>
</aside>
<script defer src="/assets/reading-ads-config.js?v=20261230-2"></script>
<script defer src="/assets/reading-ads.js?v=20261230-2"></script>
<!-- READING-AD:END -->'''
LOADER = re.compile(r'[ \t]*<script\b[^>]*\bsrc=[\"\']https://pagead2\.googlesyndication\.com/pagead/js/adsbygoogle\.js\?client=ca-pub-3158661764333175[\"\'][^>]*>\s*</script>[ \t]*(?:\r?\n)?', re.I)

def install(source: str) -> str:
    if 'Content-Security-Policy'.lower() in source.lower():
        raise ValueError('Review CSP before adding an ad; it must not be removed by this tool')
    source = LOADER.sub('', source)
    source = re.sub(r'\s*<!-- READING-AD:START -->[\s\S]*?<!-- READING-AD:END -->', '', source)
    source = re.sub(r'<!-- READING-AD:STYLE -->[\s\S]*?<!-- /READING-AD:STYLE -->', '', source)
    source = re.sub(r'<link rel="stylesheet" href="/assets/reading-ads\.css(?:\?[^\"]*)?">\n?', '', source)
    if re.search(r'</head\s*>', source, re.I):
        source = re.sub(r'</head\s*>', STYLE_BLOCK+'</head>', source, count=1, flags=re.I)
    else:
        end = source.lower().find('</style>')
        if end != -1: end += len('</style>')
        else:
            end = source.lower().find('</title>')
            if end == -1: raise ValueError('No supported head insertion point')
            end += len('</title>')
        source = source[:end]+STYLE_BLOCK+source[end:]
    ends = list(re.finditer(r'</main\s*>', source, re.I))
    if len(ends) != 1: raise ValueError('Expected one main element for the article-end slot')
    end = ends[0].end()
    return source[:end]+'\n'+BLOCK+source[end:]

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--shared-root', type=Path)
    args = parser.parse_args()
    manifest = json.loads((ROOT/'ads/reading-pages.json').read_text(encoding='utf-8'))
    changed = []
    for row in manifest['pages']:
        if row.get('status') != 'active': continue
        root = ROOT if row['repository'] == 'tomtomyoung.github.io' else args.shared_root
        if root is None: continue
        file = (root/row['path']).resolve()
        if not file.is_relative_to(root.resolve()): raise ValueError('Page path escapes its repository')
        text = file.read_text(encoding='utf-8')
        updated = install(text)
        if updated != text:
            file.write_text(updated, encoding='utf-8')
            changed.append(row['url'])
    print(json.dumps({'updated':len(changed),'pages':changed},ensure_ascii=False))

if __name__ == '__main__': main()
