#!/usr/bin/env python3
"""Import the published AltSpice lesson snapshot into the main learning library.

Reads tracked files from one commit, not uncommitted editor/redirect changes.
The separately adapted fashion page/viewer is intentionally not overwritten.
"""
import argparse
import importlib.util
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
DEST = ROOT / 'library/engineering'
PAGES = {
    'locks.html': '鍵と錠の歴史',
    'elements.html': 'ねじ・ボルト・ナット・歯車',
    'spring.html': 'ぜんまいを巻く・放す',
    'drive.html': '輪列と脱進機の連成実験',
    'dynamics.html': '時計の周期と接触力',
}
FASHION_ASSETS = [
    'three.r160.js', 'cad-geometry.js', 'cad-io.js', 'sewing.js',
    'sewing-cloth.js', 'sewing-walk.js', 'sewing-form.js',
    'sewing-wardrobe.js', 'sewing-drape.js', 'sewing-proxy.js',
]
TOOL = 'https://tomtomyoung.github.io/AltSpice/'
PUBLIC = 'https://tomtomyoung.github.io/library/engineering/'
NAV = '''<nav class="learning-nav" aria-label="アルちゃんの教材">
<a href="/">アルちゃんページ</a><span aria-hidden="true">/</span>
<a href="/library/">資料室</a><span aria-hidden="true">/</span>
<a href="./" class="learning-current">機械とものづくりの教室</a>
</nav>'''
BACK = '''<div class="learning-return"><a href="./">← 教材を選ぶ</a><a href="/sitemap/">サイトマップ</a><a href="/privacy.html">プライバシーポリシー</a></div>'''


def import_ads():
    spec = importlib.util.spec_from_file_location('reading_ads', ROOT / 'scripts/update_reading_ads.py')
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def normalize_document(source):
    if not re.search(r'<head\b', source, re.I):
        source = re.sub(r'(<html\b[^>]*>)', r'\1<head>', source, count=1, flags=re.I)
        source = re.sub(r'(<main\b)', r'</head><body>\n\1', source, count=1, flags=re.I)
    if not re.search(r'</body\s*>', source, re.I):
        source = re.sub(r'</html\s*>', '</body></html>', source, count=1, flags=re.I)
    return source


def remove_source_redirect(source):
    for marker in ['LEARNING-LOCATION', 'LEARNING-LOCATION:FALLBACK']:
        source = re.sub(r'<!-- ' + re.escape(marker) + r' -->[\s\S]*?<!-- /' + re.escape(marker) + r' -->', '', source)
    return source


def prepare_page(source, filename, title, ads):
    source = normalize_document(source)
    source = re.sub(r'<title>[\s\S]*?</title>', '<title>' + title + '｜アルちゃんの教室</title>', source, count=1)
    # Return-to-editor links keep going to the real workbench; lesson siblings
    # resolve locally because their relative filenames are preserved.
    source = re.sub(r'(href=[\"\'])(?:index\.html|\./)#', lambda m: m.group(1) + TOOL + '#', source)
    source = source.replace('https://tomtomyoung.github.io/AltSpice/' + filename, PUBLIC + filename)
    for page in PAGES:
        source = source.replace('https://tomtomyoung.github.io/AltSpice/' + page, PUBLIC + page)
    extra = '<link rel="canonical" href="' + PUBLIC + filename + '">\n<link rel="stylesheet" href="learning-shell.css">\n'
    source = re.sub(r'</head\s*>', extra + '</head>', source, count=1, flags=re.I)
    source = re.sub(r'(<body\b[^>]*>)', lambda m: m.group(1) + '\n' + NAV, source, count=1, flags=re.I)
    source = re.sub(r'</body\s*>', BACK + '\n</body>', source, count=1, flags=re.I)
    source = re.sub(r'<a\b(?![^>]*data-google-vignette)', '<a data-google-vignette="false"', source)
    return ads.install(source)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source', type=Path, required=True)
    parser.add_argument('--ref', default='HEAD')
    args = parser.parse_args()
    commit = subprocess.check_output(['git', '-C', str(args.source), 'rev-parse', args.ref], text=True).strip()

    def original(path):
        return subprocess.check_output(['git', '-C', str(args.source), 'show', commit + ':' + path])

    ads = import_ads()
    DEST.mkdir(parents=True, exist_ok=True)
    assets = set(FASHION_ASSETS)
    for filename, title in PAGES.items():
        source = remove_source_redirect(original(filename).decode('utf-8'))
        assets.update(url.split('?')[0] for url in re.findall(r'(?:src|href)=[\"\']([^\"\']+)', source)
                      if url.endswith(('.js', '.css')) and not url.startswith(('http:', 'https:')))
        (DEST / filename).write_text(prepare_page(source, filename, title, ads), encoding='utf-8')
    overrides = {
        'locks.js': [("'index.html#'", "'" + TOOL + "#'")],
        'dynamics-ui.js': [("'index.html#solid-clock'", "'" + TOOL + "#solid-clock'")],
    }
    for path in sorted(assets):
        data = original(path)
        if path in overrides:
            text = data.decode('utf-8')
            for before, after in overrides[path]:
                if before not in text:
                    raise ValueError('Review changed source link in ' + path)
                text = text.replace(before, after)
            data = text.encode('utf-8')
        target = DEST / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
    manifest = {
        'source_repository': 'TomTomYoung/AltSpice', 'source_commit': commit,
        'source_tree_url': 'https://github.com/TomTomYoung/AltSpice/tree/' + commit,
        'imported_pages': list(PAGES), 'copied_assets': sorted(assets),
        'editor_link_adapters': list(overrides),
        'separate_adaptations': ['fashion.html', 'fashion.js', 'fashion.css', 'sewing-studio.js'],
        'ad_placement': 'one unit after the entire main element; no ad inside an experiment or modal',
    }
    (DEST / 'source.json').write_text(json.dumps(manifest, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
    print(json.dumps({'pages': len(PAGES), 'assets': len(assets), 'sourceCommit': commit}))


if __name__ == '__main__':
    main()
