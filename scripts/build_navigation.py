#!/usr/bin/env python3
"""Build the human sitemap from public HTML and the existing work catalog.

Python 3 standard library only. Pass --shared-root to refresh article metadata
from the sibling altchan-pages checkout; otherwise reuse its committed snapshot.
No page bodies, algorithms, media or executable examples are copied into the map.
"""
from __future__ import annotations
import argparse
from collections import Counter
from html import escape
from html.parser import HTMLParser
import json
from pathlib import Path
import re
from urllib.parse import urljoin, urlsplit, urlunsplit
from xml.etree import ElementTree as ET

ROOT = Path(__file__).resolve().parents[1]
ORIGIN = 'https://tomtomyoung.github.io'
PURPOSES = {
    'play': ('遊ぶ', '/games/'), 'make': ('つくる', '/tools/'),
    'learn': ('学ぶ・調べる', '/library/'), 'try': ('動かして試す', '/experiments/'),
    'read': ('制作と物語を読む', '/notes/'), 'guide': ('サイト案内', '/about/'),
}
HUBS = {'/', '/games/', '/tools/', '/library/', '/experiments/', '/notes/', '/world/', '/dictionary/', '/about/', '/bbs/', '/privacy.html', '/sitemap/'}
FAMILIES = ['入口・一覧', 'ゲーム本体', 'ゲームパック', '洋裁と服飾', '楽器・効果音の試聴', 'ゲームの遊び方', '絵・ドット絵・立体', '音・文章の道具', '回路とAltSpice', '機械の歴史', '機械を動かす実験', '生物・発生', '化学', '3DCG', '物理・数値計算', '数学・証明・図形', 'アルゴリズム辞典', '制作の仕組み', '物語の設定資料', 'サイト案内']
WORLD = {'akatsuna', 'border', 'party', 'undercity', 'water'}
GUIDES = {'books', 'gate', 'kingdom-atlas', 'kingdom-guide', 'mines', 'patrol', 'pinball', 'sudoku'}
DRAW = {'pixels', 'scarf', 'layers', 'selection', 'camera', 'geometry', 'addition'}
MUSIC_WORDS = {'dynamics', 'synthesis', 'word-sets'}
EXPERIMENT_ARTICLES = {'city', 'damage', 'errand', 'flipper', 'impact', 'kingdom', 'mahjong', 'maze', 'stg', 'charge-v2-lab'}
ENTRY_PARENTS = {
    '/altchan-pages/mines.html':'/notes/',
    '/altchan-pages/geometry.html':'/experiments/',
    '/altchan-pages/layers.html':'/notes/',
    '/tools/vector/compare.html':'/tools/vector/',
    '/altchan-pages/synthesis.html':'/library/',
    '/altchan-pages/word-sets.html':'/notes/',
    '/proof/':'/math50/',
    '/altchan-pages/charge-theory-v2.html':'/library/',
    '/altchan-pages/city.html':'/library/',
    '/altchan-pages/damage.html':'/library/',
    '/altchan-pages/impact.html':'/library/',
    '/altchan-pages/mahjong.html':'/games/',
    '/altchan-pages/maze.html':'/library/',
    **{f'/tools/altspice/clocks/h0{i}/original.html':f'/tools/altspice/clocks/h0{i}/' for i in (3,4,5)},
}
LEGACY_GAME_PAGES = {'/physics/tofu/', '/physics/tofu-sumo/', '/physics/tofu-pro-wrestling/', '/physics/tofu-chinchiro/'}
MOVED_ENGINEERING_PAGES = {
    f'/AltSpice/{name}.html': f'/library/engineering/{name}.html'
    for name in ('locks', 'elements', 'spring', 'drive', 'dynamics')
}

def compact(value: str) -> str:
    return ' '.join(value.split()).strip()

def clean_title(value: str) -> str:
    return re.sub(r'\s*[｜|]\s*(?:Altchan|アルちゃん)(?:.*)?$', '', compact(value), flags=re.I).strip()

def own_url(base: str, href: str, keep_fragment: bool = True) -> str | None:
    parsed = urlsplit(urljoin(ORIGIN + base, href))
    if parsed.scheme not in ('http', 'https') or parsed.hostname != 'tomtomyoung.github.io':
        return None
    path = parsed.path
    if path.endswith('/index.html'):
        path = path[:-10]
    return urlunsplit(('', '', path, parsed.query, parsed.fragment if keep_fragment else ''))

def page_url(path: Path, root: Path, prefix: str = '') -> str:
    name = path.relative_to(root).as_posix()
    return own_url('/', '/' + prefix + name) or '/'

class Metadata(HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.title = ''; self.description = ''; self.h1 = ''; self.links = []
        self.canonical = ''; self.redirect = False; self.noindex = False
        self._title = False; self._h1 = False; self._skip = 0; self._anchor = None
        self.works = []; self._work = None; self._heading = False; self._p = False
    def handle_starttag(self, tag, attrs):
        d = dict(attrs)
        if tag in ('script', 'style'): self._skip += 1
        if tag == 'title': self._title = True
        if tag == 'h1': self._h1 = True
        if tag == 'meta':
            if d.get('name', '').lower() == 'description': self.description = d.get('content', '')
            if d.get('http-equiv', '').lower() == 'refresh': self.redirect = True
            if d.get('name', '').lower() == 'robots' and 'noindex' in d.get('content', '').lower(): self.noindex = True
        if tag == 'link' and d.get('rel') == 'canonical': self.canonical = d.get('href', '')
        if tag == 'article' and 'work' in d.get('class', '').split():
            self._work = {'title': '', 'description': '', 'group': d.get('data-group', ''), 'keywords': d.get('data-keywords', ''), 'links': []}
        if self._work is not None and tag == 'h3': self._heading = True
        if self._work is not None and tag == 'p' and not self._work['description']: self._p = True
        if tag == 'a' and 'href' in d:
            self._anchor = {'href': d['href'], 'label': '', 'aria': d.get('aria-label', '')}
    def handle_data(self, text):
        if self._skip: return
        if self._title: self.title += text
        if self._h1: self.h1 += text
        if self._anchor is not None: self._anchor['label'] += text
        if self._work is not None:
            if self._heading: self._work['title'] += text
            if self._p: self._work['description'] += text
    def handle_endtag(self, tag):
        if tag in ('script', 'style'): self._skip = max(0, self._skip - 1)
        if tag == 'title': self._title = False
        if tag == 'h1': self._h1 = False
        if tag == 'h3': self._heading = False
        if tag == 'p': self._p = False
        if tag == 'a' and self._anchor is not None:
            self.links.append(self._anchor)
            if self._work is not None: self._work['links'].append(dict(self._anchor))
            self._anchor = None
        if tag == 'article' and self._work is not None:
            self.works.append(self._work); self._work = None

def classify(url: str, title: str) -> tuple[str, str, str, str]:
    """Purpose, topic, role and the human entry point (not a file-system path)."""
    if url == '/library/embryo/': return 'learn', '生物・発生', '動画・解説', '/library/'
    if url in HUBS:
        purpose = {'/games/':'play','/tools/':'make','/library/':'learn','/experiments/':'try','/notes/':'read','/world/':'read','/dictionary/':'learn'}.get(url, 'guide')
        return purpose, '入口・一覧' if url not in {'/about/','/bbs/','/privacy.html'} else 'サイト案内', '一覧' if url not in {'/about/','/bbs/','/privacy.html'} else '案内', '/'
    if url.startswith('/altchan-pages/'):
        stem = Path(urlsplit(url).path).stem
        if stem.startswith('dict-'):
            field = stem.split('-')[1]
            return 'learn', 'アルゴリズム辞典', '辞典', '/dictionary/#' + ('shoot' if field == 'shoot' else field)
        if stem in WORLD: return 'read', '物語の設定資料', '設定資料', '/world/'
        if stem in GUIDES: return 'play', 'ゲームの遊び方', '遊び方', '/games/'
        if stem in DRAW: return ('make' if stem == 'addition' else 'try'), '絵・ドット絵・立体', '作例・実験', '/tools/'
        if stem in MUSIC_WORDS: return 'try', '音・文章の道具', '作例・実験', '/tools/'
        if stem in EXPERIMENT_ARTICLES: return 'try', '制作の仕組み', '実験', '/experiments/'
        return 'read', '制作の仕組み', '解説', '/notes/'
    if url.startswith('/experiments/chemistry/'):
        if url.endswith('books.html'): return 'learn','化学','教科書','/experiments/chemistry/'
        if url.endswith(('elements.html','reactions.html')): return 'learn','化学','図鑑','/experiments/chemistry/'
        return 'try','化学','実験' if url.endswith('/') else '計算ツール','/experiments/' if url == '/experiments/chemistry/' else '/experiments/chemistry/'
    if url == '/library/3dcg/train/': return 'try','3DCG','写真から学習','/library/3dcg/'
    if url.startswith('/library/3dcg/'):
        return ('learn','3DCG','解説','/library/3dcg/') if url.endswith('reader.html') else ('try','3DCG','比較実験','/library/')
    if url == '/library/engineering/':
        return 'learn', '入口・一覧', '教室', '/library/'
    if url.startswith('/library/engineering/'):
        topic = '洋裁と服飾' if url.endswith('fashion.html') else '機械の歴史' if url.endswith('locks.html') else '機械を動かす実験'
        return 'learn', topic, '教材・実験', '/library/engineering/'
    if url.startswith('/tools/altspice/'):
        if url == '/tools/altspice/': return 'make','回路とAltSpice','一覧','/tools/'
        if url == '/tools/altspice/samurai/': return 'make','絵・ドット絵・立体','3D模型','/tools/altspice/'
        if url == '/tools/altspice/umbrella/': return 'try','機械を動かす実験','3D模型・断面','/tools/altspice/'
        if url in {'/tools/altspice/history/','/tools/altspice/clocks/','/tools/altspice/watches/','/tools/altspice/watches/brands/','/tools/altspice/watches/brands/mechanisms/'}:
            parent = '/tools/altspice/' if url.count('/') <= 4 else '/tools/altspice/watches/'
            if '/mechanisms/' in url: parent = '/tools/altspice/watches/brands/'
            return 'learn','機械の歴史','解説・模型',parent
        parent = '/tools/altspice/history/' if '/history/' in url else '/tools/altspice/clocks/' if '/clocks/' in url else '/tools/altspice/'
        kind = '保管版' if url.endswith('original.html') else '実験'
        return 'try','機械を動かす実験',kind,parent
    if url.startswith('/tools/circuits/'):
        return ('learn','回路とAltSpice','解説','/tools/circuits/') if '/calculation/' in url else ('try','回路とAltSpice','回路実験','/tools/')
    if url.startswith('/tools/vector/') or url.startswith('/tools/doteditor/'):
        return 'make','絵・ドット絵・立体','作例・実験','/tools/'
    if url.startswith('/library/clock-dynamics/'): return 'learn','機械の歴史','論文解説','/library/'
    if url.startswith('/library/fem/'): return 'learn','物理・数値計算','解説・実験','/library/'
    if url.startswith(('/proof/','/math50/')):
        parent = '/library/' if url in {'/proof/','/math50/'} else '/math50/' if url.startswith('/math50/') else '/proof/'
        return 'learn','数学・証明・図形','教材',parent
    if url.startswith('/dictionary/'):
        return 'learn','アルゴリズム辞典','辞典','/dictionary/'
    if url.startswith('/physics/'):
        if 'keshigomu' in url or any(word in url for word in ['tofu-sumo','tofu-pro-wrestling','tofu-chinchiro']):
            return 'play','ゲームの遊び方' if '/guide/' in url else 'ゲーム本体','遊び方' if '/guide/' in url else 'ゲーム','/games/'
        return 'try','物理・数値計算','ソース' if 'source.html' in url else '実験','/experiments/#physics'
    return 'learn','制作の仕組み','解説','/library/'

def scan(root: Path, prefix: str = '') -> list[dict]:
    result = []
    for path in sorted(root.rglob('*.html')):
        if any(part.startswith('.') for part in path.relative_to(root).parts): continue
        url = page_url(path, root, prefix)
        if path.name == '404.html' or url == '/sitemap/' or url in LEGACY_GAME_PAGES: continue
        meta = Metadata(); meta.feed(path.read_text(encoding='utf-8'))
        if meta.redirect or meta.noindex: continue
        # Embedded-only lab is represented by its containing article.
        if url == '/altchan-pages/charge-v2-lab.html': continue
        # Standalone download copies have the same playable index page.
        if re.fullmatch(r'/physics/tofu-(sumo|pro-wrestling|chinchiro)/Tofu-[^/]+\.html', url): continue
        title = clean_title(meta.title or meta.h1)
        if not title: continue
        purpose, family, kind, parent = classify(url, title)
        parent = ENTRY_PARENTS.get(url, parent)
        links = []
        for link in meta.links:
            target = own_url(url, link['href'])
            if target and target not in links: links.append(target)
        result.append({'url':url,'title':title,'description':compact(meta.description)[:180],'purpose':purpose,'topic':family,'kind':kind,'parentUrl':parent,'links':links,'sourceRepo':'altchan-pages' if prefix else 'tomtomyoung.github.io','sourcePath':path.relative_to(root).as_posix()})
    return result

def catalog() -> list[dict]:
    meta = Metadata(); meta.feed((ROOT/'index.html').read_text())
    entries = []
    child_titles = {
        '/PenLab/pen.html':'PenLab｜ペンの描画',
        '/PenLab/brush.html':'PenLab｜ブラシの描画',
        '/PenLab/undo_redo.html':'PenLab｜Undo・Redo',
        '/DotEditor/gallery.html':'DotEditor｜エフェクト比較ギャラリー',
        '/DotEditor/animation.html':'DotEditor｜アニメーション編集',
        '/AIMusic/nodes.html':'AIMusic｜サウンドノード',
        '/AIPaint/modeler.html':'AIPaint｜3Dモデラー',
    }
    seen_children = set()
    for work in meta.works:
        links = [own_url('/', a['href']) for a in work['links']]
        links = list(dict.fromkeys(url for url in links if url))
        if not links: continue
        url = links[0]
        purpose = 'play' if work['group'] in {'探索・物語','アクション','パズル・卓上'} else 'make'
        if url.startswith('/physics/') or url.startswith('/experiments/'): purpose = 'try'
        topic = 'ゲーム本体' if purpose == 'play' else '音・文章の道具' if any(token in url for token in ['AIMusic','multimodal','wordSerial','spell','bleach']) else '絵・ドット絵・立体'
        if url.startswith('/gamepack/#'): topic = 'ゲームパック'
        if url == '/gamepack/#lab': purpose = 'try'
        if url.startswith('/keshigomu/'): topic = 'ゲーム本体'
        if any(token in url for token in ['GeoMaster','p5geometry','calendar','proof']): topic = '数学・証明・図形'
        if 'AltSpice' in url: topic = '回路とAltSpice'
        entries.append({'url':url,'title':clean_title(work['title']),'description':compact(work['description'])[:180],'purpose':purpose,'topic':topic,'kind':'ゲーム' if purpose == 'play' else 'ツール','parentUrl':PURPOSES[purpose][1],'links':links[1:],'keywords':compact(work['keywords']),'sourceRepo':'catalog','sourcePath':'index.html'})
        if url == '/AltSpice/embryo.html':
            entries[-1].update(purpose='try', topic='生物・発生', kind='3D実験', parentUrl='/experiments/#biology')
            comparison = '/AltSpice/embryo-morphometry/'
            if comparison in links:
                entries.append({
                    'url':comparison, 'title':'ショウジョウバエの器官形成と実測比較',
                    'description':'胚帯短縮、背側閉鎖、中腸、気管の形を顕微鏡像や測定曲線と比較します。時点の切り替えとCSV保存ができます。',
                    'purpose':'try', 'topic':'生物・発生', 'kind':'形態の検証', 'parentUrl':url,
                    'links':[url, '/library/embryo/'], 'keywords':'AltSpice 後期胚 背側開口 輪郭 IoU 3D 組織変形',
                    'sourceRepo':'catalog', 'sourcePath':'index.html'
                })
        for target in links[1:]:
            child = urlsplit(target).path
            if child in child_titles and child not in seen_children:
                seen_children.add(child)
                entries.append({'url':child,'title':child_titles[child],'description':clean_title(work['title'])+'の専用ページ。作品一覧からも開けます。','purpose':'make','topic':topic,'kind':'ツール','parentUrl':url,'links':[url],'keywords':'アニメ編集' if child == '/DotEditor/animation.html' else '', 'sourceRepo':'catalog','sourcePath':'index.html'})
    return entries

def link(url: str, label: str, cls: str = '') -> str:
    return f'<a href="{escape(url,quote=True)}" data-google-vignette="false"'+(f' class="{cls}"' if cls else '')+f'>{escape(label)}</a>'

def purpose_grid() -> str:
    cards = [
        ('遊ぶ','/games/','ゲーム本体・遊び方・攻略の入口'),
        ('つくる','/tools/','絵・音・文章・立体・回路の道具'),
        ('学ぶ・調べる','/library/','教科書・歴史・数式・アルゴリズム'),
        ('動かして試す','/experiments/','生物・化学・物理・3DCGの比較実験'),
        ('制作と物語を読む','/notes/','制作ノートと、作品の舞台裏'),
        ('設定や人物を調べる','/world/','灯帰りの迷宮の土地・人物・物語'),
    ]
    return '<div class="site-purpose-grid">'+''.join(f'<a class="site-purpose" href="{url}" data-google-vignette="false"><span class="site-purpose-number">{i:02}</span><span><strong>{title}</strong><small>{desc}</small></span><span class="site-purpose-arrow" aria-hidden="true">→</span></a>' for i,(title,url,desc) in enumerate(cards,1))+'</div>'

def update_home_guide() -> None:
    path = ROOT/'index.html'
    text = path.read_text(encoding='utf-8')
    start, end = '<!-- NAVIGATION:GUIDE -->', '<!-- /NAVIGATION:GUIDE -->'
    if text.count(start) != 1 or text.count(end) != 1:
        raise ValueError('Homepage navigation markers must appear exactly once')
    content = '''
<section class="wrap site-guide" id="guide" aria-labelledby="site-guide-title">
  <div class="site-guide-heading"><h2 id="site-guide-title">目的から探す</h2><p><a href="/sitemap/" data-google-vignette="false">サイト全体のつながりを見る →</a></p></div>
  '''+purpose_grid()+'''
  <p class="site-guide-foot"><a href="/sitemap/#pages" data-google-vignette="false">ページ名・キーワードで探す</a><a href="/library/engineering/" data-google-vignette="false">機械とものづくりの教室</a><a href="/AltSpice/anatomy.html" data-google-vignette="false">アナトミー（人体設計）</a><a href="/AltSpice/embryo.html" data-google-vignette="false">ショウジョウバエの発生と孵化</a><a href="#works">全作品の一覧</a><a href="/sitemap/#routes" data-google-vignette="false">読む・試す・つくるの道案内</a></p>
</section>
'''
    before, rest = text.split(start)
    _, after = rest.split(end)
    path.write_text(before+start+content+end+after, encoding='utf-8')

ROUTES = [
    ('化学を学んで、条件を変えてみる','教科書で考え方を読み、実験や図鑑で確かめます。', [('教科書','読む','/experiments/chemistry/books.html'),('化学実験','試す','/experiments/chemistry/'),('元素周期表','調べる','/experiments/chemistry/elements.html')]),
    ('3DCGの描き方を比べる','同じ立体を見比べ、歴史と計算を読み、制作ツールへ進めます。', [('比較実験','試す','/library/3dcg/'),('20章の通読版','読む','/library/3dcg/reader.html'),('写真から3D','学習','/library/3dcg/train/'),('絵と立体の道具','つくる','/tools/#draw')]),
    ('ねじ・ボルト・ナット・歯車を調べる','寸法や荷重を変えて、どこまで寸法のずれを許せるか、何回の繰り返しに耐えるかを調べます。', [('機械要素実験室','開く','/library/engineering/elements.html'),('製造公差','比べる','/library/engineering/elements.html#tolerance'),('疲労寿命','試す','/library/engineering/elements.html#fatigue'),('規格適合判定','確かめる','/library/engineering/elements.html#inspection')]),
    ('鍵と歯車の動きを調べる','鍵が動く条件や、時計の歯車に力が伝わる仕組みを見ます。', [('鍵と錠の歴史','調べる','/library/engineering/locks.html'),('ぜんまい','巻く','/library/engineering/spring.html'),('輪列と脱進機','つなぐ','/library/engineering/drive.html'),('時計の動力学','測る','/library/engineering/dynamics.html')]),
    ('ゲームや音を直接選ぶ','遊びたいゲームや試したい音を、ジャンルから探せます。', [('PIXELION','建築する','/pixelion/'),('ゲームパック','遊ぶ','/games/#pack'),('音の試聴室','聴く','/tools/#audio')]),
    ('時計やペンの仕組みを追う','教室から歴史や模型へ。計算の考え方もつながります。', [('機械とものづくりの教室','入口','/library/engineering/'),('時計の歴史','読む・動かす','/tools/altspice/clocks/'),('時計の論文解説','深く読む','/library/clock-dynamics/')]),
    ('アナトミーで人体の動きを見る','骨格と筋肉を左右で見比べ、歩くときの関節の動きや、力を加えた部位の変形を調べます。', [('人体設計','開く','/AltSpice/anatomy.html'),('アルちゃんの歩行','動かす','/AltSpice/anatomy.html#alchan-walk'),('骨筋FEM','力を加える','/AltSpice/anatomy.html#body-fem')]),
    ('服の形と動きを比べる','服飾の歴史をたどり、平らな型紙が立体になる様子を調べます。', [('服飾史18着','見る','/library/engineering/fashion.html'),('洋裁・型紙','作図する','/AltSpice/#sewing'),('3D試着','着せる','/AltSpice/#fitting'),('立体試着室','歩かせる','/AltSpice/#couture')]),
    ('消しゴム落としで打点を試す','名鑑で選んだ駒の滑り方を、平面と立体で比べます。', [('出撃選手名鑑','選ぶ','/keshigomu/guide/'),('2D対戦','真上から','/keshigomu/'),('3D対戦','立体で','/keshigomu/3d/')]),
    ('ゲームから、遊び方と仕組みへ','作品を選び、操作を覚え、作られ方を辞典で読み解きます。', [('ゲーム一覧','遊ぶ','/games/'),('最初の一手','遊び方','/games/#guide'),('アルゴリズム辞典','調べる','/dictionary/')]),
    ('描いた絵を、動きや演出へ','ドット絵の道具・作例・戦闘演出の入口をたどれます。', [('創作ツール','入口','/tools/'),('DotEditor','描く','/DotEditor/'),('アニメーション編集','動かす','/DotEditor/animation.html'),('戦闘演出スタジオ','組み合わせる','/DotEditor/battle.html')]),
    ('灯帰りの迷宮の舞台を知る','遊び方、土地の暮らし、仲間の事情から物語へ入れます。', [('歩き方のガイド','遊び方','/altchan-pages/gate.html'),('設定資料室','世界を読む','/world/'),('十人の人物名鑑','人物を調べる','/altchan-pages/party.html')]),
]

def render(entries: list[dict]) -> str:
    by_url = {entry['url']:entry for entry in entries}
    by_path = {urlsplit(entry['url']).path:entry for entry in reversed(entries)}
    def record_for(url):
        return by_url.get(url) or by_url.get(urlsplit(url).path) or by_path.get(urlsplit(url).path)
    def path_for(entry):
        chain = []; seen = {entry['url']}; parent = entry['parentUrl']
        while parent and parent not in seen:
            seen.add(parent)
            found = record_for(parent)
            title = 'ホーム' if parent == '/' else found['title'] if found else PURPOSES[entry['purpose']][0]
            chain.insert(0, (parent,title)); parent = found['parentUrl'] if found and parent != '/' else ''
        return chain
    def entry_html(entry):
        trail = path_for(entry)
        search = ' '.join([entry['title'],entry['description'],entry['topic'],entry['kind'],PURPOSES[entry['purpose']][0],entry.get('keywords',''),entry['url']]+[title for _,title in trail])
        out = f'<li class="site-map-entry" data-map-entry data-purpose="{entry["purpose"]}" data-search="{escape(search,quote=True)}"><div class="site-entry-head">{link(entry["url"],entry["title"],"site-entry-title")}<span class="site-kind">{escape(entry["kind"])}</span></div>'
        if entry['description']: out += '<p>'+escape(entry['description'])+'</p>'
        if trail: out += '<div class="site-entry-path"><span>入口</span>'+'<span aria-hidden="true">›</span>'.join(link(url,title) for url,title in trail)+'</div>'
        related = []
        for target in entry['links']:
            found = record_for(target)
            if found and found['url'] not in HUBS and found['url'] != entry['url'] and found['url'] not in [x['url'] for x in related]: related.append(found)
        if related:
            label = '一緒に開けるページ' if entry['sourceRepo']=='catalog' else 'このページから行ける先'
            out += f'<details class="site-related"><summary>{label} · {len(related)}</summary><ul>'+''.join('<li>'+link(e['url'],e['title'])+'</li>' for e in related)+'</ul></details>'
        return out+'</li>'
    groups = []
    for family in FAMILIES:
        selected = [entry for entry in entries if entry['topic']==family]
        if not selected: continue
        selected.sort(key=lambda e:(0 if e['kind']=='一覧' else 1,e['url']))
        groups.append(f'<details class="site-map-group" data-map-group><summary>{escape(family)}<span data-group-count>{len(selected)}件</span></summary><ul>'+''.join(entry_html(entry) for entry in selected)+'</ul></details>')
    routes = ''.join('<article class="site-route"><h3>'+escape(title)+'</h3><p>'+escape(desc)+'</p><ol>'+''.join('<li><a href="'+escape(url,quote=True)+'" data-google-vignette="false"><small>'+role+'</small>'+escape(label)+'</a></li>' for label,role,url in steps)+'</ol></article>' for title,desc,steps in ROUTES)
    nav = ''.join(link(url,name) for name,url in [('ゲーム','/games/'),('ツール','/tools/'),('資料室','/library/'),('制作ノート','/notes/'),('実験室','/experiments/'),('掲示板','/bbs/')])+'<a href="/sitemap/" aria-current="page" data-google-vignette="false">サイトマップ</a>'
    filters = '<button type="button" data-purpose="" aria-pressed="true">すべて</button>'+''.join(f'<button type="button" data-purpose="{key}" aria-pressed="false">{escape(value[0])}</button>' for key,value in PURPOSES.items())
    return f'''<!doctype html>
<html lang="ja"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>サイトマップ｜どこに何がある？｜Altchan</title>
<meta name="description" content="アルちゃんのゲーム・創作ツール・教科書・実験・設定資料を目的とテーマから探せます。各ページの入口と、そこから行けるページを案内します。">
<link rel="canonical" href="{ORIGIN}/sitemap/"><meta property="og:title" content="アルちゃんのサイトマップ"><meta property="og:description" content="遊ぶ・つくる・学ぶ・試す。ページの入口とつながりが分かる案内です。"><meta property="og:url" content="{ORIGIN}/sitemap/"><meta property="og:type" content="website">
<link rel="icon" href="/altchan-pages/assets/cat.png"><link rel="stylesheet" href="/altchan-pages/assets/site.css"><link rel="stylesheet" href="/altchan-pages/assets/retro.css"><link rel="stylesheet" href="/altchan.css"><link rel="stylesheet" href="/assets/site-navigation.css?v=20261230"><script src="/assets/site-map.js?v=20261230" defer></script>
</head><body><a href="#main" class="skip">本文へ移動</a>
<header class="mast"><div class="wrap bar"><a class="brand" href="/" data-google-vignette="false"><img src="/altchan-pages/assets/cat.png" width="40" height="40" alt="">Altchan</a><nav class="nav" aria-label="メインメニュー">{nav}</nav></div></header>
<main class="wrap site-map" id="main"><p class="site-map-kicker">ALCHAN / SITE GUIDE</p><h1>どこに、何がある？</h1><p class="site-map-lead">やりたいことから入口を選び、気になった題材の「読む・試す・つくる」へ。<br>ページ名やキーワードで探すと、そこへ入る道と、その先のページも分かります。</p>
<nav class="site-map-jump" aria-label="サイトマップの目次"><a href="#purposes">目的から探す</a><a href="#routes">題材ごとのつながり</a><a href="#pages">全ページを探す</a></nav>
<section id="purposes" aria-labelledby="purpose-title"><h2 id="purpose-title">目的から探す</h2>{purpose_grid()}</section>
<section id="routes" class="site-map-section" aria-labelledby="route-title"><h2 id="route-title">題材ごとのつながり</h2><p>同じ題材を、読む・動かす・つくるの順でたどれる入口です。矢印の先も、直接開けます。</p><div class="site-route-grid">{routes}</div></section>
<section id="pages" class="site-map-section" aria-labelledby="page-title"><h2 id="page-title">全ページを探す</h2><p>テーマを開くと、ページの役割と入口が分かります。「このページから行ける先」には、ページ内にあるリンク先をまとめています。</p>
<form class="site-map-search" data-map-search role="search" hidden><label for="page-query">ページ名・題材・やりたいことで検索</label><div class="site-search-row"><input id="page-query" name="q" type="search" placeholder="例：時計、化学、3DCG、ドット絵" autocomplete="off" aria-controls="page-index"><button type="button" data-map-clear>クリア</button></div><div class="site-map-filters" aria-label="目的で絞り込む">{filters}</div><p class="site-search-note">複数の言葉は空白で区切れます。検索はこのページの中で行います。</p></form>
<div class="site-search-state"><output data-map-count aria-live="polite">ページ・作品の入口 {len(entries)}件</output><span>テーマ名を押すと開きます</span></div>
<div class="site-index-grid" id="page-index">{''.join(groups)}</div><p class="site-search-empty" data-map-empty hidden>見つかりませんでした。言葉を短くするか、「すべて」を選んで探してみてください。</p>
</section><div class="site-map-footer"><p>ゲームや制作ツールの本体、解説、公開中の教材を案内しています。章内の細かな項目は各ページの目次をご利用ください。</p><p>{link('/','ホームへ')}　／　{link('/#works','作品一覧へ')}　／　{link('/about/#contact','お問い合わせ')}</p></div></main>
<footer class="foot"><div class="wrap"><div class="pair">{link('/','ホーム')}{link('/sitemap/','サイトマップ')}{link('/about/','運営者情報')}{link('/privacy.html','プライバシーポリシー')}</div><small>© Altchan</small></div></footer></body></html>
'''

# Each collection is rendered into the marked categories before scanning HTML.
# The first occurrence supplies the parent in the sitemap.
SECTIONS = {
    'games/index.html': {
        'also-play': ('探索・戦役・別モード', 'campaigns'),
        'pack': ('ゲームパックから選ぶ', 'cards sports boards tofu'),
        'table': ('サイコロとマインスイーパー', 'dice mines'),
        'reference': ('作品別の図鑑と資料', 'guide guides studio'),
    },
    'tools/altspice/index.html': {
        'history': ('鍵・服飾・型紙', 'history dress'),
    },
    'tools/index.html': {
        'tailor': ('機械と服の設計', 'history dress mechanics watch'),
        'pictures': ('ドット絵・演出・立体', 'draw'),
        'workspace': ('ゲームの制作と素材', 'studio'),
        'audio': ('音づくりと試聴', 'audio strings percussion effects nature places'),
        'extra': ('作図・模様・暮らし', 'geometry'),
    },
    'library/index.html': {
        'museum': ('機械と服飾の資料', 'history mechanics watch'),
        'games': ('ゲームの図鑑と資料', 'guides'),
    },
    'experiments/index.html': {
        'design': ('設計して動かす', 'anatomy history mechanics dress'),
        'listening': ('楽器と効果音の実験', 'audio strings percussion effects nature places'),
    },
}

def update_collections() -> list[dict]:
    data = json.loads((ROOT/'scripts/collections.json').read_text(encoding='utf-8'))
    items = {}
    used = set()
    for path, sections in SECTIONS.items():
        file = ROOT/path
        text = file.read_text(encoding='utf-8')
        for anchor, (heading, keys) in sections.items():
            start = f'<!-- COLLECTION:{anchor} -->'
            end = f'<!-- /COLLECTION:{anchor} -->'
            if text.count(start) != 1 or text.count(end) != 1:
                raise ValueError(f'Missing or duplicated collection {path}#{anchor}')
            out = [f'<section class="shortcuts" id="{anchor}"><h2>{escape(heading)}</h2>']
            for key in keys.split():
                used.add(key)
                block = data[key]
                title = block['title']
                fold = len(block['pages']) > 12
                if fold:
                    out.append(f'<details><summary>{escape(title)}（{len(block["pages"])}件）</summary>')
                elif len(keys.split()) > 1:
                    out.append(f'<h3>{escape(title)}</h3>')
                out.append('<ul>')
                for url, label, *details in block['pages']:
                    if not url.startswith('/') or own_url('/',url) != url:
                        raise ValueError('Check local URL '+url)
                    desc = details[0] if details else ''
                    hint = '<small>'+escape(desc)+'</small>' if desc else ''
                    out.append(f'<li><a href="{escape(url,quote=True)}" data-google-vignette="false">{escape(label)}{hint}</a></li>')
                    if url in items: continue
                    owner = url.split('/')[1]
                    items[url] = dict(url=url, title=label, description=desc, purpose=block['purpose'],
                        topic=block['topic'], kind=block['kind'], parentUrl=page_url(file,ROOT)+'#'+anchor,
                        links=[], keywords=owner+' '+title, sourceRepo='catalog', sourcePath=path)
                out.append('</ul>')
                if fold: out.append('</details>')
            out.append('</section>')
            before, tail = text.split(start)
            _, after = tail.split(end)
            text = before + start + '\n' + '\n'.join(out) + '\n' + end + after
        file.write_text(text, encoding='utf-8')
    if set(data) != used: raise ValueError('Unused collections: '+str(set(data)-used))
    return list(items.values())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--shared-root', type=Path)
    args = parser.parse_args()
    update_home_guide()
    collections = update_collections()
    snapshot = ROOT/'scripts/shared-navigation.json'
    if args.shared_root:
        if not args.shared_root.is_dir(): parser.error('shared root does not exist')
        shared = scan(args.shared_root, 'altchan-pages/')
        snapshot.write_text(json.dumps(shared,ensure_ascii=False,indent=2)+'\n')
    elif snapshot.exists(): shared = json.loads(snapshot.read_text())
    else: parser.error('Pass --shared-root for the first build')
    pages = scan(ROOT) + shared
    known = {e['url'] for e in pages}
    for entry in catalog() + collections:
        if entry['url'].startswith('/gamepack/#'):
            entry['keywords'] += ' GAMEPACK ゲームパック'
            entry['parentUrl'] = '/games/#pack'
            if entry['url'] == '/gamepack/#lab':
                entry['kind'] = '実験'
                entry['purpose'] = 'try'
        if entry['url'] not in known: pages.append(entry); known.add(entry['url'])
    pages.append({'url':'/sitemap/','title':'サイトマップ','description':'目的と題材からページを探し、入口とつながりを確認します。','purpose':'guide','topic':'入口・一覧','kind':'一覧','parentUrl':'/','links':[],'sourceRepo':'tomtomyoung.github.io','sourcePath':'sitemap/index.html'})
    pages.sort(key=lambda e:(FAMILIES.index(e['topic']),e['url']))
    if len({e['url'] for e in pages}) != len(pages): raise ValueError('Duplicate page URLs')
    target = ROOT/'sitemap';target.mkdir(exist_ok=True)
    (target/'pages.json').write_text(json.dumps({'version':1,'pages':pages},ensure_ascii=False,indent=2)+'\n')
    sitemap = render(pages)
    destinations = {e['url']: set(e['links']) for e in pages}
    for entry in collections:
        category = urlsplit(entry['parentUrl']).path
        if entry['url'] not in destinations[category]:
            raise ValueError(f"Missing direct link in {category}: {entry['url']}")
    parser_map = Metadata()
    parser_map.feed(sitemap)
    missing = set(destinations) - {link['href'] for link in parser_map.links}
    if missing: raise ValueError(f'Missing sitemap links: {sorted(missing)}')
    (target/'index.html').write_text(sitemap)
    old = ET.parse(ROOT/'sitemap.xml')
    ns = {'s':'http://www.sitemaps.org/schemas/sitemap/0.9'}
    urls = {e.text for e in old.findall('.//s:loc',ns) if e.text}
    # Old bundled games now redirect to the live project.
    urls -= {ORIGIN + old_path for old_path in ('/physics/keshigomu/', '/physics/keshigomu-3d/', '/physics/keshigomu/guide/')}
    # These lessons now live in the learning library; AltSpice itself remains a tool.
    urls -= {ORIGIN + old_path for old_path in MOVED_ENGINEERING_PAGES}
    for entry in pages:
        u = urlsplit(entry['url']);urls.add(ORIGIN + u.path)
    text = '<?xml version="1.0" encoding="UTF-8"?>\n<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'+''.join('  <url><loc>'+escape(u)+'</loc></url>\n' for u in sorted(urls))+'</urlset>\n'
    (ROOT/'sitemap.xml').write_text(text)
    print(json.dumps({'pages':len(pages),'sharedArticles':len(shared),'topics':dict(Counter(e['topic'] for e in pages)),'xmlUrls':len(urls)},ensure_ascii=False))

if __name__ == '__main__': main()
