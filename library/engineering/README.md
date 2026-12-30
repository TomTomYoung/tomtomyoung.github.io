# 機械とものづくりの教室

AltSpiceにあった学習ページを、アルちゃんページの資料室へ移設したものです。教材の本文・図・計算・実験操作はこのディレクトリで動作します。CAD、回路図、型紙の編集は引き続きAltSpiceを開きます。

公開入口: https://tomtomyoung.github.io/library/engineering/

## 教材と元データ

| 教材 | 移設先 | 元データ |
| --- | --- | --- |
| 鍵と錠の歴史・全10章 | `locks.html` | AltSpiceの同名ページと鍵の実験モジュール |
| ねじ・ボルト・ナット・歯車 | `elements.html` | AltSpiceの同名ページと`elements/` |
| ぜんまい | `spring.html` | AltSpiceの同名ページとばねの計算モジュール |
| 輪列と脱進機 | `drive.html` | AltSpiceの同名ページと駆動・接触の計算モジュール |
| 時計の周期と接触力 | `dynamics.html` | AltSpiceの同名ページと動力学の表示モジュール |
| 服飾の歴史・18着 | `fashion.html` | `sewing-wardrobe.js`の解説・36本の資料リンクと、既存の3D試着室 |

取り込み元は `TomTomYoung/AltSpice` のコミット `7c873fe4fd476ea975c5dc0e81ebb88ea9375d51` です。ファイル一覧と加工したファイルは [source.json](source.json) に記録しています。Three.jsのライセンス表記は配布ファイル内に保持しています。

## 更新手順

本サイトのリポジトリルートで実行します。`--ref`には確認済みのAltSpiceコミットを指定してください。

```sh
python3 scripts/import_engineering_lessons.py --source ../AltSpice --ref 7c873fe4fd476ea975c5dc0e81ebb88ea9375d51
node scripts/build_fashion_lesson.mjs
node scripts/build_fashion_lesson.mjs --check
python3 scripts/build_navigation.py
```

取り込みは指定コミットの追跡ファイルを読みます。AltSpiceの作業中の変更は読みません。5本のHTMLには、共通ナビゲーション、canonical、末尾の広告を付けます。`locks.js`と`dynamics-ui.js`にある編集画面へのリンクはAltSpiceの公開URLへ直します。旧ページ用の`LEARNING-LOCATION`マーカーは除去するため、移設先に転送処理を持ち込みません。

服飾史の本文と目次は、元のカタログから`build_fashion_lesson.mjs`で生成します。ページ外枠、広告、`fashion.css`、`fashion.js`、移設用の`sewing-studio.js`は取り込みで上書きしません。元の試着室を更新した場合は、この移設用アダプターも確認してください。

服飾史では、ページを開いただけで3Dダイアログを表示しません。章ごとのボタンから対応する服を表示します。CAD編集画面に依存していたボタンは、製図JSONを保存してAltSpiceで読み込む操作へ変更しています。SVG、DXF、GLBの出力と、常時着用するスポーツインナーは維持しています。

## 広告の配置

ハブと6教材の合計7ページを、`ads/reading-pages.json`に登録しています。各ページの`main`が完全に終わった後に手動広告を1枠だけ置き、本文と48px以上の余白を取ります。本文途中、実験の操作部、3Dダイアログの中には広告を置きません。

表示領域は最大728px幅、PCで高さ90px、スマホで高さ100pxです。画面に固定する追従広告ではありません。印刷時は隠し、配信なし・読込失敗時は枠を畳みます。既存の共通実装`assets/reading-ads.js`、`assets/reading-ads.css`、`assets/reading-ads-config.js`を使用します。

新しいURLは、所有者がAdSenseで設定済みの自動広告除外範囲`/library/`に含まれます。アカウントの設定・単位・確認手順はルートの[ADSENSE.md](../../ADSENSE.md)を参照してください。

## 公開と旧URL

先に本サイトを公開して新URLが開くことを確認し、その後AltSpice側の学習リンクと旧5ページの転送を公開します。転送は公開中の旧5URLだけに適用し、クエリと章アンカーを保持します。AltSpiceの編集画面、ローカルファイル、localhostは転送しません。

トップ、制作物・ツール一覧、資料室、実験室、サイトマップから新しい教室へ到達できます。ナビゲーションの生成元は`scripts/collections.json`と`scripts/build_navigation.py`です。既存の時計・ボールペン・腕時計・回路教材はそれぞれの公開URLを維持しています。

## 2026年12月30日の差分確認

Chromium 141で、7ページをPC 1440×900とスマホ390×900の計14条件で開いて確認しました。全条件でJavaScriptエラー、ローカル資産の欠落、横はみ出しはありません。広告は各1枠、`main`の外、余白48px以上で、印刷時には非表示です。検収には代替の広告枠を使用し、実広告への表示要求・クリックは発生させていません。

鍵の章切替、CADへのリンク、ぜんまい・輪列の再生、時計の摩擦条件の切替、服飾史のダイアログ開閉を確認しました。服飾史は別途PC 1440×900とスマホ390×844で、服の選択、歩行・停止、製図JSON出力、閉じた後のフォーカス復帰を確認しています。

計算・形状の元ファイルは、編集画面へのURLを直した2本と服飾史のアダプターを除き保持しています。物理計算全体の長時間試験と実広告の配信状況は、この移設の検収対象には含めていません。
