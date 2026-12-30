# AdSense の掲載設定

対象サイト: <https://tomtomyoung.github.io/>

パブリッシャーID: `pub-3158661764333175`

## 資料・学習ページ: 本文末尾に1枠

資料室、辞典、数学教材、技術解説など104ページに、本文・操作領域が終わった位置の手動ディスプレイ広告を1枠置きます。対象は `ads/reading-pages.json` で管理しています。内訳はこのリポジトリ41ページ、共有記事リポジトリ `TomTomYoung/altchan-pages` の63ページです。

広告ユニットはサイト所有者が2026-12-30に提供した「資料・勉強ページ_記事末尾」です。

- publisher: `ca-pub-3158661764333175`
- slot: `2556836259`
- 位置: 原則として `main` の直後。記事本文・目次・図・数式・実験操作には差し込みません。
- 数: 1ページ1枠。自動リフレッシュはしません。
- 大きさ: ページ幅に収まる可変幅、最大728px。広告本体の高さはスマホ等で100px、800px以上の画面で90px。
- 表示: 「広告」のラベル、本文から48pxの余白。追従やオーバーレイにはしません。印刷時は非表示です。
- 配信できない場合: loaderの失敗や `data-ad-status="unfilled"` では、枠とラベルを隠します。

レスポンシブ広告を公式の可変幅・固定高さの方式に調整し、`data-ad-format="auto"` と `data-full-width-responsive="true"` は付けていません。広告のiframe、内容、クリック動作には手を加えません。

共通の実装は次の3ファイルです。

- `assets/reading-ads-config.js`: publisher・slotと管理画面設定の確認状態。
- `assets/reading-ads.js`: 対象ページの1枠のみを初期化。Google loaderは1本、広告要求は1回です。
- `assets/reading-ads.css`: 操作領域から離した配置、固定高さ、スマホ対応、印刷設定。

既存の自動広告コードがあった対象8ページは、重複を避けるため共通の手動広告処理へ移行しています。

## AdSense管理画面の設定

手動枠を置くだけではAuto adsは停止しません。サイト所有者は2026-12-30に、下記7階層を「このセクションのすべてのページ」でページ除外に追加し、「既存の広告を最適化する」をオフにして保存したと回答しています。管理画面の状態は所有者の回答に基づきます。

- `https://tomtomyoung.github.io/library/`
- `https://tomtomyoung.github.io/dictionary/`
- `https://tomtomyoung.github.io/math50/`
- `https://tomtomyoung.github.io/proof/`
- `https://tomtomyoung.github.io/altchan-pages/`
- `https://tomtomyoung.github.io/tools/altspice/`
- `https://tomtomyoung.github.io/tools/circuits/`

この除外はAuto adsに対するものです。対象の手動ディスプレイ広告は、上で指定した位置に表示します。管理画面の変更反映には最大1時間かかることがあります。機械可読の一覧は `ads/reading-auto-exclusions.json` です。

上の設定が未確認の場合は、configの `autoAdsExcluded` と `existingAdsOptimizationOff` を `false` にします。両方が `true` になるまで、今回の共通処理から外部広告スクリプトを読み込みません。

リンクの `data-google-vignette="false"` は既存どおり維持します。この属性は個々のリンククリックによる全画面広告の抑制であり、アンカー・サイドレールや全画面広告の追加トリガーを停止する設定ではありません。

## 従来の自動広告を維持するページ

以下の6ページは今回の手動広告移行の対象外で、既存の非同期AdSenseコードを1回ずつ維持しています。

- `index.html`
- `games/index.html`
- `tools/index.html`
- `experiments/index.html`
- `notes/index.html`
- `world/index.html`

これらの自動広告の位置・掲載数・形式はAdSense管理画面で設定します。今回の手動広告の高さ・配置指定は、この6ページの自動広告を制御するものではありません。

## 対象外と保留

操作主体のゲーム・エディター・3D模型単体、転送、404、掲示板、プライバシーポリシーには今回の広告を追加しません。未公開作品を新たに公開する変更もありません。

化学の教科書 `experiments/chemistry/books.html` は、既存のCSPが外部スクリプト・通信を禁止しているため保留です。AdSenseの公式CSP統合はnonceを使う厳格なCSPを前提とし、現在の静的配信構成では別途設計が必要です。この変更ではCSPを削除・緩和しません。

ルートの `ads.txt` は次の登録を維持します。

```text
google.com, pub-3158661764333175, DIRECT, f08c47fec0942fa0
```

広告・Cookie・オプトアウトについては `privacy.html` で説明しています。

## ページを更新・追加するとき

対象ページの広告片は、次のコマンドで維持できます。Python 3の標準ライブラリのみを使います。

```sh
python3 scripts/update_reading_ads.py --shared-root ../shared
```

対象の増減は `ads/reading-pages.json` を更新します。新しいURLが上のAuto ads除外階層内にあることを確認します。範囲外のページを追加する場合は、管理画面の除外設定を先に追加します。CSPのあるページは、このスクリプトが変更を拒否します。

3DCG通読版とsharedの3つの理論記事は生成元にも広告片を組み込み済みです。再生成の際も、本文と操作の外に1枠という条件を維持します。

## 確認方法

実広告を表示・クリックして試験せず、ローカルでGoogle loaderと広告応答をスタブへ置き換えます。対象数、ID、コードの重複、失敗時の空白、PC・スマホでの幅と高さ、印刷時の非表示、操作への影響を差分確認します。管理画面のプレビューと配信結果は、このローカル確認とは別です。

## 公式資料

- [広告の導入方法と手動広告の位置制御](https://support.google.com/adsense/answer/7037624?hl=ja)
- [ディスプレイ広告ユニットを作成する](https://support.google.com/adsense/answer/9274025?hl=ja)
- [レスポンシブ広告コードを変更する](https://support.google.com/adsense/answer/9183363?hl=ja)
- [自動広告からページを除外する](https://support.google.com/adsense/answer/9262311?hl=ja)
- [自動広告の設定](https://support.google.com/adsense/answer/9305577?hl=ja)
- [リンクから全画面広告が表示されないようにする](https://support.google.com/adsense/answer/17016693?hl=ja)
- [全画面広告と追加トリガー](https://support.google.com/adsense/answer/16531962?hl=ja)
- [CSPとAdSenseの統合](https://support.google.com/adsense/answer/16283098?hl=ja)

更新日: 2026-12-30
