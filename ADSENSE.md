# AdSense の掲載設定

対象サイト: <https://tomtomyoung.github.io/>

パブリッシャーID: `pub-3158661764333175`

## 資料・学習ページ: 本文末尾に1枠

資料室、辞典、数学教材、技術解説など112ページに、本文・操作領域が終わった位置の手動ディスプレイ広告を1枠置きます。対象は `ads/reading-pages.json` で管理しています。内訳はこのリポジトリ49ページ、共有記事リポジトリ `TomTomYoung/altchan-pages` の63ページです。

広告ユニットはサイト所有者が2026-12-30に提供した「資料・勉強ページ_記事末尾」です。

- publisher: `ca-pub-3158661764333175`
- slot: `2556836259`
- 位置: 原則として `main` の直後。記事本文・目次・図・数式・実験操作には差し込みません。
- 数: 1ページ1枠。自動リフレッシュはしません。
- 大きさ: ページ幅に収まる可変幅、最大728px。広告本体の高さはスマホ等で100px、800px以上の画面で90px。
- 表示: 「広告」のラベル、本文から48pxの余白。追従やオーバーレイにはしません。印刷時は非表示です。
- 配信できない場合: loaderの失敗や `data-ad-status="unfilled"` では、枠とラベルを隠します。

レスポンシブ広告を公式の可変幅・固定高さの方式に調整し、`data-ad-format="auto"` と `data-full-width-responsive="true"` は付けていません。広告ユニットの寸法とメディアクエリは各HTML内の `style[data-reading-ad-size]` に記述し、外部CSSによる寸法指定には依存しません。広告のiframe、内容、クリック動作には手を加えません。

共通の実装は次の3ファイルです。

- `assets/reading-ads-config.js`: publisher・slotと管理画面設定の確認状態。
- `assets/reading-ads.js`: 対象ページの1枠のみを初期化。Google loaderは1本、広告要求は1回です。
- `assets/reading-ads.css`: 操作領域から離した配置、ラベル、スマホ対応、印刷設定。広告本体の固定高さは各HTML内で指定します。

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

### 既存104ページを追加した時点の確認結果（2026-12-30）

104ページの本文が、広告片の追加と既存Google loaderの整理を除いて元の内容と一致することを確認しました。対象外HTML、CSP、ads.txtは変更していません。広告片の更新スクリプトを再実行しても差分は生じません。

最終版はChromium 141で3DCG通読版、FEM解説、共有辞典をそれぞれ1440pxと390pxの表示幅で確認しました。広告は本文末尾の48px下に1枠、広告要求とloaderは各1回、PCは728×90px、スマホは358×100pxで、横溢れ・本文との重なり・JavaScriptエラーはありません。印刷では非表示です。前回Chromium 134で確認できなかった3DCG・FEMも、この環境でページ全体を読み込んで確認できました。

数学教室の「解答・解説」切替は、広告有効・無効とも1クリックで動作し、操作ボタンの位置も同一でした。1440×900px・倍率100%・初期ポインタ座標(0,0)からボタン中央まで、ブラウザ自動操作で記録したポインタ移動距離はいずれも1036.3 CSS pxです。これは自動操作の測定値で、人の操作時間を測った値ではありません。広告追加による操作回数や移動距離の増加はありません。

実広告へのクリックや広告配信数を増やす試験は行っていません。Googleから実際に広告が返るかどうかは、公開コードとローカル表示の確認とは分けて扱います。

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

## AltSpice教材の移設（2026-12-30）

`library/engineering/` の教室と6教材を追加しました。鍵・機械要素・ぜんまい・輪列・時計動力学・服飾史が対象です。教材全体のmain終了後に1枠を置き、3D表示のダイアログや計算操作内には配置しません。既存の `/library/` のAuto ads除外範囲に含まれます。移設の元データと同期手順は同フォルダのREADME.mdとsource.jsonを参照してください。
