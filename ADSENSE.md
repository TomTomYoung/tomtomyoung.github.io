# AdSense の掲載設定

対象サイト: <https://tomtomyoung.github.io/>

パブリッシャーID: `pub-3158661764333175`

## サイト側の構成

Google公式の非同期AdSenseコードを、以下の14ページのheadに1回ずつ配置しています。初回は自動広告を使います。実際に表示する位置・形式・掲載数はAdSense管理画面で設定します。手動広告ユニットの `data-ad-slot` は使用していません。

- `index.html`
- `games/index.html`
- `tools/index.html`
- `experiments/index.html`
- `library/index.html`
- `notes/index.html`
- `world/index.html`
- `dictionary/index.html`
- `dictionary/animals/index.html`
- `dictionary/tofu/index.html`
- `tools/altspice/index.html`
- `tools/altspice/history/index.html`
- `tools/altspice/clocks/index.html`
- `library/clock-dynamics/index.html`

これらのページのサイト内移動リンクに `data-google-vignette="false"` を付けています。作品を開く際の全画面広告を防ぐためのGoogle公式属性です。ページ内の目次リンクは対象外です。この属性はアンカー広告やサイドレール広告を停止する設定ではありません。

操作中心のゲーム・エディター・物理実験画面、掲示板、プライバシーポリシー、転送ページには、今回の変更で広告コードを追加していません。新たなページを対象にするときは、この一覧を更新し、操作要素との位置関係を管理画面のプレビューで確認してください。共通JavaScriptへ一括で広告コードを挿入すると対象が広がるため、ページ単位で追加します。

ルートの `ads.txt` は既存の正しい登録を維持します。

```text
google.com, pub-3158661764333175, DIRECT, f08c47fec0942fa0
```

広告・Cookie・オプトアウトについては `privacy.html` で説明しています。

## AdSense管理画面での初期設定

サイト承認とコード設置だけでは、自動広告が有効になっていることを確認できません。管理画面の設定は別途必要です。

1. AdSenseの「広告」で `tomtomyoung.github.io` の編集画面を開く。
2. 「自動広告」をオンにする。
3. 初回は「ページ内フォーマット」のバナー広告を中心に、掲載数を少なめに設定する。
4. 「オーバーレイ フォーマット」のアンカー広告・サイドレール広告・全画面広告と、「インテント重視のフォーマット」はオフにする。
5. PC・スマホのプレビューで、作品検索、辞典の項目選択、小さな比較実験の操作部へ広告が割り込まないことを確認する。必要な領域は「除外エリア」に追加する。
6. 「サイトに適用」から保存する。Googleの案内では、表示に反映されるまで1時間ほどかかることがある。

EEA・英国・スイスのユーザーへパーソナライズド広告を配信する場合は、「プライバシーとメッセージ」でGoogle認定CMPによる同意メッセージの設定も確認します。

## 確認方法

実広告へのクリックや繰り返し表示でテストせず、ローカルで広告リクエストを遮断してUIを確認します。広告コードの重複、ID、head内への配置、掲載対象、リンク先、PC・スマホの横はみ出しを差分確認します。実広告の配置は管理画面のプレビューで確認します。

## 公式資料

- [自動広告を設定する](https://support.google.com/adsense/answer/9261307?hl=ja)
- [AdSenseコードを配置する場所](https://support.google.com/adsense/answer/9274516?hl=ja)
- [リンクから全画面広告が表示されないようにする](https://support.google.com/adsense/answer/17016693?hl=ja)
- [ページ内の除外エリア](https://support.google.com/adsense/answer/12626543?hl=ja)
- [Google認定CMP](https://support.google.com/adsense/answer/13554116?hl=ja)

更新日: 2026-12-30
