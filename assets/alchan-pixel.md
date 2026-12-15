# アルちゃんのホームページ用ドット絵

## 標準の参照

2026-12-15 の指定に従い、提供された3枚のうち左端の画像を標準にしています。丸みのある青いショートボブ、斜めに分かれる長めの前髪、青緑の大きな瞳、閉じた口の穏やかな微笑み、グレーのハイネックが基準です。

今回の素材では、標準画像に写っていない部分を、淡い灰色の長袖の上着、濃紺のパンツ、チャコールの靴で補完しています。この服装の補完と、ホームページ用に省略した体格は、提供画像から確認できる設定とは区別します。ピンクの Alt シャツと尖った髪を採用した初版は、この標準を満たさない旧案です。

## 公開中の素材

`alchan-pixel-v2.webp` をトップページのネコの右隣に配置しています。元画像は組み込みの画像生成機能で作成した1024×1536のRGBA PNGです。WebPはロスレス圧縮で、アルファチャンネルを同一に保持しています。

ネコと並べたときの違和感を減らすため、大きな四角い面、太い階段状の輪郭、少ない陰影で描くよう指定しました。生成プロンプトの論理ピクセル数は表現の目安であり、生成物が厳密な48×72の整数格子や14色パレットを持つことを示すものではありません。ブラウザーでは `image-rendering: pixelated` で表示します。

人物と海辺の背景は同じ倍率と水平移動量で動かします。足元の位置を新素材の余白に合わせて調整し、スマートフォンではネコとアルちゃんが画面内に並ぶ配置を維持しています。

## 確認した表示と操作

320、375、690、768、980、981、1100、1280、1440pxの画面幅で、画像の読み込み、画像の欠け、横方向のはみ出し、全作品を見るボタンとの重なりを確認しました。375pxと1280pxは、背景のネコと並べたスクリーンショットで目視確認しています。全作品を見るボタン、作品検索、検索解除も確認済みです。

## 生成プロンプト

組み込みの画像生成を使用しました。参照1はユーザー指定の左端の標準画像、参照2は既存の `altchan-pages/assets/coast.png` です。参照元のユーザー画像そのものは、このリポジトリに保存していません。

```text
Use case: stylized-concept
Asset type: the Alchan character sprite for an old personal homepage.
Reference image 1 defines the character identity. Reference image 2 defines the pixel-art rendering style and pixel size.
Create Alchan as a simple authentic coarse-grid game sprite matching the cat in reference 2. The character has a smooth rounded short blue bob, curved side volume, a side part, long diagonal bangs, blue-green eyes, a small quiet smile, and a charcoal-gray high neck, all following reference 1. Her expression is calm and friendly.
Complete her outfit with a simple pale-gray long-sleeve jacket, dark navy trousers, and small charcoal shoes. Full body, standing, angled slightly toward screen-left; one small mitten-like hand lifted to greet the cat.
Make the whole character approximately 3.5 heads tall. The entire sprite fits a 48-column by 72-row logical pixel canvas. Each logical pixel is a very large crisp square, uniformly enlarged at nearest-neighbor scale for export. A face uses about 12 columns of pixels; each eye uses a few clear cyan and navy pixels. The hair uses a few large blue clusters, with the rounded silhouette represented by square stair steps. The jacket, limbs, and shoes are compact block shapes.
Use the same flat pixel language as the cat: broad solid fills, one-logical-pixel dark navy outlines, 2 shade tones per material, about 14 colors overall. Every detail sits on the same coarse square grid. Clear, sparse pixel clusters. Opaque pixels meet fully transparent pixels at sharp stepped edges. Keep a small even transparent margin. Export one isolated full-body sprite with a real alpha-transparent background.
```

## 旧版

`alchan-pixel-v1.webp` は差し替え前の素材として残しています。トップページからは参照していません。
