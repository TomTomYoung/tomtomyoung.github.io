# アルちゃんのドット絵

トップページでネコの隣に表示する透過素材です。青〜水色のショートヘア、大きな青緑の目、ピンクの服を、提供された3枚のキャラクター画像から取り入れました。

画像は組み込みの画像生成機能で作成しました。公開用の `alchan-pixel-v1.webp` は1070×1470ピクセルです。元のPNGをWebPに圧縮し、アルファチャンネルは元画像と同じ値を保持しています。ページでは風景のドットの大きさに合わせて縮小表示します。

## 生成プロンプト

```text
Create one transparent-background pixel-art character sprite for the existing Altchan personal homepage. Use the three provided images as character identity references.
The character is Alchan, a cheerful small anime mascot girl. Preserve short, fluffy, tousled ice-blue hair with side tufts and a tiny upward tuft, softly rounded face, large luminous cyan-turquoise eyes, and a friendly small open-mouth smile. The first image guides eye color and blue hair. The third image guides the cheerful simplified face. The second image guides the casual outfit: a loose bright coral-pink T-shirt and matching pink shorts, the shirt with the small centered word Alt in yellow and a little cyan accent. Complete the outfit with small dark blue sneakers with pale soles.
Create a polished true low-resolution 16-bit pixel sprite, approximately a 64-by-88 logical pixel grid magnified with crisp nearest-neighbor square pixels. Every pixel cluster is deliberately placed, with clean stepped edges, a restrained palette, dark navy one-pixel outlines, and 2–3 flat shade tones per material. Give her compact three-head-tall mascot proportions and a clean readable silhouette. Full body from the hair tips to both shoes, feet on a shared baseline. She stands comfortably, body angled slightly to screen-left, eyes looking gently left toward a cat that will be placed separately on the website, one small hand lifted in a friendly greeting and the other arm relaxed. Warm, wholesome, playful mood. This is one isolated sprite centered with a small even transparent margin. Preserve a real alpha-transparent background around the entire figure. All visible background pixels are transparent. The image consists solely of this one character.
```
