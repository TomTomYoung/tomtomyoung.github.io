# アルちゃんの数学教室　Lv.221〜240

Gₙ(Y) は初項 1、公比 Y、項数 n の等比和です。整数 X について Gₙ(Xᵈ) ＝ Gₐ(sXᵘ) Gᵦ(tXᵛ) を判定します。項数 n,a,b ≧ 2、指数 d,u,v ≧ 1、符号 s,t は ±1。途中の二つの因数を交換した式も別の入力として記録します。

## 再現

展開した Blocks フォルダから実行します。Python 3.12、Lean 4.24.0、標準ライブラリを使用します。通常モードの Python と PATH に登録した lean が必要です。

    python build.py
    python test.py
    python expand.py

build.py は前章の Poly.lean と Pattern.lean をコンパイルし、補題探索を実行します。Trial.lean は検査後に削除する一時ファイルです。失敗した候補の出力は gap.txt と trials.csv に残ります。成功した補題と分類定理から証明と登録表を再生成し、依存公理を検査します。test.py は独立に両辺を再計算し、誤りを入れた証明を Lean が拒否することを確かめます。expand.py は全756,000行を expanded.csv に出力します。

個別の証明は引数を n d a u b v s t の順に渡します。出力は UTF-8 の単独ファイルです。

    python solve.py 6 1 2 1 3 2 1 1 > Good.lean
    lean -s65536 -j4 -DwarningAsError=true Good.lean
    python solve.py 6 1 2 1 3 3 1 1 > Bad.lean
    lean -s65536 -j4 -DwarningAsError=true Bad.lean

## 証明の読み方

- synth.py が積の候補100式を比較し、選んだ形の帰納法で失敗したとき、Lean が見つけられなかった部分式と目標から添字の対応を抽出します。216式のうち検査と構造の両方に合う分割を選び、帰納変数を変えて試し直します。符号の候補24式では既存補題の引数を変えて試します。候補の文法、書き換え手順の候補、必要条件の証明は人が設計しています。
- gap.txt と gap.json に失敗時の目標と照合結果、products.csv、shift.csv、signs.csv に候補の全判定、trials.csv に試行結果が入ります。有限個の代入を通っただけの候補は未証明です。
- Discovered.lean の splice、tile、alternate が生成した三つの補題です。Steps.lean と Necessity.lean で必要な条件を証明します。AllShapes.lean の classification と twoPoints が一般定理、Guard.lean の guardCorrect が判定手順の保証です。select は成立なら 0、失敗なら等式が崩れる代入値 1 または 2 を返します。
- Catalog.lean は成立98例、2だけで誤判定する45例、範囲外4例を個別に検証します。Census.lean の forcedLength は X ＝ 1 で n が決まることを証明します。そこから全21,600行を24群に分け、該当する行と一致すること、98件・うち異なる項数70件、重複なしを確認します。
- audit.txt は230定理の依存公理の記録です。許容する公理は propext、Classical.choice、Quot.sound です。tests.txt は再試験の記録です。数値の列挙と集計は Python でも独立に実行します。

## 収録範囲

n は 2〜36、a,b は 2〜6、d,u,v は 1〜6、s,t は ±1 です。合計 35 × 25 × 216 × 4 ＝ 756,000 通りです。

grid.csv は n の35通りを1行にまとめます。pass1 は X ＝ 1 で一致する n、pass2 は X ＝ 2 で一致する n、identity は全整数で一致する n です。空欄は該当なし。固定した d で Gₙ(2ᵈ) は項数を増やすと正の項を一つ足すため、各欄に入る n は高々一つです。

matches.csv は全98例、coincidences.csv は 2 だけでは区別できない45例です。method は tile が連続した組への分割、alternate が2項と奇数項、odd が等しい奇数項、末尾の Swap は順序交換、at1 と at2 は反例の値です。

一般定理には列挙の上限がありません。形式の異なる任意の多項式に対する判定や、すべての数学的な補題を発見する機能は扱っていません。
