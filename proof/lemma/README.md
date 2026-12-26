# 等比数列の和を四つの因数に分ける補題を探す　Lv.161〜180

Python 3.12 と Lean 4.24.0 を使用。Mathlib、追加の Python パッケージは不要です。すべてのファイルを同じ場所に展開し、このフォルダで実行します。生成済みの証明と記録を同梱しています。再実行すると同名の出力を置き換えます。

## 一つだけ調べる

```sh
python prove.py 6 2 3 6
python prove.py 6 2 3 3
python prove.py 30 2 3 6
```

引数は a, i, j, c の順。1 + t + … + t^(n−1) を G_n(t) と書きます。t,n ≥ 2 かつ gcd(n,c)=1 の下で、G_n(t^a) を G_n(t), G_n(t^i)/G_n(t), G_n(t^j)/G_n(t) と残った因数の積にできるかを問います。全因数が 2 以上の整数であり、二つの商が互いに素であることも要求します。別の分解が存在する可能性は、その手順の失敗だけでは排除できません。

a は 4,5,6,8,9,10,12,15,18,20,24,30,36,60。2 ≤ i < j < a。c は 1,2,3,5,6,10,15,30。prove.py は search.csv を読み、Lean の検査が通ると Case_ から始まる単独の証明ファイルを書き出します。ブラウザから保存した証明も単独で検査できます。

```sh
lean -s65536 -j4 -DwarningAsError=true Case_6_2_3_6.lean
```

## 全件を再生成する

```sh
python build.py
python test.py
```

audit.txt の最終行は PASS: 159 audited declarations. です。テストの標準出力は tests.txt に収録しました。build.py はコンパイルと依存公理を検査します。許容した標準公理は propext, Classical.choice, Quot.sound です。test.py は候補表を独立した判定式と照合し、追加の値、単独証明、わざと壊した証明も検査します。

## 読む順序

1. plans.csv は前章で固定した 336 課題。mine.py は保留 33 課題のうち四因数を要求する行から指数の約数を集め、4 以上を採用します。t = 2,3 と n = 2…11 の観測により 26,344 行を分類します。search.csv に全行、lemmas.csv に最弱の条件を残した 33 行、drop.csv に 83 回の条件除去、rules.csv に 256 通りの連言と誤りの数を出力します。keep は採用、strong は成立するが条件が強すぎるもの、fail は反例です。
2. certify.py が最短の完全一致条件から Found.lean の learned と個別の補題を生成します。Kernel.lean の商の合成、Bridge.lean の不等式などは手で準備した原理です。Weakened.lean は採用した条件から一つずつ制約を外した反例を検査します。
3. Batch.lean と complete.py が出力する Complete.lean は CSV を参照せず、分類定理 classification と集計 totals を Lean で証明します。組が不適なら t=2,n=7 を検査し、条件が不足なら t=2,n=2,3,5 のいずれかを使います。対象言語の外での必要性は主張しません。Transfer.lean は新しい五つの指数への十分条件の適用です。
4. retry.py は explore.py, emit.py に新補題を候補として渡し、保留 33 件に対して補題の有無、操作時の倍率上限 6 と 10 を組み合わせます。results.csv の new,wide,both は各変更で証明が得られたかを示します。L6_2_3@5 は t=x^5 で補題 L6_2_3 を使うことを表します。Use.lean に成立 9 件、No.lean に否定 11 件を出力します。反例は x=2…22, k=0…3, d(n−1)≤64 で、和が百万以下の素数 h−1 個以内の積になる場合を調べました。Small.lean, Count.lean はその積に h 個の因数を持たせられないことを証明します。保留は未判定です。前回判定済みの 303 件の証明は前章 Design.zip にあります。
5. 既存の Base.lean, Primitives.lean, Evidence.lean, Count.lean は前章から継承。元の探索結果と生成器は https://tomtomyoung.github.io/proof/design/ にあります。
