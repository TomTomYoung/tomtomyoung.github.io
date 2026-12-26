# アルちゃんの数学教室　Lv.201〜220

初項 1、公比 Y の等比数列の和を Gₙ(Y) とします。次の2種類の証明を生成します。

- d が 1〜36、n が 2〜8、次数 d(n−1) が 72 以下の150例について、Gₙ(Xᵈ) と生成した積が任意の整数 X で等しいこと、X ≧ 2 で各因数が 3 以上になること。
- n ≧ 2、u,v ≧ 1、s,t ∈ {−1,1} について、Gₙ(Xᵘ⁺ᵛ) ＝ Gₙ(sXᵘ) Gₙ(tXᵛ) が全整数 X で成立する必要十分条件。両辺が X ＝ 1 と X ＝ 2 で等しいこととも同値です。成立なら全称命題、不成立なら値を示して否定する命題を出力します。

## 実行

Python 3.12、Lean 4.24.0、標準ライブラリを使用します。Lean のバイナリに PATH を通し、展開した Formulas ディレクトリから実行してください。Python の最適化オプションを使うと検査の一部が無効になるため、通常の設定で実行します。

    python build.py
    python test.py

初めのコマンドで CSV、証明、登録表、依存公理の記録を再生成します。次のコマンドで別の計算方法による照合、単独ファイルの検査、意図的に壊した証明の拒否を確かめます。

引数は順に n u v s t。出力には共通の補題も含まれます。ファイルの文字コードは UTF-8 です。次は n ＝ 3、u ＝ 2、v ＝ 4 で X ＝ 2 を反例として出力します。

    python solve.py 3 2 4 1 -1 > MyCase.lean
    lean -s65536 -j4 -DwarningAsError=true MyCase.lean

成立する例では、次のように指数をそろえます。

    python solve.py 101 11 11 1 -1 > Odd.lean
    lean -s65536 -j4 -DwarningAsError=true Odd.lean

## ファイル

- derive.py は Xᵏ − 1 の多項式除算、積の検査、まとめ方の列挙と Sum2.lean〜Sum8.lean の生成を行います。係数列は定数項から昇順です。data.json は全150行の係数列です。
- reference.py は Lv.195 の9例。compare.py が生成後に各因数の全係数を比較します。照合結果は previous.csv にあります。
- Poly.lean は係数の計算、等比和の読み取り、下限の証明。Group.lean は空の組がなく各因数を一度使う組み替えの正当性を証明します。
- book.py は Register.lean を生成します。checked150・scope・distinct・counts で行の正当性、対象範囲、重複、件数を確認します。
- fit.py は7,564候補を展開し、与えた8条件の部分集合256通りから誤判定がなく最も短い条件を探し、Inferred.lean に書き出します。Pattern.lean の一般補題は人が設計したものです。
- Route.lean の routeCorrect が証明または反例の選択を保証します。solve.py は個別の命題を単独で検証できる形にします。
- build.py は Lean を実行し、Audit.lean から199件の依存公理を照合します。許容する公理は propext、Classical.choice、Quot.sound です。記録は audit.txt と tests.txt にあります。
- identities.csv は全150例、atoms.csv は全73種類、groupings.csv は42,597通りの組み替えです。groups 欄は空白で因数番号、スラッシュで組を区切ります。index は各 (d,n) 内で1から始まります。
- signed.csv は符号付きの全候補です。match が1なら成立、0なら不成立です。rejected_at は最初に検出した代入値、first_wrong_power は最初に異なる次数、expected と actual はその次数での左辺と右辺の係数です。rules.csv は全256通りの比較です。

## 検証範囲

因数の既約性、任意の分解の網羅性、検査点の個数の最小性は主張しません。組み替え表の件数、候補の集計、前章との比較は Python の検査です。Lean の一般定理は二点判定と三条件の同値性を特定の形の等比和について保証します。任意の多項式に対する二点判定には使えません。
