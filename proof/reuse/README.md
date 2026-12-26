# アルちゃんの数学教室　Lv.261〜280　補題の自動登録と再利用

等比和の積から等比和1個を作る有限の証明探索です。入力と規則を決め、過去の証明から3入力・1出力の補題を拾い、その正しさと利用例をLeanで検査します。実験結果と教材は https://tomtomyoung.github.io/proof/reuse/ にあります。

## 再現方法

Reuse.zip を展開し、Reuse ディレクトリで実行します。Python 3.11以上の標準ライブラリと Lean 4.24.0 を使います。mathlibは使いません。Pythonの -O は外してください。Linuxで確認しています。

    python build.py
    python test.py
    python solve.py new P24_1 P2_1 P2_2 P2_4 M3_4 P3_4 > Demo.lean
    lean -s65536 -DwarningAsError=true Demo.lean

最後の2行で例H001の独立したLeanファイルを生成して検証します。左から方針、目標、入力の列です。H021 は P24_1 P2_1 M3_2 P3_2 M3_4 P4_2 を指定してください。P3_2 は G₃(X²)、M3_2 は G₃(−X²) です。Gₙ(Y) は第0項から第n−1項までのYのべきの和です。方針は old（基本操作のみ）、seen（最短の出典で観測した倍率のみ）、new（全倍率）、careful（全倍率で分割なしを先に探索し、失敗時だけ分割を1回許して再探索）です。失敗はこの規則と分割予算の範囲で証明を見つけられなかったという意味です。入力が大きくなると計算量も増えます。

## 259万8,960組の判定表

All.zip には verdicts.bin、heldout.csv、unpack.py、universe.csv とこの説明を収録しています。All または Reuse の中で以下を実行してください。Leanは不要です。

    python unpack.py 42516 42516
    python unpack.py 1 100000 > first.csv
    python unpack.py > all.csv

全件は約100 MBです。再計算には build.py の後に python evaluate.py --expand を使います。expanded.csv は同じ内容です。因数を n=2…5、指数=1…6、符号=P,M の順に並べ、48種類から重複を許して5個選ぶ非減少列を辞書順に番号付けします。行番号iは1始まり。バイト番号 (i−1)//4 の下位から 2×((i−1)%4) ビット右シフトした下位2ビットが判定です。0=one（X=1の値が2未満）、1=degree（次数から正の整数の間隔を得られない）、2=coeff（係数不一致）、3=yes（成立）。82組について目標と番号も収録しました。

## どこで何を検査するか

1. 前章の matches.csv と routes.csv は入力です。前章の150問、計2,189経路を mine.py が再生します。evidence.csv の source は S 番号、path は同じ問題内の経路番号、nodes は選択した操作の1始まりの番号です。三つの入力の指数の最大公約数で正規化します。candidates.csv の hits は出現延べ数、support は出典問題数、fast は最短経路に現れる出典問題数、proper はそのうち証明の真部分としても現れた問題数です。fast が2以上の71件を選びます。
2. bank.py が証明手順を再探索して Book.lean を作り、Lean通過後に library.csv と seal.json を出力します。seal は検査したデータの変更を検出するための照合用です。Reuse.lean が一括置換、手順の正しさ、展開手数と分割の計算を証明します。分割は補題の中を含めて全体で1回までです。基本規則の範囲は search.py の moves と Steps.lean、Plans.lean に記載しました。
3. evaluate.py が全5因数を分類して幅優先探索を実行します。compare.py が倍率と優先順位を比較します。bench.json はSとH、stress.json は同じHの指数を7倍したXです。policy.csv は全1,092実行の一覧です。depth は外からの呼び出し数、expanded は展開した操作数、states は目標の層より前に展開した状態の延べ数、legal は重複排除前の合法な遷移数です。careful は再探索時に両方を足します。計測時間とは異なります。careful はH021を見てから追加した比較です。
4. solve.py で Runs.lean を生成し、build.py が各実行を Lean カーネルで検査します。Audit.lean と audit.txt に依存公理を記録します。test.py では係数の絶対値上限3126より大きい整数3127を使う独立判定、残り分割数を含む再帰による最短性の照合、誤った証明の拒否を行います。Leanが保証するのは登録した等式と証明手順の結果です。列挙の完全性、採用基準、探索の最短性、統計はPython側の検査です。
