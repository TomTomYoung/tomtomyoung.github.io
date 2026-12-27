# 証明探索の再検証と改修
Lean 4.24.0、Python 3.11 以上、Linux、g++（C++17）、sha256sum。Leanは標準ライブラリだけを使用。絞り込みを含む列挙と探索の完全性をLeanで証明したものではない。

## 一つの式を試す
    lean -s131072 B002.lean
    python prove.py "M2_1 P2_1 P5_2" "M2_5 P2_5" --steps-only --trace > Proof.lean
    lean -s131072 Proof.lean

P(n,u) は G_n(X^u)、M(n,u) は G_n(−X^u)。G_n(Y) は定数項1から始まる n 項の等比和。CLIは片辺12因数、次数600まで。標準の infer は式だけを受けて経路を生成し、Leanが受理したときに限り標準出力へ証明を書く。--steps-only を外すと、未発見の式も全体の係数比較か反例を試す。証明の検証が時間切れの場合は出力せずに終了する。任意の式について制限時間内の成功は保証しない。--policy coeff は直接判定のみ。--policy index はDの記憶を先に照合。--limit 3000 --ms 500 が探索量とCPUの既定上限。

## 一括再現
新規に展開したディレクトリで python build.py を実行する。計測、問題一覧、証明、検証ログを上書きする。メモリを数GB消費し、複数分かかる。特に大きな等式の係数をカーネルで照合する処理は分割した。Direct.lean は中間結果であり単独での一括コンパイルには使わない。

- protocol.txt に主比較の条件、extension.txt にBを見た後の追加条件を収録。snapshot/engine.py が主比較時の探索器。frozen.sha256 の engine.py を snapshot/engine.py に読み替えた検査表が snapshot.sha256。現行 engine.py は索引参照の分岐を追加し、indexed.sha256 で照合。これらは版の識別であり、第三者による事前登録ではない。
- sets.py で D と A・B、indexed.py で C。H は旧五因数82問、O は旧六因数69問を含む194問。D の73問に由来する22件だけを記憶する。library.csv は旧71件。A・B・C の成立範囲は check.py と independent.cpp で別に突き合わせる。
- bench.py、runs.csv、summary.csv、timing.csv、cases.json は主比較。base は分割上限1回、rnd0〜4 は無作為48件、48・all は既存の代表48件・全71件、fresh は三つ組を即席で合成。open は分割制限なし、flex は保留から再開、infer はさらに部分積の等式を1回生成、transfer は記憶の全件照合を優先。index_results.csv は B と C の追加比較。所要時間は機器に依存する。
- cert.py で各経路を基本操作と個別の係数等式に変換。Search.lean と Extension.lean が経路、Negative.lean が誤例315問の否定、Direct*.lean が A・B・C の直接証明。Memory.lean は記憶の検査。key は証明本文の SHA-256 の先頭16桁で、同じ本文を複数の方式が共有する。Search と Extension にある p_ 以降がこの値。定理数は問題数や成功数と異なる。
- verify.py と Audit.lean が公理を照合し、propext、Classical.choice、Quot.sound 以外を拒否する。audit.txt は共通定理54、主比較の経路1,064、追加経路274、記憶22、直接証明751、否定315、計2,480宣言の検査。build-*.txt は実行時の分割ファイル別所要時間。checks.txt は独立列挙、証明の対応、改変に対する拒否試験。
- ブラウザの実装は browser/lab.js。公開画面で使用する全入力と共通の Lean 定義を含む版は https://tomtomyoung.github.io/proof/audit/audit.js 。入力欄での生成コードは各自の Lean でも検証できる。

公開解説 https://tomtomyoung.github.io/proof/audit/
