# アルちゃんの数学教室　Lv.281〜300　どの補題を残すか

教材と実験画面は https://tomtomyoung.github.io/proof/select/ で公開しています。

## 小さな例から試す

Select.zip の Select フォルダで Python 3.11 以上と Lean 4.24.0 を使います。Pythonの標準ライブラリのみで、mathlibは不要です。Linuxで検証しました。Pythonの -O は使わず、改行を維持してください。

    python solve.py T052 46 > First.lean
    python solve.py T052 47 > Second.lean
    python solve.py H029 48 > Third.lean
    python solve.py T052 L053 L111 > Other.lean
    lean -s65536 -DwarningAsError=true Second.lean

問題番号の後に 0、46、47、48、71 のいずれか、または使ってよい補題の番号を列挙します。46、47、48 は公開画面と同じ代表例です。選んだ集合でもう一度幅優先探索して費用を照合し、実際に必要な補題だけを含む単独検証用のファイルを出力します。H001〜H082 は五因数、T001〜T069 は六因数です。

## 全データを展開する

All.zip の All フォルダ、または Select フォルダで、Pythonのみで実行できます。

    python unpack.py six 548629 548630
    python unpack.py six 1 100000 > first.csv
    python unpack.py six > six-all.csv
    python unpack.py choices > choices.csv

six は 22,957,480 行（全展開は約1 GB）、choices は 1,031,347 行です。最初と最後の行番号は1始まりで両端を含みます。P3_2 は G₃(X²)、M3_2 は G₃(−X²)。項数 2〜5、指数 1〜6、符号 P,M の順で48種類から重複を許して6個を選び、非減少列を辞書順に並べます。verdicts.bin は1組2ビットでバイトの下位から4組ずつ記録。one は X=1 の値が2未満、degree は次数条件、coeff は係数不一致、yes は成立。成立時は six.csv に目標と番号もあります。

choices は空集合から補題番号を昇順に追加して4件までの全組を深さ優先で列挙します。fit.bin と six.bin は各集合による短縮数を2バイトの符号なし整数で下位バイトから保存しています。352 と355 からそれぞれ引いて呼び出し総数に戻します。

## 再現

    python build.py
    python test.py

前章の登録表 library.csv と五因数 heldout.csv を入力に使います。seal.json は前章で確認した入力ファイルとの照合用です。再生成の流れを以下に記します。

1. choose.py は H82問で順位を固定します。frequency は前章の倍率自由の幅優先探索が選ぶ各1経路での出現回数、loss は全71件から1件を取り除いたときの呼び出し増加数、add は追加効果を毎回再計算、prune は削除による損失を毎回再計算します。同点では登録に小さい番号、削除に大きい番号を優先します。順位と集合を ranking.csv、fixed.csv に記録し、frozen.json を作成します。
2. six.py が登録方針を固定した後で六因数を全列挙します。scores.csv の train は H82問、test は T69問の呼び出し総数です。exact は H で0〜4件の各最良集合です。six_best.csv は結果を見た後の参考値で、選択方針の評価に混ぜていません。
3. 各問題について使う補題集合と費用の組を求めます。小さい集合で同等以上の経路があれば省き、同じ組は代表1経路にします。費用は呼び出し数、同数なら展開操作数の順です。分割は補題内部を含め全体で1回まで。並べ替えは無料です。fit.json、test6.json と paths.csv に1,849本を記録しています。
4. retain.py と strict.py は測定後の分析です。fit はHのみ、joint はHとTの合計について、71件を許したときの問題別の最小呼び出し数を維持します。*_forced は必須補題と根拠になる問題、*_rest は残る選択条件で、同じ列内の空白は「かつ」、縦線は「または」です。*_covers の各行はこれ以上1件も削れない集合で、minimum=1 の行が登録数も最小です。both.csv は各問で呼び出し数を最小にし、同数の証明のうち展開操作も最小にする48件の全144組です。全データに合わせた圧縮結果で、別問題への保証はありません。
5. Selection.lean は補題の参照範囲を検査し、使える補題が増えても証明が成立することを示します。Proofs.lean は1,849本の代表経路、Bounds.lean は抽出済みの必要条件から導く登録数の下限を扱います。Audit.lean と audit.txt は依存公理の確認記録です。
6. test.py は独立した整数代入、要求集合も状態に含めた幅優先探索、包除原理、残った候補の全部分集合、誤った入力8種類の拒否を検査します。列挙・探索の完全性、必要条件の抽出、統計は Python 側の検算です。Lean が探索器の完全性まで証明したわけではありません。
