import CompactV2.WF.Node

/-! # 新しい Compact の基本列（項の構造から直接計算する形）

項のノルム `nm` と、`u` 未満の項を下から近似する関数 `ap k E u` を定める。`E` は崩壊の条件 `z ∈ C(g, d)` の列で、
`r = ap k E u` は、条件を満たす `u` 未満の標準形のうちノルムが `k` 以下のもので、次を満たす。

* `r` より大きく `u` 未満で条件を満たす `z` のノルムは `k` 以上

基本列 `a[n] = ap (nm a + 1 + n) [] a` の降下・単調性・共終性・バッハマン性は、これだけから出る（`Main.lean`）。
計算は `k` についての再帰で、`k` 以下の項を並べて探すことはしない。

`Ξ_n(a)` は、目標 `K_n`・添字 `a`・引数 `a` の `Ψ` とみなして同じに扱う（`WF/Node.lean`）。 -/

namespace CompactOCF.FS

open Tm W

/-! ### ノルム -/

/-- `Ω` の項でなければ `1` -/
def nOm : Tm → Nat
  | .Om _ => 0
  | _ => 1

/-- ノルム -/
def nm : Tm → Nat
  | .zero => 0
  | .one | .K _ => 1
  | .plus a b => max (nm a) (nm b + 1)
  | .Om c => nm c + 1
  | .Xi _ a => nm a + 1
  | .Psi ξ π a => max (max (nm ξ + 1) (nm a + 1)) (nm π + nOm π)

/-! ### 和 -/

/-- 先頭の加数 -/
def hd : Tm → Tm
  | .plus a _ => a
  | t => t

/-- `a + r`（`a` は和でなく、`r` の加数は `a` 以下） -/
def pl (a r : Tm) : Tm := if r = .zero then a else .plus a r

/-- `p` を `n + 1` 個並べた和 -/
def rep (p : Tm) : Nat → Tm
  | 0 => p
  | n + 1 => .plus p (rep p n)

/-- `r + w`（`w` は節点）。ただし、ノルムが `k` 以下に収まるところまでで `r` を切る -/
def ad (w : Tm) : Nat → Tm → Tm
  | _, .zero => w
  | k, .plus a b => if Lt a w ∨ k ≤ nm w then w else .plus a (ad w (k - 1) b)
  | k, r => if Lt r w ∨ k ≤ nm w then w else .plus r w

/-- `c + 1` の `c` -/
def predT : Tm → Tm
  | .plus a b => if b = .one then a else .plus a (predT b)
  | _ => .zero

/-- `Ω_c`（`Ω_0` は `1`、不動点ではそのまま） -/
def omOf (c : Tm) : Tm := if c = .zero then .one else if omegaFixed c then c else .Om c

/-- `Ω` を `n` 回かぶせる -/
def tow (s : Tm) : Nat → Tm
  | 0 => s
  | n + 1 => .Om (tow s n)

/-- `v` のすぐ上の `Ω` の塔。ノルムは `k` 以下 -/
def tower (k : Nat) (v : Tm) : Tm :=
  if v = .zero then tow .one (k - 1) else if k ≤ nm (succT v) then v else tow (succT v) (k - nm (succT v))

/-- `Ω_c` 未満の `Ω` の不動点は、すべてこれ以下 -/
def fixl : Tm → Tm
  | .plus a _ => fixl a
  | .Om c => fixl c
  | .Psi ξ (.Om c) a => if omegaFixed (.Psi ξ (.Om c) a) then .Psi ξ (.Om c) a else fixl c
  | t => if omegaFixed t then t else .zero

/-! ### 見える節点と目標の列 -/

/-- 最大のもの（なければ `0`） -/
def mx : List Tm → Tm
  | [] => .zero
  | a :: l => if Lt (mx l) a then a else mx l

/-- `z` の中に見える `z` 未満の節点のうち最大のもの -/
def par (z : Tm) : Tm := mx (fr z z)

/-- `t` の中に見える `x` 未満の節点に、`w` 以上のものがある -/
def sees (x w t : Tm) : Bool := !decide (Lt (mx (fr x t)) w)

/-- `b` の末尾から `w` 以下の加数を落とす。手前の加数に `w` が見えるなら落とさない -/
def cut (x w : Tm) : Tm → Tm
  | .zero => .zero
  | .plus a b => if sees x w a then .plus a b else
      if cut x w b = .zero then if Lt w a then a else .zero else .plus a (cut x w b)
  | b => if Lt w b then b else .zero

/-- `Ξ` か `Ψ` の項 -/
def isNd : Tm → Bool
  | .Xi _ _ | .Psi _ _ _ => true
  | _ => false

/-- 目標の列の終わり（`K_n` か `Ω_c`） -/
def rt : Tm → Tm
  | .Xi n _ => .K n
  | .Psi _ π _ => rt π
  | t => t

/-- 目標の列のうち `u` 未満の最後の節点 -/
def st (u : Tm) : Tm → Tm
  | .Psi ξ π a => if isNd π ∧ Lt π u then st u π else .Psi ξ π a
  | t => t

/-- 引数、添字の順の辞書式比較 -/
def pr (z V : Tm) : Prop := Lt (ar z) (ar V) ∨ ar z = ar V ∧ Lt (ix z) (ix V)

instance : Decidable (pr z V) := inferInstanceAs (Decidable (_ ∨ _))

/-- `z` の目標が `V` の目標の列のどれか `tg V'` で、引数と添字が `V'` より小さい -/
def Fam : Tm → Tm → Prop
  | .Xi n b, z => tg z = .K n ∧ pr z (.Xi n b)
  | .Psi ξ π b, z => (tg z = π ∧ pr z (.Psi ξ π b)) ∨ Fam π z
  | _, _ => False

instance decFam : ∀ V z, Decidable (Fam V z)
  | .Xi _ _, _ => inferInstanceAs (Decidable (_ ∧ _))
  | .Psi _ π _, z => have := decFam π z; inferInstanceAs (Decidable (_ ∨ _))
  | .zero, _ | .one, _ | .K _, _ | .plus _ _, _ | .Om _, _ => inferInstanceAs (Decidable False)

/-- `f`、`par f`、… のうち `V` の家族に入らない最初のもの -/
def obs (u V : Tm) : Nat → Tm → Tm
  | 0, _ => .zero
  | n + 1, f => if isNd f then if rt f = rt V ∧ ¬ Fam V (st u f) then f else obs u V n (par f) else .zero

/-! ### 近似 -/

/-- 目標 `x`・添字 `s`・引数 `y` の節点 -/
def fam : Tm → Tm → Tm → Tm
  | .K n, _, y => .Xi n y
  | x, s, y => .Psi s x y

/-- 目標 `x` の節点の引数の下限 -/
def lo : Tm → Tm
  | .Xi _ a | .Psi _ _ a => succT a
  | .K _ => .one
  | _ => .zero

/-- `u` より小さい `d` の条件だけを残す -/
def filt (u : Tm) : List (Tm × Tm) → List (Tm × Tm)
  | [] => []
  | e :: E => if Lt e.2 u then e :: E else filt u E

section
/- `A` はノルム `k - 1` の近似。`B` はノルム `k` の、小さい項の下の近似 -/
variable (A : List (Tm × Tm) → Tm → Tm) (B : Tm → Tm) (k : Nat) (E : List (Tm × Tm)) (u w : Tm)

/-- `w` が見えるように直す（`f` なら直さなくてよい） -/
def fixw (x : Tm) (f : Bool) (t : Tm) : Tm := if f || sees x w t then t else ad w (k - 1) t

/-- 目標 `x`・引数 `b`・添字 `ζ` 未満の節点で、`w` が見えるもの -/
def stepS (x b ζ : Tm) : Tm :=
  let f := sees x w x || sees x w b
  let c := if f then ζ else cut x w ζ
  if c = .zero ∨ k ≤ nm b then .zero else fam x (fixw k w x f (A ((c, x) :: (b, u) :: E) c)) b

/-- 目標 `x`・引数 `b` 未満の節点で、`w` が見えるもの -/
def stepA (x b : Tm) : Tm :=
  let c₀ := if sees x w x then ix x else cut x w (ix x)
  let f := sees x w x || c₀ != .zero
  let c := if f then b else cut x w b
  if ¬ Lt (lo x) c then .zero else
  let y := A ((c, u) :: E) c
  let y := fixw k w x f (if Lt y (lo x) then lo x else y)
  if Lt y (lo x) then .zero else
  let g := sees x w x || sees x w y
  let c := if g then ix x else c₀
  fam x (if c = .zero ∨ k - 1 ≤ nm y then if g then .zero else w else fixw k w x g (A ((c, x) :: (y, u) :: E) c)) y

/-- `V` の家族の節点で、`w` が見えるもの（なければ `0`） -/
def step : Tm → Tm
  | .Xi n b => if 2 ≤ k then stepA A k E u w (.K n) b else .zero
  | .Psi ζ x b =>
    let r := if nm x + nOm x ≤ k then
      let r := stepS A k E u w x b ζ
      if r = .zero then stepA A k E u w x b else r else .zero
    if r = .zero then step x else r
  | _ => .zero

/-- `Ω_c` の下の `Ω_ζ` の形の項 -/
def lim (c : Tm) : Tm :=
  let x := fixl c
  if x ≠ .zero ∧ k ≤ nm x + 1 then if nm x ≤ k then x else B x else omOf (A E c)

/-- 家族が尽きたとき -/
def last : Tm → Tm
  | .K j => tower k (if w = .zero ∧ 1 < j then .K (j - 1) else w)
  | .Om c => if w ≠ .zero then w else if nm c < k then omOf (predT c) else lim A B k E c
  | _ => .zero

/-- `V` の家族の、`w` が見える範囲の近似 -/
def bel : Nat → Tm → Tm → Tm
  | 0, _, w => w
  | n + 1, V, w =>
    if k ≤ nm w then w else
    let r := step A k E u w V
    if r = .zero then last A B k E w (rt V) else bel n r r

/-- `V` の家族の近似。`f` は家族に入らない項の上限 -/
def core (V f : Tm) : Tm :=
  let w := obs u V f.size f
  if k < nm w then B w else bel A B k E u k V w

end

/-- `K_n`・後続の `Ω_c`・節点の下の、和でない項の近似 -/
def reg (A : List (Tm × Tm) → Tm → Tm) (k : Nat) : Nat → List (Tm × Tm) → Tm → Tm
  | 0, _, _ => .zero
  | n + 1, E, u =>
    match filt u E with
    | [] => core A (reg A k n []) k [] u u (par u)
    | (g, d) :: E =>
      let V := if isRegTerm u ∨ u = rt u then fam u .zero g else u
      if isNd d ∧ rt d = rt V ∧ ¬ Lt (ar (st u d)) g then reg A k n E d
      else core A (reg A k n ((g, d) :: E)) k ((g, d) :: E) u V (if Lt (par u) (par d) then par d else par u)

/-- `reg` の再帰の深さの上限 -/
def mu : List (Tm × Tm) → Tm → Nat
  | [], u => u.size + 1
  | e :: E, u => e.2.size + mu E u

/-- 和でない `u` の下の近似 -/
def prn (A : List (Tm × Tm) → Tm → Tm) (k : Nat) (E : List (Tm × Tm)) (u : Tm) : Tm :=
  let p := match u with
    | .zero | .one => .zero
    | .Om c => if isSucc c then reg A k (mu E u) E u else lim A (fun x => reg A k (mu E x) E x) k E c
    | _ => reg A k (mu E u) E u
  if p = .zero then .zero else rep p (k - nm p)

/-- `u` 未満で条件 `E` を満たす項の近似 -/
def ap : Nat → List (Tm × Tm) → Tm → Tm
  | 0, _, _ => .zero
  | _ + 1, _, .zero => .zero
  | k + 1, E, .plus a b => if nm a ≤ k + 1 then pl a (ap k E b) else prn (ap k) (k + 1) E a
  | k + 1, E, u => prn (ap k) (k + 1) E u

/-- 基本列 `a[n]` -/
def fs (a : Tm) (n : Nat) : Tm := ap (nm a + 1 + n) [] a

end CompactOCF.FS
