import CompactV2.Mahlo.Mem
import CompactV2.Mahlo.Tau

/-! # 逆向きの写像 `rho`（`cut` 未満 → MahloV2）

`Ok` な項の節点を、添字で分けて写す。

* 添字 `2`（`j` 番目の Mahlo 基数 `can j`）は `M_j`、添字 `1` は `Ξ_j(F(a'))`（`j` は階、`a` は引数、`F(t) = Ω_{t+1}`）
* 添字 `0` は `Ψ_{(etg w)'}(bv w)`

こちらの `Ψ` は Rathjen 型、MahloV2 の `Ψ` は Buchholz 型なので、引数は `bv` で直す。`bv w` は、`w` の中に見える節点の列
`par w, par (par w), …` の中で、`w` をまたぐ（`v < w < etg v`）最初の `v` の `bv v` に、`F(a')` と `1` を順序数の和で足したもの。
`Ω_c` は `Ω_{-1+c}` に写す（MahloV2 では `Ω_0` が最初の非可算基数）。 -/

namespace CompactOCF.Bk

open Tm W

local notation "Mt" => MahloOCF.Tm
local notation "Mw" => MahloOCF.WNF
local notation a " <ₘ " b => MahloOCF.Lt a b
open MahloOCF.V (ba F tau)

variable {a b c d f g h l r t u v w x y z : Tm} {i j k n : Nat}

theorem up_size : ∀ {f}, (up z f).size ≤ f.size := by
  intro f
  induction f using size_induction with
  | h f ih =>
  rw [up]; split <;> rename_i h1
  · split
    · exact Nat.le_refl _
    · have := size_par (FS.isNd_iff.1 h1)
      have := ih _ this
      omega
  · exact f.size_pos

theorem size_uz (h : Node t) : (up t (FS.par t)).size < t.size :=
  Nat.lt_of_le_of_lt up_size (size_par h)

mutual

def rho (t : Tm) : Mt :=
  match t with
  | .zero | .K _ => .zero
  | .one => MahloOCF.one
  | .plus a b => .plus (rho a) (rho b)
  | .Om c => .Om (tau (rho c))
  | .Xi _ a => if a = .one then .Xi 1 (F (rho a)) else .M 1
  | .Psi ξ π a =>
    if ξ = .zero then .Psi (if isOm π = true ∨ ix π = .one then rho π else .Xi (lvl (.Psi ξ π a)) (F (rho a))) (bv (.Psi ξ π a))
    else if ξ = .one then .Xi (lvl (.Psi ξ π a)) (F (rho a)) else .M (lvl (.Psi ξ π a) - 1)
termination_by (t.size, 1)
decreasing_by
  all_goals simp only [Tm.size]
  all_goals first | exact Prod.Lex.left _ _ (by omega) | exact Prod.Lex.right _ (by omega)

/-- `Ψ` の引数の値 -/
def bv (t : Tm) : Mt :=
  match t with
  | .Psi ξ π a => MahloOCF.succT (ba (F (rho a)) (bv (up (.Psi ξ π a) (FS.par (.Psi ξ π a)))))
  | _ => .zero
termination_by (t.size, 0)
decreasing_by
  · exact Prod.Lex.left _ _ (by simp only [Tm.size]; omega)
  · exact Prod.Lex.left _ _ (size_uz (.psi _ _ _))

end

/-- `bv w` から最後の `1` を除いたもの -/
def cv (w : Tm) : Mt := ba (F (rho (ar w))) (bv (up w (FS.par w)))

theorem bv_eq (h : P w) : bv w = MahloOCF.succT (cv w) := by
  obtain ⟨π, a, rfl⟩ := h
  rw [bv]; rfl

theorem rho_R (h : D w) (hn : Node w) (h1 : ix w = .one) : rho w = .Xi (lvl w) (F (rho (ar w))) := by
  obtain ⟨n, a, rfl⟩ | ⟨ξ, π, a, rfl⟩ := hn
  · change a = .one at h1
    subst h1
    rw [rho, ite_eq_left rfl]; rfl
  · change ξ = .one at h1
    subst h1
    rw [rho, ite_eq_right (by intro e; cases e), ite_eq_left rfl]; rfl

theorem rho_A (h : D w) (hn : Node w) (h1 : ix w = two) : rho w = .M (lvl w - 1) := by
  obtain ⟨n, a, rfl⟩ | ⟨ξ, π, a, rfl⟩ := hn
  · change a = two at h1
    subst h1
    rw [rho, ite_eq_right (by intro e; cases e)]; simp [lvl, ones]
  · change ξ = two at h1
    subst h1
    rw [rho, ite_eq_right (by intro e; cases e), ite_eq_right (by intro e; cases e)]

theorem rho_P (h : D w) (hP : P w) : rho w = .Psi (rho (etg w)) (bv w) := by
  have e : rho (etg w) = if isOm (tg w) = true ∨ ix (tg w) = .one then rho (tg w) else .Xi (lvl w) (F (rho (ar w))) := by
    have h1 := lvl_etg h hP
    obtain ⟨π, a, rfl⟩ := hP
    by_cases k : isOm π = true ∨ ix π = .one
    · rw [etg, ite_eq_left k]; exact (ite_eq_left (c := isOm π = true ∨ ix π = .one) k).symm
    · rw [etg, ite_eq_right k] at h1 ⊢
      rw [rho, ite_eq_right (by intro e; cases e), ite_eq_left rfl, h1]
      exact (ite_eq_right (c := isOm π = true ∨ ix π = .one) k).symm
  rw [e]
  obtain ⟨π, a, rfl⟩ := hP
  rw [rho, ite_eq_left rfl]; rfl

/-! ### 重みと帰納法の仮定 -/

/-- 帰納法の重み。`etg w` は `w` と同じ大きさになりうるので、添字 `0` の節点に `1` を足す -/
def wt (t : Tm) : Nat := 2 * t.size + if isP t then 1 else 0

theorem wt_lt (h : a.size < b.size) : wt a < wt b := by simp only [wt]; split <;> split <;> omega
theorem wt_etg (h : D w) (hP : P w) : wt (etg w) < wt w := by
  have h1 := (et h hP).sz
  have h2 : isP (etg w) = false := by
    obtain ⟨c, e⟩ | ⟨h2, h3⟩ := (et h hP).reg
    · rw [e]; rfl
    · cases k : isP (etg w) with
      | false => rfl
      | true => rw [(isP_iff.1 k).ix] at h3; cases h3
  simp only [wt, h2, isP_iff.2 hP]; simp; omega

/-- 重み `k` 未満では、値は標準形で順序も保たれる -/
structure IH (k : Nat) : Prop where
  w : ∀ {t}, D t → wt t < k → Mw (rho t)
  o : ∀ {a b}, D a → D b → wt a < k → wt b < k → Lt a b → rho a <ₘ rho b

theorem rho_ne (ht : Ok t) (h : t ≠ .zero) : rho t ≠ .zero := by
  cases t with
  | zero => exact (h rfl).elim
  | K n => exact ht.elim
  | one => rw [rho]; intro e; cases e
  | plus a b => rw [rho]; intro e; cases e
  | Om c => rw [rho]; intro e; cases e
  | Xi n a => rw [rho]; split <;> intro e <;> cases e
  | Psi ξ π a => rw [rho]; (repeat' split) <;> intro e <;> cases e

theorem rho_prin (ht : Ok t) (h : isPrincipal t = true) : MahloOCF.isPrincipal (rho t) = true := by
  cases t with
  | zero => cases h
  | K n => exact ht.elim
  | one => rw [rho]; rfl
  | plus a b => cases h
  | Om c => rw [rho]; rfl
  | Xi n a => rw [rho]; split <;> rfl
  | Psi ξ π a => rw [rho]; (repeat' split) <;> rfl

variable (H : ∀ {t}, D t → wt t < k → Mw (rho t))

include H in
/-- 値の階 -/
theorem lev_rho : ∀ {t}, D t → wt t ≤ k → MahloOCF.lev (rho t) = lvl t := by
  intro t
  generalize hm : wt t = m
  induction m using Nat.strongRecOn generalizing t with
  | ind m ih =>
  subst hm
  intro ht hk
  have node (hn : Node t) : MahloOCF.lev (rho t) = lvl t := by
    by_cases hP : P t
    · rw [rho_P ht hP, ← lvl_etg ht hP]
      have h1 := wt_etg ht hP
      exact ih _ h1 rfl (et ht hP).d (by omega)
    · cases hk : ht.kd hn with
      | o c a => exact (hP ⟨_, _, rfl⟩).elim
      | c π a _ _ => exact (hP ⟨_, _, rfl⟩).elim
      | i ξ π a h0 h1 h2 =>
        obtain rfl | rfl := h0
        · exact (hP ⟨_, _, rfl⟩).elim
        · rw [rho_R ht hn rfl]; rfl
      | x ξ j h0 =>
        obtain rfl | rfl | rfl := h0
        · exact (hP ⟨_, _, rfl⟩).elim
        · rw [rho_R ht hn rfl]; rfl
        · rw [rho_A ht hn rfl]
          simp [MahloOCF.lev, lvl, summands_ones]
      | m1 => rw [rho_R ht hn rfl]; rfl
      | m2 => rw [rho_A ht hn rfl]; simp [MahloOCF.lev, lvl, ones]
  cases t with
  | zero => rw [rho]; rfl
  | one => rw [rho]; rfl
  | K n => exact ht.o.elim
  | plus a b =>
    rw [rho]
    have h1 : wt a < wt (.plus a b) := wt_lt (by simp only [Tm.size]; omega)
    exact ih _ h1 rfl ht.plus.1 (by omega)
  | Om c =>
    have h1 : wt c < wt (.Om c) := wt_lt (by simp only [Tm.size]; omega)
    have h2 := ih _ h1 rfl ht.om (by omega)
    have h3 := MahloOCF.V.lev_tau (H ht.om (by omega))
    rw [rho]
    show max 1 _ = max 1 _
    rw [h3, h2]
  | Xi n a => exact node (.inl ⟨_, _, rfl⟩)
  | Psi ξ π a => exact node (.psi _ _ _)

end CompactOCF.Bk
