import CompactV2.Mahlo.Node
import CompactV2.Strength.Defs
import CompactV2.WF.Node

/-! # MahloV2 全体を、この体系の `K_1` だけの範囲へ写す

`X = Ξ_1(3)`、`ω = Ψ^0_{Ω_1}(0)` とおく。

* `M_n ↦ Ψ^2_X(3 + n)`（`X` より小さい Mahlo 基数の増加列）
* `Ω_a ↦ Ω_{a' + 1}`、`Ξ_n(a) ↦ Ψ^1_{M_n'}(a' + ω)`、`Ψ_π(a) ↦ Ψ^0_{π'}(a' + ω)`（`'` は `phi`）

引数に `ω` を足すのは、`M_n` の像がいつも `C` に入るようにするため。`1 = Ψ_{Ω_0}(0)` の像は `Ψ^0_{Ω_1}(ω)` で、
`1` ではない（像の主要項はどれも `ω` より大きい）。
`phi` は標準形を標準形に写し（`wnf_phi`）、順序を保つ（`phi_lt`）。 -/

namespace CompactOCF

open Tm W

local notation a " <ₘ " b => MahloOCF.Lt a b

/-- `ω = Ψ^0_{Ω_1}(0)` -/
def w0 : Tm := .Psi .zero (.Om .one) .zero

/-- `X = Ξ_1(3)` -/
def X3 : Tm := .Xi 1 (ones 2)

/-- `t` の末尾に主要項 `w` を足す -/
def snoc (w : Tm) : Tm → Tm
  | .zero => w
  | .plus a b => .plus a (snoc w b)
  | t => .plus t w

/-- `M_n` の像 -/
def mu (n : Nat) : Tm := .Psi (ones 1) X3 (ones (n + 2))

/-- MahloV2 の項の像 -/
def phi : MahloOCF.Tm → Tm
  | .zero => .zero
  | .M n => mu n
  | .plus a b => .plus (phi a) (phi b)
  | .Om a => .Om (snoc .one (phi a))
  | .Xi n a => .Psi .one (mu n) (snoc w0 (phi a))
  | .Psi p a => .Psi .zero (phi p) (snoc w0 (phi a))

namespace W

/-! ### `snoc` -/

theorem summands_snoc {w : Tm} (hw : isPrincipal w = true) : ∀ t, summands (snoc w t) = summands t ++ [w]
  | .zero => summands_principal hw
  | .plus a b => by rw [snoc, summands_plus, summands_plus, summands_snoc hw b]; rfl
  | .one | .K _ | .Om _ | .Xi _ _ | .Psi _ _ _ => congrArg _ (summands_principal hw)

theorem snoc_one : ∀ t, snoc .one t = succT t
  | .plus a b => by rw [snoc, succT, snoc_one b]
  | .zero | .one | .K _ | .Om _ | .Xi _ _ | .Psi _ _ _ => rfl

theorem inC_snoc {w g d : Tm} (hw : inC w g d = true) : ∀ t, inC (snoc w t) g d = inC t g d
  | .zero => by rw [snoc, hw, inC_zero]
  | .plus a b => by rw [snoc, inC_plus, inC_plus, inC_snoc hw b]
  | .one | .K _ | .Om _ | .Xi _ _ | .Psi _ _ _ => by simp only [snoc, inC_plus, hw, Bool.and_true]

theorem snoc_ne_zero {w : Tm} (hw : isPrincipal w = true) : ∀ t, snoc w t ≠ .zero
  | .zero => by rintro e; rw [snoc] at e; rw [e] at hw; cases hw
  | .plus _ _ | .one | .K _ | .Om _ | .Xi _ _ | .Psi _ _ _ => fun e => by cases e

/-- 主要項がどれも `w` より大きい標準形 -/
def Big (w t : Tm) : Prop := WNF t ∧ ∀ y, y ∈ summands t → cmpP w y = .lt

theorem Big.plus {w a b : Tm} (h : Big w (.plus a b)) : Big w b :=
  ⟨h.1.plus.2.1, fun y hy => h.2 y (by rw [summands_plus]; exact List.mem_cons_of_mem _ hy)⟩

theorem wnf_snoc {w : Tm} (ww : WNF w) (hw : isPrincipal w = true) : ∀ {t}, Big w t → WNF (snoc w t)
  | .zero, _ => ww
  | .plus a b, h => by
    obtain ⟨h1, h2, h3, h4⟩ := h.1.plus
    refine WNF.mk_plus h1 (wnf_snoc ww hw h.plus) h3 (snoc_ne_zero hw b) fun k rest hk => ?_
    rw [summands_snoc hw] at hk
    cases hb : summands b with
    | nil => exact absurd hb (summands_ne_nil h4)
    | cons x xs =>
      rw [hb, List.cons_append, List.cons.injEq] at hk
      rw [← hk.1]
      exact h.1.plus_head hb
  | .one, h | .K _, h | .Om _, h | .Xi _ _, h | .Psi _ _ _, h => by
    refine WNF.mk_plus h.1 ww rfl (by rintro rfl; cases hw) fun k rest hk => ?_
    rw [summands_principal hw, List.cons.injEq] at hk
    rw [← hk.1, cmp_principal hw rfl, h.2 _ (by rw [summands_principal rfl]; exact List.mem_singleton_self _)]
    decide

theorem cmpList_snoc {w : Tm} : ∀ {l1 l2 : List Tm}, (∀ y, y ∈ l2 → cmpP w y = .lt) →
    cmpList l1 l2 = .lt → cmpList (l1 ++ [w]) (l2 ++ [w]) = .lt
  | [], [], _, h => by rw [cmpList_nil_nil] at h; cases h
  | [], y :: ys, hy, _ => by
    have := hy y List.mem_cons_self
    rw [List.nil_append, List.cons_append, cmpList_cons_cons_ne _ _ (by rw [this]; decide), this]
  | _ :: _, [], _, h => by rw [cmpList_cons_nil] at h; cases h
  | x :: xs, y :: ys, hy, h => by
    rw [List.cons_append, List.cons_append]
    rcases cmpList_lt_cases h with e | ⟨e, h⟩
    · rw [cmpList_cons_cons_ne _ _ (by rw [e]; decide), e]
    · rw [cmpList_cons_cons_eq _ _ e]
      exact cmpList_snoc (fun y hy' => hy y (List.mem_cons_of_mem _ hy')) h

theorem snoc_lt {w a b : Tm} (hw : isPrincipal w = true) (hb : Big w b) (h : Lt a b) : Lt (snoc w a) (snoc w b) := by
  unfold Lt at *
  rw [cmp_eq] at *
  rw [summands_snoc hw, summands_snoc hw]
  exact cmpList_snoc hb.2 h

/-! ### 定数 -/

theorem WNF.ones : ∀ n, WNF (ones n)
  | 0 => .one
  | n + 1 => WNF.mk_plus .one (WNF.ones n) rfl (by cases n <;> (intro e; cases e)) (by
      intro h rest hs
      rw [summands_ones, List.replicate_succ, List.cons.injEq] at hs
      rw [← hs.1, cmp_self]; decide)

theorem lt_ones {m n : Nat} (h : m < n) : Lt (ones m) (ones n) := by
  unfold Lt
  rw [cmp_eq, summands_ones, summands_ones, cmpList_replicate_one, Nat.compare_eq_lt]
  omega

theorem WNF.X3 : WNF X3 := by
  show isNF CompactOCF.X3 = true
  rw [CompactOCF.X3, isNF, show isNF (CompactOCF.ones 2) = true from WNF.ones 2, inC_ones]; rfl

theorem inC_X3 {g d : Tm} (h : Lt (ones 2) g) : inC X3 g d = true := inC_xi_iff.2 (.inr ⟨inC_ones _ _ _, h⟩)

theorem WNF.mu {n : Nat} (hn : 1 ≤ n) : WNF (mu n) :=
  WNF.mk_psi (.ones _) .X3 (.ones _) rfl (inC_ones _ _ _) (inC_X3 (lt_ones (by omega))) (inC_ones _ _ _) rfl (lt_ones (by omega))

theorem WNF.w0 : WNF w0 :=
  WNF.mk_psi .zero .om_one .zero rfl (inC_zero _ _) (by rw [inC_om, inC_one]) (inC_zero _ _) rfl (zero_lt (by intro e; cases e))

theorem inC_mu (n : Nat) {g d : Tm} (h : Lt (ones (n + 2)) g) (h' : Lt (ones 2) g) : inC (CompactOCF.mu n) g d = true :=
  inC_psi_iff.2 (.inr ⟨inC_X3 h', inC_ones _ _ _, inC_ones _ _ _, h⟩)

theorem inC_w0 {g d : Tm} (h : g ≠ .zero) : inC CompactOCF.w0 g d = true :=
  inC_psi_iff.2 (.inr ⟨by rw [inC_om, inC_one], inC_zero _ _, inC_zero _ _, zero_lt h⟩)

theorem Node.psi (x p a : Tm) : Node (.Psi x p a) := .inr ⟨_, _, _, rfl⟩

/-- `Ω_1` 以上の目標と `0` でない引数を持つ `Ψ` は `ω` より大きい -/
theorem w0_lt {x p a : Tm} (h : WNF (.Psi x p a)) (ha : a ≠ .zero) : Lt w0 (.Psi x p a) := by
  have Y := nd (.psi x p a) h
  have W := nd (.psi _ _ _) WNF.w0
  refine (lt_iff_E (.psi _ _ _) (.psi _ _ _) W Y (fun e => ha (by injection e with _ _ e; exact e.symm))).2 ?_
  by_cases h1 : Lt (.Psi x p a) (.Om .one)
  · refine .inr ⟨h1, ?_, .inl ⟨zero_lt ha, inC_zero _ _, inC_zero _ _, by rw [tg, inC_om, inC_one]⟩⟩
    have hp : ¬ Lt p (.Om .one) := by
      intro k
      rcases h.psi.tgt with ⟨c, rfl, hc⟩ | ⟨m, q, rfl⟩ | ⟨ζ, κ, b, rfl, hb⟩
      · have := (lt_om_iffY h.psi.piF.om.1 .one).1 k
        exact not_lt_of_leY .one h.psi.piF.om.1 (one_leY h.psi.piF.om.1 h.psi.piF.om.2.1) this
      · have := (lt_OF_omG (Or.inl ⟨_, _, rfl⟩) h.psi.piF .one).1 k
        exact not_lt_of_leY .one h.psi.piF (one_leY h.psi.piF (by intro e; cases e)) this
      · have := (lt_OF_omG (Or.inr ⟨_, _, _, rfl, h.psi.piF, fun c e => by
          subst e; exact hb h.psi.piF.psiOm.2.2.2.2.2⟩) h.psi.piF .one).1 k
        exact not_lt_of_leY .one h.psi.piF (one_leY h.psi.piF (by intro e; cases e)) this
    exact lt_of_lt_of_leY WNF.w0 .om_one h.psi.piF (lt_psi_om_self _ _) (le_of_not_ltY h.psi.piF .om_one hp)
  · exact .inl h1

theorem one_lt_w0 : Lt .one w0 := by
  rcases one_leY WNF.w0 (by intro e; cases e) with e | e
  · cases e
  · exact e

end W
end CompactOCF
