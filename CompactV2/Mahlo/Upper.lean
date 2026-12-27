import CompactV2.Mahlo.Step
import CompactV2.WF.Main

/-! # MahloV2 の可算な標準形全体は `cut` 未満に入る

`cut = Ψ^0_{Ω_1}(Ψ^0_X(ω))`（`X = Ξ_1(3)`、`ω = Ψ^0_{Ω_1}(0)`）とおく。`K_1` しか使わない可算な標準形で、
`Ψ^0_X(ω)` は `M_1, M_2, …` の像の列の上限に当たる。`toCut` が写像で、整礎性から「逆は無い」ことが二つの形で出る
（`no_embedding_into_mahlo`、`no_embedding_into_finite`）。 -/

namespace CompactOCF

open Tm W

/-- MahloV2 の可算な標準形 -/
abbrev MahloNF := {x : MahloOCF.Tm // MahloOCF.isNF x = true ∧ MahloOCF.lt x (.Om .zero) = true}

/-- `M_1, M_2, …` の像の上限 `Ψ^0_X(ω)` -/
def lam : Tm := .Psi .zero X3 w0

def cut : Tm := .Psi .zero (.Om .one) lam

namespace W

theorem ones_lt_w0 (n : Nat) : Lt (ones n) w0 := by
  have h : cmpP .one w0 = .lt := (lt_principal_iff rfl rfl).1 one_lt_w0
  unfold Lt
  rw [cmp_eq, summands_ones, summands_principal rfl, List.replicate_succ, cmpList_cons_cons_ne _ _ (by rw [h]; decide), h]

theorem WNF.lam : WNF lam :=
  WNF.mk_psi .zero .X3 .w0 rfl (inC_w0 (by intro e; cases e)) (inC_X3 (ones_lt_w0 2)) (inC_zero _ _) rfl (zero_lt (by intro e; cases e))

theorem w0_lt_lam : Lt w0 lam := w0_lt WNF.lam (by intro e; cases e)

theorem ones_lt_lam (n : Nat) : Lt (ones n) lam := lt_transY (.ones n) .w0 .lam (ones_lt_w0 n) w0_lt_lam

theorem WNF.cut : WNF cut :=
  WNF.mk_psi .zero .om_one .lam rfl (inC_psi_iff.2 (.inr ⟨inC_X3 (ones_lt_lam 2), inC_zero _ _, inC_w0 (by intro e; cases e), w0_lt_lam⟩))
    (by rw [inC_om, inC_one]) (inC_zero _ _) rfl (zero_lt (by intro e; cases e))

theorem cut_countable : Lt cut (.Om .one) := lt_psi_om_self _ _

theorem ofLam : IsOF lam := .inr ⟨_, _, _, rfl, .lam, fun c e => by cases e⟩

theorem snoc_lt_lam {t : Tm} (wt : WNF t) (h : WNF (snoc w0 t)) (ht : Lt t lam) : Lt (snoc w0 t) lam := by
  cases t with
  | zero => exact w0_lt_lam
  | plus a b => exact (lt_plus_prin_iffY h rfl).2 ((lt_plus_prin_iffY wt rfl).1 ht)
  | _ => exact (lt_plus_prin_iffY h rfl).2 ht

theorem mu_lam (d : Tm) {n : Nat} (hn : 1 ≤ n) : Lt (mu n) lam ∧ inC (mu n) lam d = true :=
  have w := WNF.mu hn
  ⟨(lt_iff_E (.psi _ _ _) (.psi _ _ _) (nd (.psi _ _ _) w) (nd (.psi _ _ _) .lam) fun e => by cases e).2
    (.inr ⟨(nd (.psi _ _ _) WNF.lam).lt_tg, (nd (.psi _ _ _) w).lt_tg, .inl ⟨ones_lt_w0 _, inC_ones _ _ _, inC_ones _ _ _, inC_X3 (ones_lt_w0 2)⟩⟩),
    inC_mu n (ones_lt_lam _) (ones_lt_lam _)⟩

/-- 像はどれも `lam` より小さく、`C(lam, d)` に入る -/
theorem phi_lam (d : Tm) : ∀ {t}, MahloOCF.WNF t → Lt (phi t) lam ∧ inC (phi t) lam d = true
  | .zero, _ => ⟨zero_lt (by intro e; cases e), inC_zero _ _⟩
  | .M n, h => mu_lam d h.M
  | .plus a b, h => by
    have ⟨a1, a2⟩ := phi_lam d h.plus.1
    have ⟨b1, b2⟩ := phi_lam d h.plus.2.1
    exact ⟨(lt_plus_prin_iffY (wnf_phi h) rfl).2 a1, by rw [phi, inC_plus, a2, b2]; rfl⟩
  | .Om a, h => by
    have ⟨a1, a2⟩ := phi_lam d h.om.1
    refine ⟨?_, by rw [phi, inC_om, inC_snoc (inC_one _ _)]; exact a2⟩
    rw [phi, snoc_one]
    exact (lt_om_OFG ofLam).2 (succT_lt_OF ofLam (wnf_phi h.om.1) .lam a1)
  | .Xi n a, h => by
    have ⟨a1, a2⟩ := phi_lam d h.xi.2.1
    have ⟨m1, m2⟩ := mu_lam d h.xi.1
    have w := wnf_phi h
    exact ⟨lt_transY w (.mu h.xi.1) .lam (nd (.psi _ _ _) w).lt_tg m1, inC_psi_iff.2 (.inr ⟨m2, inC_one _ _,
      by rw [inC_snoc (inC_w0 (by intro e; cases e))]; exact a2, snoc_lt_lam (wnf_phi h.xi.2.1) w.psi.aF a1⟩)⟩
  | .Psi p a, h => by
    have ⟨a1, a2⟩ := phi_lam d h.psi.aF
    have ⟨m1, m2⟩ := phi_lam d h.psi.piF
    have w := wnf_phi h
    exact ⟨lt_transY w (wnf_phi h.psi.piF) .lam (nd (.psi _ _ _) w).lt_tg m1, inC_psi_iff.2 (.inr ⟨m2, inC_zero _ _,
      by rw [inC_snoc (inC_w0 (by intro e; cases e))]; exact a2, snoc_lt_lam (wnf_phi h.psi.aF) w.psi.aF a1⟩)⟩

/-- 可算な標準形の像は `cut` 未満 -/
theorem phi_lt_cut (x : MahloNF) : Lt (phi x.1) cut := by
  have w := wnf_phi x.2.1
  refine (nd (.psi _ _ _) WNF.cut).coll _ w (phi_lam _ x.2.1).2 ?_
  exact phi_lt x.2.1 MahloOCF.WNF.om_zero (by have := x.2.2; unfold MahloOCF.lt at this; exact beq_iff_eq.1 this)

end W

/-- この体系の可算な標準形のうち `cut` 未満のもの -/
abbrev Cut := {t : Tm // isNF t = true ∧ lt t cut = true}

/-- MahloV2 の可算な標準形全体から `cut` 未満への写像 -/
def toCut (x : MahloNF) : Cut := ⟨phi x.1, wnf_phi x.2.1, lt_iff_Lt.2 (phi_lt_cut x)⟩

theorem mlt_iff {a b : MahloOCF.Tm} : MahloOCF.lt a b = true ↔ MahloOCF.Lt a b := by
  unfold MahloOCF.lt MahloOCF.Lt; rw [beq_iff_eq]

theorem toCut_lt {x y : MahloNF} (h : MahloOCF.lt x.1 y.1 = true) : lt (toCut x).1 (toCut y).1 = true :=
  lt_iff_Lt.2 (phi_lt x.2.1 y.2.1 (mlt_iff.1 h))

/-! ### 逆向きの写像が無いこと -/

/-- 標準形の集まりから自分自身への狭義単調な写像は、どの項も小さくしない -/
theorem no_lower {P : Tm → Prop} (hP : ∀ t, P t → isNF t = true) (f : {t // P t} → {t // P t})
    (hf : ∀ {a b}, lt a.1 b.1 = true → lt (f a).1 (f b).1 = true) (a : {t // P t}) : ¬ lt (f a).1 a.1 = true := by
  have wf : WellFounded fun a b : {t // P t} => lt a.1 b.1 = true :=
    InvImage.wf (fun a : {t // P t} => (⟨a.1, hP _ a.2⟩ : NF)) wellFounded_NFLt
  induction a using wf.induction with
  | h a ih => exact fun h => ih _ h (hf h)

/-- `cut` 以下の可算な標準形から MahloV2 の可算な標準形への狭義単調な写像は無い -/
theorem no_embedding_into_mahlo (g : {t : Tm // isNF t = true ∧ (lt t cut = true ∨ t = cut)} → MahloNF)
    (hg : ∀ {a b}, lt a.1 b.1 = true → MahloOCF.lt (g a).1 (g b).1 = true) : False :=
  no_lower (fun _ h => h.1) (fun a => ⟨(toCut (g a)).1, (toCut (g a)).2.1, .inl (toCut (g a)).2.2⟩)
    (fun h => toCut_lt (hg h)) ⟨cut, WNF.cut, .inr rfl⟩ (toCut _).2.2

/-- 項に現れる Mahlo 基数の番号がどれも `N` 以下であること（`M_n` と、`M_n` への崩壊 `Ξ_n`） -/
def Upto (N : Nat) : MahloOCF.Tm → Prop
  | .zero => True
  | .M n => n ≤ N
  | .plus a b => Upto N a ∧ Upto N b
  | .Om a => Upto N a
  | .Xi n a => n ≤ N ∧ Upto N a
  | .Psi p a => Upto N p ∧ Upto N a

theorem Upto.spec {N : Nat} (d : MahloOCF.Tm) : ∀ {t}, MahloOCF.WNF t → Upto N t →
    MahloOCF.Lt t (.M (N + 1)) ∧ MahloOCF.inC t (.M (N + 1)) d = true := by
  have key : ∀ {t}, MahloOCF.WNF t → MahloOCF.lev t ≤ N + 1 → MahloOCF.Lt t (.M (N + 1)) := fun h k =>
    (MahloOCF.lt_M_iffY h (Nat.succ_le_succ (Nat.zero_le _))).2 k
  have lv : ∀ {t}, MahloOCF.WNF t → MahloOCF.Lt t (.M (N + 1)) → MahloOCF.lev t ≤ N + 1 := fun h k =>
    (MahloOCF.lt_M_iffY h (Nat.succ_le_succ (Nat.zero_le _))).1 k
  intro t
  induction t with
  | zero => exact fun h _ => ⟨key h (Nat.zero_le _), MahloOCF.inC_zero _ _⟩
  | M n => exact fun h k => ⟨key h (Nat.succ_le_succ k), MahloOCF.inC_M _ _ _⟩
  | plus a b iha ihb =>
    intro h k
    have ⟨a1, a2⟩ := iha h.plus.1 k.1
    have ⟨_, b2⟩ := ihb h.plus.2.1 k.2
    exact ⟨key h (show MahloOCF.lev a ≤ N + 1 from lv h.plus.1 a1), by rw [MahloOCF.inC_plus, a2, b2]; rfl⟩
  | Om a ih =>
    intro h k
    have ⟨a1, a2⟩ := ih h.om.1 k
    exact ⟨key h (Nat.max_le.2 ⟨by omega, lv h.om.1 a1⟩), by rw [MahloOCF.inC_om]; exact a2⟩
  | Xi n a ih =>
    intro h k
    have ⟨a1, a2⟩ := ih h.xi.2.1 k.2
    exact ⟨key h (Nat.le_succ_of_le k.1), MahloOCF.inC_xi_iff.2 (.inr ⟨a2, a1⟩)⟩
  | Psi p a ihp iha =>
    intro h k
    have ⟨a1, a2⟩ := iha h.psi.aF k.2
    have ⟨p1, p2⟩ := ihp h.psi.piF k.1
    exact ⟨key h (show MahloOCF.lev p ≤ N + 1 from lv h.psi.piF p1), MahloOCF.inC_psi_iff.2 (.inr ⟨p2, a2, a1⟩)⟩

/-- `Ψ_{Ω_0}(M_{N+1})`。`M_1, …, M_N` だけを使う可算な標準形はどれもこれより小さい -/
def capN (N : Nat) : MahloNF :=
  ⟨.Psi (.Om .zero) (.M (N + 1)), MahloOCF.WNF.mk_psi ⟨.inl rfl, MahloOCF.WNF.om_zero, MahloOCF.WNF.M' (Nat.succ_le_succ (Nat.zero_le _)),
    (fun _ _ e => by cases e), MahloOCF.inC_M _ _ _⟩, mlt_iff.2 (MahloOCF.lt_psiOm_om_self _ _)⟩

theorem lt_capN {N : Nat} {x : MahloNF} (h : Upto N x.1) : MahloOCF.lt x.1 (capN N).1 = true :=
  mlt_iff.2 ((MahloOCF.V.nd (.inr ⟨_, _, rfl⟩) (capN N).2.1).coll _ x.2.1 (h.spec _ x.2.1).2 (mlt_iff.1 x.2.2))

/-- `cut` 未満の部分から、MahloV2 の `M_1, …, M_N` だけを使う部分への狭義単調な写像は、どの `N` についても無い -/
theorem no_embedding_into_finite (N : Nat) (g : Cut → {x : MahloNF // Upto N x.1})
    (hg : ∀ {a b : Cut}, lt a.1 b.1 = true → MahloOCF.lt (g a).1.1 (g b).1.1 = true) : False :=
  no_lower (P := fun t => isNF t = true ∧ lt t cut = true) (fun _ h => h.1) (fun a => toCut (g a).1) (fun h => toCut_lt (hg h))
    (toCut (capN N)) (toCut_lt (lt_capN (g _).2))

end CompactOCF
