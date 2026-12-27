import CompactV2.Strength.Defs
import CompactV2.WF.Node

/-! 埋め込み `emb` の証明に使う、元の標準形の性質。

`Ξ_n(a)` を添字 `a`・目標 `K_n`・引数 `a` の `Ψ` とみなす（`ix`・`tg`・`ar`）。すると `Ξ` と `Ψ` の四通りの比較は、
すべて同じ条件 `E` で書ける（`lt_iff_E`）。像の側の `Ψ` どうしの比較も同じ形なので、比較は一度に扱える。 -/

namespace CompactOCF.W

open Tm

/-! ### 階の低い項の像 -/

theorem not_wnf_K0 : ¬ WNF (.K 0) := by intro h; exact absurd h.k (by decide)

theorem ne_K0_one {c : Tm} (h : WNF c) : c ≠ .plus (.K 0) .one := by
  intro e; subst e; exact not_wnf_K0 h.plus.1

theorem ne_succK0 {p : Tm} (h : WNF p) : p ≠ succK 0 := by
  intro e; subst e; exact ne_K0_one h.om.1 rfl

/-- 階 `n` 以下の項では、添字としての像と値としての像は同じ -/
theorem emb_low : ∀ {x : Tm} {n : Nat}, WNF x → lev x ≤ n → emb x n = emb x 0
  | .zero, _, _, _ | .one, _, _, _ | .Xi _ _, _, _, _ => rfl
  | .K m, n, h, hl => by
    have := h.k
    simp only [lev] at hl
    simp only [emb]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  | .plus a b, n, h, hl => by
    simp only [emb]
    rw [emb_low h.plus.1 hl, emb_low h.plus.2.1 (Nat.le_trans (lev_plus_le h) hl)]
  | .Om c, n, h, hl => by
    simp only [lev] at hl
    simp only [emb]
    rw [ite_eq_right (ne_K0_one h.om.1), ite_eq_right (by intro e; subst e; simp only [lev] at hl; omega),
      emb_low h.om.1 hl]
  | .Psi x p a, n, h, hl => by
    simp only [lev] at hl
    simp only [emb]
    rw [ite_eq_right (ne_succK0 h.psi.piF), ite_eq_right (by intro e; subst e; rw [lev_succK] at hl; omega)]

/-- `0` でない標準形の値としての像の階は `1`（像は `K_1` 未満） -/
theorem lev_emb0 : ∀ {x : Tm}, WNF x → x ≠ .zero → lev (emb x 0) = 1
  | .zero, _, h => absurd rfl h
  | .one, _, _ | .Xi _ _, _, _ => rfl
  | .K m, h, _ => by
    have := h.k
    simp only [emb]
    rw [ite_eq_right (by omega)]
    rfl
  | .plus a b, h, _ => by
    simp only [emb, lev]
    exact lev_emb0 h.plus.1 (by intro e; have := h.plus.2.2.1; rw [e] at this; cases this)
  | .Om c, h, _ => by
    simp only [emb]
    rw [ite_eq_right (ne_K0_one h.om.1)]
    exact lev_emb0 h.om.1 h.om.2.1
  | .Psi x p a, h, _ => by
    simp only [emb]
    rw [ite_eq_right (ne_succK0 h.psi.piF)]
    exact lev_emb0 h.psi.piF h.psi.tgt.ne_zero

theorem lev_emb0_le {x : Tm} (h : WNF x) : lev (emb x 0) ≤ 1 := by
  by_cases h0 : x = .zero
  · subst h0; exact Nat.zero_le _
  · exact Nat.le_of_eq (lev_emb0 h h0)

/-! ### Mahlo 添字の形 -/

theorem idx_low : ∀ {x : Tm} {n : Nat}, WNF x → lev x ≤ n → Idx n x
  | .zero, _, _, _ | .one, _, _, _ => trivial
  | .Xi _ _, _, _, hl => hl
  | .K _, _, _, hl => Nat.le_of_succ_le hl
  | .plus _ _, _, h, hl =>
    ⟨idx_low h.plus.1 hl, idx_low h.plus.2.1 (Nat.le_trans (lev_plus_le h) hl)⟩
  | .Om _, _, _, hl => Or.inr hl
  | .Psi _ _ _, _, _, hl => Or.inl hl

/-- 階 `n + 1` で `K_n^+` 未満の `Ψ` は `Ψ^0_{K_n^+}(β)` -/
theorem psi_succK {n : Nat} (hn : 1 ≤ n) {τ κ β : Tm} (h : WNF (.Psi τ κ β)) (hl : lev κ = n + 1)
    (hlt : Lt (.Psi τ κ β) (succK n)) : τ = .zero ∧ κ = succK n := by
  have wK := WNF.K' hn
  have wS := wnf_succK hn
  rcases h.shape with ⟨c, rfl, rfl⟩ | hsh
  · have hcF := h.psiOm.1
    have hKc : Lt (.K n) c := by
      rcases triY wK hcF with e | e | e
      · exact e
      · exact absurd e.symm h.psi.piF.om_ne_k
      · have := (lt_K_iffY hcF hn).mp e
        simp only [lev] at hl
        omega
    rcases (lt_psi_omY h wS.om.1).mp hlt with e | e
    · exact ⟨rfl, by rw [e]; rfl⟩
    · exact absurd e (not_lt_of_leY wS.om.1 hcF (succT_leY wK hcF hKc))
  · exact absurd hlt (Lt.asymmY wS h (succK_lt_OF hn (IsOF.psi h (notOm_of_shape hsh)) h hl))

/-- `K_n^+` 以下で、`C(g, R)`（`g ≤ K_n^+`、`R ≤ K_n`）に入る元の標準形は、階 `n` の Mahlo 添字の形 -/
theorem idx_of_inC {n : Nat} (hn : 1 ≤ n) {g R : Tm} (wg : WNF g) (wR : WNF R)
    (hg : Le g (succK n)) (hR : Le R (.K n)) :
    ∀ v, WNF v → Le v (succK n) → inC v g R = true → Idx n v := by
  have wK := WNF.K' hn
  have wS := wnf_succK hn
  intro v
  induction v using size_induction with
  | h v ih =>
  intro wv hv hC
  have hlv : lev v ≤ n + 1 := by
    rcases hv with e | e
    · rw [e]; exact Nat.le_refl _
    · exact lev_le_of_lt_gen e
  rcases Nat.lt_or_ge n (lev v) with hl | hl
  · have hl' : lev v = n + 1 := by omega
    cases v with
    | zero => simp [lev] at hl
    | one => trivial
    | K m => simp only [lev] at hl'; show m ≤ n; omega
    | plus a b =>
      rw [inC_plus, Bool.and_eq_true] at hC
      exact ⟨ih a (by size_omega) wv.plus.1
          (le_transY wv.plus.1 wv wS (Or.inr (lt_plus_leftY wv)) hv) hC.1,
        ih b (by size_omega) wv.plus.2.1
          (le_transY wv.plus.2.1 wv wS (Or.inr (lt_plus_rightY wv)) hv) hC.2⟩
    | Om c =>
      refine Or.inl ?_
      have hcF := wv.om.1
      have hKc : Lt (.K n) c := by
        rcases triY wK hcF with e | e | e
        · exact e
        · exact absurd e.symm wv.om_ne_k
        · have := (lt_K_iffY hcF hn).mp e
          simp only [lev] at hl
          omega
      have h1 := succT_leY wK hcF hKc
      rcases hv with e | e
      · injection e
      · exact absurd ((lt_om_iffY hcF wS.om.1).mp e) (not_lt_of_leY wS.om.1 hcF h1)
    | Xi m a =>
      exfalso
      rcases hv with e | e
      · cases e
      · exact Lt.asymmY wS wv (succK_lt_OF hn (xiOF _ _) wv hl') e
    | Psi τ κ β =>
      have hlt : Lt (.Psi τ κ β) (succK n) := by
        rcases hv with e | e
        · cases e
        · exact e
      obtain ⟨rfl, rfl⟩ := psi_succK hn wv hl' hlt
      have hnR : ¬ Lt (.Psi .zero (succK n) β) R := by
        intro h
        have := (lt_K_iffY wv hn).mp (lt_of_lt_of_leY wv wR wK h hR)
        simp only [lev_succK, lev] at this
        omega
      rcases inC_psi_iff.mp hC with h | ⟨-, -, hβ, hβg⟩
      · exact absurd h hnR
      · have wβ := wv.psi.aF
        have hβS := lt_of_lt_of_leY wβ wg wS hβg hg
        exact Or.inr ⟨rfl, rfl, hβS, ih β (by size_omega) wβ (Or.inr hβS) hβ⟩
  · exact idx_low wv hl

/-- 添字の形の主要項の分類 -/
theorem idx_cases {n : Nat} (hn : 1 ≤ n) {h : Tm} (hp : isPrincipal h = true) (hi : Idx n h) :
    lev h ≤ n ∨ h = .K n ∨ h = succK n ∨
      ∃ b, h = .Psi .zero (succK n) b ∧ Lt b (succK n) ∧ Idx n b := by
  cases h with
  | zero => cases hp
  | plus _ _ => cases hp
  | one => exact Or.inl hn
  | K m =>
    rcases Nat.lt_or_eq_of_le (show m ≤ n from hi) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by rw [h]))
  | Om c =>
    rcases hi with h | h
    · exact Or.inr (Or.inr (Or.inl (by rw [h]; rfl)))
    · exact Or.inl h
  | Xi m a => exact Or.inl hi
  | Psi x p b =>
    rcases hi with h | ⟨rfl, rfl, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr ⟨b, rfl, h⟩))

/-! ### 節点（`Ξ` と `Ψ`、`WF/Node.lean`） -/

/-- 節点の像 -/
theorem Node.emb {X : Tm} (h : Node X) (w : WNF X) : CompactOCF.emb X 0 =
    .Psi (CompactOCF.emb (ix X) (lev X)) (CompactOCF.emb (tg X) 0) (sh (CompactOCF.emb (ar X) 0)) := by
  rcases h with ⟨n, a, rfl⟩ | ⟨x, p, a, rfl⟩
  · have := w.xi.1
    simp only [CompactOCF.emb, ix, tg, ar, lev]
    rw [ite_eq_right (by omega)]
  · simp only [CompactOCF.emb, ix, tg, ar, lev]
    rw [ite_eq_right (ne_succK0 w.psi.piF)]

/-- 添字は `K_n^+` 以下（`n` は階） -/
theorem ix_le_succK {X : Tm} (hX : Node X) (dX : D X) : Le (ix X) (succK (lev X)) := by
  induction X using size_induction with
  | h X ih =>
  rcases hX with ⟨n, a, rfl⟩ | ⟨x, p, a, rfl⟩
  · exact dX.xi.2
  · have wX := dX.wnf
    have hP := wX.psi
    have hl := lev_pos_psi wX
    have wS := wnf_succK hl
    have key : WNF (mi p) ∧ Le (mi p) (succK (lev p)) := by
      rcases hP.tgt with ⟨c, rfl, -⟩ | ⟨n, q, rfl⟩ | ⟨ζ, κ, b, rfl, -⟩
      · exact ⟨WNF.one, Or.inr (bot_ltY rfl (Nat.le_trans hl (Nat.le_succ _)) rfl rfl wS)⟩
      · exact ⟨dX.psi.2.1.xi.1.wnf, dX.psi.2.1.xi.2⟩
      · exact ⟨hP.piF.psi.xiF, ih _ (by size_omega) (Or.inr ⟨_, _, _, rfl⟩) dX.psi.2.1⟩
    exact Or.inr (lt_of_lt_of_leY hP.xiF key.1 wS hP.mlt key.2)

/-- 添字についての崩壊の性質：`X ∈ M^ξ` なので、`C(ξ, X)` の `K_n` 未満の元は `X` 未満 -/
theorem coll_ix {X : Tm} (hX : Node X) (wX : WNF X) (h0 : ix X ≠ .zero) :
    ∀ z, WNF z → CompactOCF.inC z (ix X) X = true → Lt z (.K (lev X)) → Lt z X := by
  induction X using size_induction with
  | h X ih =>
  intro z wz hz hzK
  rcases hX with ⟨n, a, rfl⟩ | ⟨x, p, a, rfl⟩
  · exact coll_xi0 wX z wz hz hzK
  · have hP := wX.psi
    have hXp := lt_psi_targetY wX
    have hza : CompactOCF.inC z a (.Psi x p a) = true := inC_mono z _ _ _ _ hz (fun _ _ h => h)
      (fun v hv h => lt_of_lt_of_leY (wz.of_mem_subs hv) hP.xiF hP.aF h wX.xi_le)
    refine coll_psiY wX z wz hza ?_
    have wm : WNF (mi p) := WFY.WNF.mi hP.piF
    have hzm : CompactOCF.inC z (mi p) p = true := inC_mono z _ _ _ _ hz
      (fun v hv h => lt_transY (wz.of_mem_subs hv) wX hP.piF h hXp)
      (fun v hv h => lt_transY (wz.of_mem_subs hv) hP.xiF wm h hP.mlt)
    rcases hP.tgt with ⟨c, rfl, -⟩ | ⟨n, q, rfl⟩ | ⟨ζ, κ, b, rfl, hζ⟩
    · exact absurd (lt_oneY hP.xiF hP.mlt) h0
    · exact coll_xi0 hP.piF z wz hzm hzK
    · exact ih _ (by size_omega) (Or.inr ⟨_, _, _, rfl⟩) hP.piF hζ z wz hzm hzK

/-- 節点の性質のまとめ -/
structure NodeF (X : Tm) : Prop extends Nd X where
  dξ : D (ix X)
  dπ : D (tg X)
  da : D (ar X)
  lev1 : 1 ≤ lev X
  ltK : Lt X (.K (lev X))
  tg_le : Le (tg X) (.K (lev X))
  capξ : Le (ix X) (succK (lev X))
  idx : Idx (lev X) (ix X)
  collξ : ix X ≠ .zero → ∀ z, WNF z → inC z (ix X) X = true → Lt z (.K (lev X)) → Lt z X

theorem nodeF {X : Tm} (hX : Node X) (dX : D X) : NodeF X := by
  have wX := dX.wnf
  have Y := nd hX wX
  have hl : 1 ≤ lev X := lev_posY wX hX.ne_zero
  have hK : Lt X (.K (lev X)) := (lt_K_iffY wX hl).mpr (Nat.le_refl _)
  have hcap := ix_le_succK hX dX
  refine ⟨Y, ?_, ?_, ?_, hl, hK, Y.tg_leK, hcap,
    idx_of_inC hl Y.wξ wX hcap (Or.inr hK) _ Y.wξ hcap Y.Cξ, coll_ix hX wX⟩ <;>
  rcases hX with ⟨n, a, rfl⟩ | ⟨x, p, a, rfl⟩ <;>
  first | exact dX.xi.1 | exact D.K hl | exact dX.psi.1 | exact dX.psi.2.1 | exact dX.psi.2.2

end CompactOCF.W
