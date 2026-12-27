import CompactV2.WF.Main

/-! ## 元の Compact の標準形

元の `isNF` を `isNFOld` として写し、元の標準形がここでも標準形であることを示す（`isNF_of_old`）。`cmp` は同じ関数なので、
元の体系の順序は、この体系の順序を `isNFOld` に制限したものになる。 -/

namespace CompactOCF

open Tm W

/-- 元の標準形の判定（`Ξ_n(a)` に `a ≤ K_n^+`、`Ψ^ξ_π(a)` に `ξ ∈ C(m(π), π)` を課す） -/
def isNFOld (t : Tm) : Bool :=
  match t with
  | zero | one => true
  | K n => n ≥ 1
  | plus a b =>
    isPrincipal a && b != zero && isNFOld a && isNFOld b &&
      (match summands b with
       | h :: _ => cmp h a != .gt
       | [] => false)
  | Om a => isNFOld a && a != zero && lt a t
  | Xi n a => n ≥ 1 && isNFOld a && a != zero && cmp a (succK n) != .gt && inC a a (K n)
  | Psi xi pi a =>
    isNFOld xi && isNFOld pi && isNFOld a && isRegTerm pi && cmp xi a != .gt &&
      inC a a pi && inC xi a pi && inC pi a pi &&
      (match mOf pi with
       | some m => lt xi m && inC xi m pi
       | none => false)

namespace W

theorem wnf_succK {n : Nat} (hn : 1 ≤ n) : WNF (succK n) := WNF.om_succT (z := .K n) (WNF.K' hn)

/-- 階 `n + 1` の `Ω` の不動点は `K_n^+` より大きい -/
theorem succK_lt_OF {n : Nat} (hn : 1 ≤ n) {X : Tm} (hX : IsOF X) (hXF : WNF X)
    (hl : lev X = n + 1) : Lt (succK n) X := by
  refine (lt_om_OFG hX).mpr ((lt_plus_prin_iffY (wnf_succK hn).om.1 hX.principal).mpr ?_)
  exact bot_ltY rfl (by simp only [lev]; omega) hX.principal
    (by rcases hX with ⟨m, a, rfl⟩ | ⟨ξ, π, a, rfl, -, -⟩ <;> rfl) hXF

/-- `p ≤ K_n^+` のとき、`p` 未満で `C(p, Ξ_n(p))` に入る `x` は `C(x, Ξ_n(p))` に入る -/
theorem mi_xi {x p : Tm} {n : Nat} (hπF : WNF (.Xi n p)) (hpK : cmp p (succK n) ≠ .gt)
    (wx : WNF x) (hξp : Lt x p) (hξC : inC x p (.Xi n p) = true) : inC x x (.Xi n p) = true := by
  obtain ⟨hn, wp, -, -⟩ := hπF.xi
  have wS := wnf_succK hn
  have wK := WNF.K' hn
  have wK1 := wS.om.1
  have hpKp : Le p (succK n) := le_of_ne_gtY wp wS hpK
  have hξK : Lt x (succK n) := lt_of_lt_of_leY wx wp wS hξp hpKp
  have key : ∀ y, WNF y → Le y x → inC y p (.Xi n p) = true → inC y x (.Xi n p) = true := by
    intro y
    induction y using size_induction with
    | h y ih =>
      intro hyF hyξ hy
      have hyK : Lt y (succK n) := lt_of_le_of_ltY hyF wx wS hyξ hξK
      have hly : lev y ≤ n + 1 := by
        have := lev_le_of_lt_gen hyK; simp only [succK, lev] at this; exact this
      cases y with
      | zero => exact inC_zero _ _
      | one => exact inC_one _ _
      | K m => exact inC_K m _ _
      | plus a b =>
        rw [inC_plus, Bool.and_eq_true] at hy ⊢
        exact ⟨ih a (by size_omega) hyF.plus.1
            (le_transY hyF.plus.1 hyF wx (Or.inr (lt_plus_leftY hyF)) hyξ) hy.1,
          ih b (by size_omega) hyF.plus.2.1
            (le_transY hyF.plus.2.1 hyF wx (Or.inr (lt_plus_rightY hyF)) hyξ) hy.2⟩
      | Om e =>
        rw [inC_om] at hy ⊢
        exact ih e (by size_omega) hyF.om.1 (le_transY hyF.om.1 hyF wx (Or.inr hyF.om.2.2) hyξ) hy
      | Xi m f =>
        refine inC_xi_iff.mpr (Or.inl ?_)
        rcases inC_xi_iff.mp hy with h | -
        · exact h
        simp only [lev] at hly
        rcases Nat.lt_or_ge n m with hm | hm
        · exfalso
          obtain rfl : m = n + 1 := by omega
          exact Lt.asymmY wS hyF (succK_lt_OF hn (xiOF _ _) hyF rfl) hyK
        · exact coll_xi0 hπF _ hyF hy ((lt_K_iffY hyF hn).mpr (by simpa only [lev] using hm))
      | Psi τ κ β =>
        by_cases hlt : Lt (.Psi τ κ β) (.Xi n p)
        · exact inC_psi_iff.mpr (Or.inl hlt)
        rcases inC_psi_iff.mp hy with h | ⟨hκ, hτ, hβ, hβp⟩
        · exact absurd h hlt
        have hP := hyF.psi
        have hlκ : lev κ = n + 1 := by
          simp only [lev] at hly
          rcases Nat.lt_or_ge n (lev κ) with h1 | h1
          · omega
          · exact absurd (coll_xi0 hπF _ hyF hy ((lt_K_iffY hyF hn).mpr
              (by simpa only [lev] using h1))) hlt
        rcases hyF.shape with ⟨c, rfl, rfl⟩ | hsh
        · have hcF := hyF.psiOm.1
          have wβ := hP.aF
          have hKc : Lt (.K n) c := by
            rcases triY wK hcF with h | h | h
            · exact h
            · exact absurd h.symm (hP.piF.om_ne_k)
            · have := (lt_K_iffY hcF hn).mp h
              simp only [lev] at hlκ
              omega
          have hceq : c = .plus (.K n) .one := by
            rcases (lt_psi_omY hyF wK1).mp hyK with e | h
            · exact e
            · exact absurd h (not_lt_of_leY wK1 hcF (succT_leY wK hcF hKc))
          subst hceq
          have hβΩ : Lt β (.Om (.plus (.K n) .one)) := lt_of_lt_of_leY wβ wp wS hβp hpKp
          have hβy := coll_psiY hyF β wβ (inC_of_fr β hP.Ca (fun _ _ h => h)
            (fun w hw => inC_of_lt_node (fr_node hw) (FWOrder.k2 hyF w hw))) hβΩ
          have hβξ : Lt β x := lt_of_lt_of_leY wβ hyF wx hβy hyξ
          refine inC_psi_iff.mpr (Or.inr ⟨?_, inC_zero _ _, ?_, hβξ⟩)
          · simp [inC_om, inC_plus, inC_K, inC_one]
          · exact ih β (by size_omega) wβ (Or.inr hβξ) hβ
        · exfalso
          exact Lt.asymmY wS hyF (succK_lt_OF hn (IsOF.psi hyF (notOm_of_shape hsh)) hyF hlκ) hyK
  exact key _ wx (Or.inl rfl) hξC

/-- 元の標準形 `π` では、`m(π)` 未満で `C(m(π), π)` に入る `x` は `C(x, π)` に入る -/
theorem mi_old : ∀ π, isNFOld π = true → WNF π → IsTgt π → ∀ x, WNF x → Lt x (mi π) →
    inC x (mi π) π = true → inC x x π = true := by
  intro π
  induction π using size_induction with
  | h π ih =>
  intro ho hπF hT x wx hxm hxC
  rcases hT with ⟨c, rfl, -⟩ | ⟨n, p, rfl⟩ | ⟨ζ, κ, b, rfl, -⟩
  · have := lt_oneY wx hxm
    subst this
    exact inC_zero _ _
  · simp only [isNFOld, Bool.and_eq_true, bne_iff_ne, ne_eq] at ho
    exact mi_xi hπF ho.1.2 wx hxm hxC
  · have hP := hπF.psi
    have hπκ : Lt (.Psi ζ κ b) κ := lt_psi_targetY hπF
    have wmκ : WNF (mi κ) := WFY.WNF.mi hP.piF
    have hκo : isNFOld κ = true := by
      simp only [isNFOld, Bool.and_eq_true] at ho
      exact ho.1.1.1.1.1.1.1.2
    have hκ := ih κ (by simp only [Tm.size]; omega) hκo hP.piF hP.tgt x wx
      (lt_transY wx hP.xiF wmκ hxm hP.mlt)
      (inC_mono x ζ (.Psi ζ κ b) (mi κ) κ hxC
        (fun v hv h => lt_transY (wx.of_mem_subs hv) hπF hP.piF h hπκ)
        (fun v hv h => lt_transY (wx.of_mem_subs hv) hP.xiF wmκ h hP.mlt))
    refine inC_of_fr x hκ (fun _ _ h => h) (fun w hw => inC_of_lt_node (fr_node hw) ?_)
    have ww := wx.of_mem_subs (fr_spec hw).1
    have hwC := fr_of_inC x (fun v hv hvκ hvπ =>
      hvκ (lt_transY (wx.of_mem_subs hv) hπF hP.piF hvπ hπκ)) hxC w hw
    exact coll_psiY hπF w ww (inC_mono w ζ _ b _ hwC (fun _ _ h => h)
      (fun v hv h => lt_of_lt_of_leY (ww.of_mem_subs hv) hP.xiF hP.aF h hπF.xi_le)) (fr_spec hw).2

end W

/-- 元の標準形はここでも標準形 -/
theorem isNF_of_old : ∀ t : Tm, isNFOld t = true → isNF t = true := by
  intro t
  induction t with
  | zero | one => intro _; rfl
  | K n => intro h; exact h
  | plus a b iha ihb =>
    intro h
    simp only [isNFOld, isNF, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨h.1.1.1, iha h.1.1.2⟩, ihb h.1.2⟩, h.2⟩
  | Om a iha =>
    intro h
    simp only [isNFOld, isNF, Bool.and_eq_true] at h ⊢
    exact ⟨⟨iha h.1.1, h.1.2⟩, h.2⟩
  | Xi n a iha =>
    intro h
    simp only [isNFOld, isNF, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨h.1.1.1.1, iha h.1.1.1.2⟩, h.1.1.2⟩, h.2⟩
  | Psi ξ π a ihξ ihπ iha =>
    intro h
    simp only [isNFOld, isNF, Bool.and_eq_true] at h ⊢
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩, h6⟩, -⟩, h8⟩, h9⟩ := h
    have key : ∀ m, mOf π = some m → mi π = m ∧ IsTgt π := by
      intro m hm
      cases π with
      | Om c => simp only [mOf, Option.some.injEq] at hm; subst hm; exact ⟨rfl, Or.inl ⟨c, rfl, h4⟩⟩
      | Xi n p =>
        simp only [mOf, Option.some.injEq] at hm; subst hm; exact ⟨rfl, Or.inr (Or.inl ⟨n, p, rfl⟩)⟩
      | Psi ζ κ b =>
        simp only [mOf, Option.some.injEq] at hm; subst hm
        exact ⟨rfl, Or.inr (Or.inr ⟨ζ, κ, b, rfl, by simpa [isRegTerm] using h4⟩)⟩
      | _ => simp [mOf] at hm
    cases e : mOf π with
    | none => rw [e] at h9; simp at h9
    | some m =>
      rw [e] at h9
      simp only [Bool.and_eq_true] at h9 ⊢
      obtain ⟨hm, hT⟩ := key m e
      refine ⟨⟨⟨⟨⟨⟨⟨ihξ h1, ihπ h2⟩, iha h3⟩, h4⟩, h6⟩, h8⟩, ?_⟩, h9.1⟩
      exact mi_old π h2 (ihπ h2) hT ξ (ihξ h1) (by rw [hm]; exact lt_iff_Lt.mp h9.1)
        (by rw [hm]; exact h9.2)

end CompactOCF

/-- info: 'CompactOCF.isNF_of_old' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CompactOCF.isNF_of_old
