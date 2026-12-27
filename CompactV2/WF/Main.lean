import CompactV2.WF.Closure

/-! 記法系だけで述べた主定理。大基数の仮定も `Classical.choice` も使わない（公理は `propext`・`Quot.sound`
だけ。末尾の `#guard_msgs` で検査）。意味論（`CompactV2/Semantics`）は読み込まない。 -/

namespace CompactOCF

open W

/-- 標準形の項の型 -/
abbrev NF : Type := {t : Tm // isNF t = true}

/-- 標準形の上の順序 -/
def NFLt (a b : NF) : Prop := lt a.1 b.1 = true

theorem lt_iff_Lt {a b : Tm} : lt a b = true ↔ Lt a b := by
  unfold lt Lt
  simp only [beq_iff_eq]

theorem nfLt_iff {a b : NF} : NFLt a b ↔ Lt a.1 b.1 := lt_iff_Lt

/-- 主定理：標準形の上の `<` は整礎 -/
theorem wellFounded_NFLt : WellFounded NFLt :=
  Subrelation.wf (fun h => nfLt_iff.mp h) wellFounded_isNF

/-- 標準形の上の `<` は狭義全順序 -/
theorem lt_strictTotal_NF :
    (∀ a : NF, ¬ NFLt a a) ∧ (∀ a b c : NF, NFLt a b → NFLt b c → NFLt a c) ∧
      (∀ a b : NF, NFLt a b ∨ a = b ∨ NFLt b a) := by
  refine ⟨fun a h => Lt.irrefl _ (nfLt_iff.mp h), fun a b c h1 h2 =>
    nfLt_iff.mpr (lt_transY a.2 b.2 c.2 (nfLt_iff.mp h1) (nfLt_iff.mp h2)), fun a b => ?_⟩
  rcases triY a.2 b.2 with h | h | h
  · exact Or.inl (nfLt_iff.mpr h)
  · exact Or.inr (Or.inl (Subtype.ext h))
  · exact Or.inr (Or.inr (nfLt_iff.mpr h))

/-- 標準形の上で `cmp` が `.eq` ⟺ 等しい -/
theorem cmp_eq_iff_NF (a b : NF) : cmp a.1 b.1 = .eq ↔ a = b :=
  ⟨fun e => Subtype.ext (FWOrder.eq a.2 b.2 e), fun e => by rw [e]; exact cmp_self _⟩

/-- 標準形の上で `cmp` は反対称 -/
theorem cmp_swap_NF (a b : NF) : cmp b.1 a.1 = (cmp a.1 b.1).swap := FWOrder.swap a.2 b.2

end CompactOCF

/-- info: 'CompactOCF.wellFounded_NFLt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CompactOCF.wellFounded_NFLt

/-- info: 'CompactOCF.lt_strictTotal_NF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CompactOCF.lt_strictTotal_NF

/-- info: 'CompactOCF.cmp_eq_iff_NF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CompactOCF.cmp_eq_iff_NF
