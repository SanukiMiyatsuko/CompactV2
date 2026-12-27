import CompactV2.WF.Basic

/-! # 節点

`Ξ_n(a)` を添字 `a`・目標 `K_n`・引数 `a` の `Ψ` とみなす（`ix`・`tg`・`ar`）。すると `Ξ` と `Ψ` の四通りの比較は、
すべて同じ条件 `E` で書ける（`lt_iff_E`）。強さの証明（`Strength/`）と基本列（`FS/`）で使う。 -/

namespace CompactOCF.W

open Tm

/-- `Ξ` か `Ψ` の項 -/
def Node (X : Tm) : Prop := (∃ n a, X = .Xi n a) ∨ (∃ x p a, X = .Psi x p a)

/-- 目標（`Ξ_n(a)` では `K_n`） -/
def tg : Tm → Tm
  | .Xi n _ => .K n
  | .Psi _ p _ => p
  | _ => .zero

/-- Mahlo 添字（`Ξ_n(a)` では `a`） -/
def ix : Tm → Tm
  | .Xi _ a => a
  | .Psi x _ _ => x
  | _ => .zero

/-- 引数 -/
def ar : Tm → Tm
  | .Xi _ a => a
  | .Psi _ _ a => a
  | _ => .zero

theorem Node.principal {X : Tm} (h : Node X) : isPrincipal X = true := by
  rcases h with ⟨n, a, rfl⟩ | ⟨x, p, a, rfl⟩ <;> rfl

theorem Node.size {X : Tm} (h : Node X) :
    (ix X).size < X.size ∧ (tg X).size < X.size ∧ (ar X).size < X.size := by
  rcases h with ⟨n, a, rfl⟩ | ⟨x, p, a, rfl⟩
  · have := a.size_pos
    simp only [ix, tg, ar, Tm.size]; exact ⟨by omega, by omega, by omega⟩
  · have := a.size_pos
    simp only [ix, tg, ar, Tm.size]; exact ⟨by omega, by omega, by omega⟩

/-- 節点が `C(g, d)` に入る条件 -/
theorem Node.inC {X : Tm} (h : Node X) (g d : Tm) : inC X g d = true ↔
    Lt X d ∨ (inC (tg X) g d = true ∧ inC (ix X) g d = true ∧ inC (ar X) g d = true ∧ Lt (ar X) g) := by
  rcases h with ⟨n, a, rfl⟩ | ⟨x, p, a, rfl⟩
  · rw [inC_xi_iff]
    simp only [ix, tg, ar, inC_K, true_and]
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨h1, h1, h2⟩
    · rintro (h | ⟨h1, -, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨h1, h2⟩
  · exact inC_psi_iff

theorem Node.ne_zero {X : Tm} (h : Node X) : X ≠ .zero := by
  rcases h with ⟨n, a, rfl⟩ | ⟨x, p, a, rfl⟩ <;> intro e <;> cases e

/-- 節点の性質のまとめ -/
structure Nd (X : Tm) : Prop where
  wX : WNF X
  wξ : WNF (ix X)
  wπ : WNF (tg X)
  wa : WNF (ar X)
  lt_tg : Lt X (tg X)
  tg_leK : Le (tg X) (.K (lev X))
  Cξ : inC (ix X) (ix X) X = true
  Ca : inC (ar X) (ar X) X = true
  Cπ : inC (tg X) (ar X) X = true
  le : Le (ix X) (ar X)
  coll : ∀ z, WNF z → inC z (ar X) X = true → Lt z (tg X) → Lt z X

theorem nd {X : Tm} (hX : Node X) (wX : WNF X) : Nd X := by
  have hl : 1 ≤ lev X := lev_posY wX hX.ne_zero
  have hK : Lt X (.K (lev X)) := (lt_K_iffY wX hl).mpr (Nat.le_refl _)
  rcases hX with ⟨n, a, rfl⟩ | ⟨x, p, a, rfl⟩
  · have hC : inC a a (.Xi n a) = true := inC_of_fr a wX.xi.2.2.2 (fun _ _ h => h)
      (fun w hw => inC_of_lt_node (fr_node hw) (FWOrder.k2x wX w hw))
    exact ⟨wX, wX.xi.2.1, WNF.K' hl, wX.xi.2.1, hK, Or.inl rfl, hC, hC, inC_K _ _ _, Or.inl rfl,
      coll_xi0 wX⟩
  · have hP := wX.psi
    have G := goodY3 wX wX wX
    have hS := mem3_a (.Psi x p a) (.Psi x p a) (.Psi x p a)
    exact ⟨wX, hP.xiF, hP.piF, hP.aF, lt_psi_targetY wX,
      Or.inr ((lt_K_iffY hP.piF hl).mpr (Nat.le_refl _)), FWOrder.ms wX, G.inC_argS hS,
      G.inC_tgtS hS, wX.xi_le, coll_psiY wX⟩

/-! ### 節点どうしの比較の条件 -/

/-- `Ψ` どうしの比較の条件（Prop. 4.20）を `Ξ` にも広げたもの -/
def E (x y : Tm) : Prop :=
  ¬ Lt y (tg x) ∨ (Lt y (tg x) ∧ Lt x (tg y) ∧
    ((Lt (ar x) (ar y) ∧ inC (ar x) (ar y) y = true ∧ inC (ix x) (ar y) y = true ∧
        inC (tg x) (ar y) y = true) ∨
      (cmp (ar y) (ar x) ≠ .gt ∧ ¬ (inC (ar y) (ar x) x = true ∧ inC (ix y) (ar x) x = true ∧
        inC (tg y) (ar x) x = true)) ∨
      (cmp (ar x) (ar y) = .eq ∧ tg y = tg x ∧ Lt (ix x) (ix y) ∧ inC (ix x) (ar y) y = true) ∨
      (Lt (ix y) (ix x) ∧ inC (ix y) (ix x) x = false)))

/-- `x < y` なら、`C(g, x)` の元は `C(g', y)`（`g ≤ g'`）に入る -/
theorem inC_up {z g g' x y : Tm} (wz : WNF z) (wg : WNF g) (wg' : WNF g') (wx : WNF x) (wy : WNF y)
    (hg : Le g g') (hxy : Lt x y) (h : inC z g x = true) : inC z g' y = true :=
  inC_mono z _ _ _ _ h (fun _ hv h => lt_transY (wz.of_mem_subs hv) wx wy h hxy)
    (fun _ hv h => lt_of_lt_of_leY (wz.of_mem_subs hv) wg wg' h hg)

theorem tg_ne_K {x p a : Tm} (h : WNF (.Psi x p a)) (n : Nat) : p ≠ .K n := by
  rcases h.psi.tgt with ⟨c, rfl, -⟩ | ⟨m, q, rfl⟩ | ⟨ζ, κ, b, rfl, -⟩ <;> intro e <;> cases e

theorem node_ext {x y : Tm} (hx : Node x) (hy : Node y) (wx : WNF x) (wy : WNF y)
    (ht : tg y = tg x) (hi : ix x = ix y) (ha : ar x = ar y) : x = y := by
  rcases hx with ⟨n, a, rfl⟩ | ⟨ξ, π, a, rfl⟩ <;> rcases hy with ⟨m, b, rfl⟩ | ⟨σ, κ, b, rfl⟩ <;>
    simp only [tg, ix, ar] at ht hi ha
  · injection ht with ht; rw [ht, ha]
  · exact absurd ht (tg_ne_K wy n)
  · exact absurd ht.symm (tg_ne_K wx m)
  · rw [ht, hi, ha]

/-- 目標と引数が同じで添字だけ違う場合（Prop. 4.20 (3)） -/
theorem lt_case3 {x y : Tm} (hx : Node x) (hy : Node y) (X : Nd x) (Y : Nd y)
    (ha : ar x = ar y) (ht : tg y = tg x) (hi : Lt (ix x) (ix y))
    (hC : inC (ix x) (ar y) y = true) : Lt x y := by
  rcases hx with ⟨n, a, rfl⟩ | ⟨ξ, π, a, rfl⟩ <;> rcases hy with ⟨m, b, rfl⟩ | ⟨σ, κ, b, rfl⟩ <;>
    simp only [tg, ix, ar] at ht hi ha hC
  · subst ha; exact absurd hi (Lt.irrefl _)
  · exact absurd ht (tg_ne_K Y.wX n)
  · exact absurd ht.symm (tg_ne_K X.wX m)
  · subst ha; subst ht
    refine (lt_psi_psiY rfl ?_).mpr (Or.inr ⟨Y.lt_tg, X.lt_tg, Or.inr (Or.inr (Or.inl
      ⟨cmp_self _, rfl, hi, hC⟩))⟩)
    intro e
    injection e with e1
    rw [e1] at hi
    exact Lt.irrefl _ hi

theorem lt_iff_E {x y : Tm} (hx : Node x) (hy : Node y) (X : Nd x) (Y : Nd y) (hne : x ≠ y) :
    Lt x y ↔ E x y := by
  have wx := X.wX
  have wy := Y.wX
  have wa := X.wa
  have wb := Y.wa
  have wξ := X.wξ
  have wσ := Y.wξ
  have wπ := X.wπ
  have wκ := Y.wπ
  constructor
  · intro h
    by_cases hyπ : Lt y (tg x)
    · have hxκ : Lt x (tg y) := lt_transY wx wy wκ h Y.lt_tg
      refine Or.inr ⟨hyπ, hxκ, ?_⟩
      rcases triY wa wb with hab | hab | hba
      · exact Or.inl ⟨hab, inC_up wa wa wb wx wy (Or.inr hab) h X.Ca,
          inC_up wξ wξ wb wx wy (Or.inr (lt_of_le_of_ltY wξ wa wb X.le hab)) h X.Cξ,
          inC_up wπ wa wb wx wy (Or.inr hab) h X.Cπ⟩
      · rcases triY wκ wπ with hκ | hκ | hκ
        · refine Or.inr (Or.inl ⟨by rw [hab, cmp_self]; decide, fun hC => ?_⟩)
          have := X.coll _ wκ hC.2.2 hκ
          exact Lt.asymmY wx wκ (lt_transY wx wy wκ h Y.lt_tg) this
        · by_cases hσ : inC (ix y) (ar x) x = true
          · rcases triY wξ wσ with hi | hi | hi
            · exact Or.inr (Or.inr (Or.inl ⟨by rw [hab, cmp_self], hκ, hi,
                inC_up wξ wξ wb wx wy (by rw [← hab]; exact X.le) h X.Cξ⟩))
            · exact absurd (node_ext hx hy wx wy hκ hi hab) hne
            · exact absurd (lt_case3 hy hx Y X hab.symm hκ.symm hi hσ) (Lt.asymmY wx wy h)
          · exact Or.inr (Or.inl ⟨by rw [hab, cmp_self]; decide, fun hC => hσ hC.2.1⟩)
        · exact absurd hyπ (Lt.asymmY wπ wy
            (Y.coll _ wπ (inC_up wπ wa wb wx wy (Or.inl hab) h X.Cπ) hκ))
      · refine Or.inr (Or.inl ⟨ne_gt_of_le (Or.inr hba), fun hC => ?_⟩)
        exact Lt.asymmY wx wy h (X.coll _ wy ((hy.inC _ _).mpr
          (Or.inr ⟨hC.2.2, hC.2.1, hC.1, hba⟩)) hyπ)
    · exact Or.inl hyπ
  · rintro (h | ⟨-, hxκ, h | h | h | h⟩)
    · exact lt_of_lt_of_leY wx wπ wy X.lt_tg (le_of_not_ltY wy wπ h)
    · exact Y.coll _ wx ((hx.inC _ _).mpr (Or.inr ⟨h.2.2.2, h.2.2.1, h.2.1, h.1⟩)) hxκ
    · rcases triY wx wy with e | e | e
      · exact e
      · exact absurd e hne
      · have hba := le_of_ne_gtY wb wa h.1
        exact absurd ⟨inC_up wb wb wa wy wx hba e Y.Ca,
          inC_up wσ wσ wa wy wx (le_transY wσ wb wa Y.le hba) e Y.Cξ,
          inC_up wκ wb wa wy wx hba e Y.Cπ⟩ h.2
    · exact lt_case3 hx hy X Y (FWOrder.eq wa wb h.1) h.2.1 h.2.2.1 h.2.2.2
    · rcases triY wx wy with e | e | e
      · exact e
      · exact absurd e hne
      · rw [inC_up wσ wσ wξ wy wx (Or.inr h.1) e Y.Cξ] at h
        exact absurd h.2 (by decide)

/-! ### `Ψ` の標準形を作る -/

theorem WNF.mk_psi {x p a m : Tm} (hx : WNF x) (hp : WNF p) (ha : WNF a) (hr : isRegTerm p = true)
    (hCa : inC a a p = true) (hCp : inC p a p = true) (hCx : inC x x p = true) (hm : mOf p = some m)
    (hlt : Lt x m) : WNF (.Psi x p a) := by
  show isNF (.Psi x p a) = true
  simp only [isNF, Bool.and_eq_true, hm]
  exact ⟨⟨⟨⟨⟨⟨⟨hx, hp⟩, ha⟩, hr⟩, hCa⟩, hCp⟩, hCx⟩, by unfold lt; rw [show cmp x m = .lt from hlt]; rfl⟩

end CompactOCF.W
