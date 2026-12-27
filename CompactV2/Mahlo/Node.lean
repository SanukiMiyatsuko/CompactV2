import MahloV2.WF.Wmax

/-! # 新しい ocf-mahlo（MahloV2）の節点

`Ξ_n(a)` を目標 `M_n`・引数 `a` の崩壊とみなし、`Ψ_π(a)` と同じ形で扱う（`tg`・`ar`）。節点の性質（`nd`）は
Compact 側の `WF/Node.lean` と同じ形で、`Ψ` が Buchholz 型なので添字は無い。 -/

namespace MahloOCF.V

open Tm

/-- `Ξ` か `Ψ` の項 -/
def Node (X : Tm) : Prop := (∃ n a, X = .Xi n a) ∨ (∃ p a, X = .Psi p a)

def tg : Tm → Tm
  | .Xi n _ => .M n
  | .Psi p _ => p
  | _ => .zero

def ar : Tm → Tm
  | .Xi _ a => a
  | .Psi _ a => a
  | _ => .zero

theorem Node.prin {X : Tm} (h : Node X) : isPrincipal X = true := by
  rcases h with ⟨n, a, rfl⟩ | ⟨p, a, rfl⟩ <;> rfl

theorem Node.size {X : Tm} (h : Node X) : (tg X).size < X.size ∧ (ar X).size < X.size := by
  rcases h with ⟨n, a, rfl⟩ | ⟨p, a, rfl⟩
  · have := a.size_pos
    simp only [tg, ar, Tm.size]; exact ⟨by omega, by omega⟩
  · have := a.size_pos
    simp only [tg, ar, Tm.size]; exact ⟨by omega, by omega⟩

theorem Node.inC {X : Tm} (h : Node X) (g d : Tm) : inC X g d = true ↔
    Lt X d ∨ (inC (tg X) g d = true ∧ inC (ar X) g d = true ∧ Lt (ar X) g) := by
  rcases h with ⟨n, a, rfl⟩ | ⟨p, a, rfl⟩
  · rw [inC_xi_iff]; simp only [tg, ar, inC_M, true_and]
  · exact inC_psi_iff

/-- `d` より小さい項は `C(g, d)` に入る -/
theorem inC_of_lt {d : Tm} (hd : WNF d) {g : Tm} : ∀ {z}, WNF z → Lt z d → inC z g d = true
  | .zero, _, _ => inC_zero _ _
  | .M _, _, _ => inC_M _ _ _
  | .plus a b, h, l => by
    rw [inC_plus, inC_of_lt hd h.plus.1 (transY h.plus.1 h hd (lt_plus_leftY h) l),
      inC_of_lt hd h.plus.2.1 (transY h.plus.2.1 h hd
        ((goodYL (wnf_list1 h)).lt_plus_right (mem_subsL_self (by simp))) l)]
    rfl
  | .Om a, h, l => by
    rw [inC_om]
    exact inC_of_lt hd h.om.1 (transY h.om.1 h hd ((goodYL (wnf_list1 h)).lt_om_selfS a (mem_subsL_self (by simp))) l)
  | .Xi _ _, _, l => inC_of_lt_node (.inl ⟨_, _, rfl⟩) l
  | .Psi _ _, _, l => inC_of_lt_node (.inr ⟨_, _, rfl⟩) l

theorem inC_up {z g g' x y : Tm} (wz : WNF z) (wg : WNF g) (wg' : WNF g') (wx : WNF x) (wy : WNF y)
    (hg : Le g g') (hxy : Le x y) (h : MahloOCF.inC z g x = true) : MahloOCF.inC z g' y = true :=
  inC_mono z _ _ _ _ h (fun _ hv h => lt_of_lt_of_leY (wz.of_mem_subs hv) wx wy h hxy)
    (fun _ hv h => lt_of_lt_of_leY (wz.of_mem_subs hv) wg wg' h hg)

/-- 節点の性質のまとめ -/
structure Nd (X : Tm) : Prop where
  wX : WNF X
  wπ : WNF (tg X)
  wa : WNF (ar X)
  lt_tg : Lt X (tg X)
  tg_leM : 1 ≤ lev X ∧ Le (tg X) (.M (lev X))
  Ca : inC (ar X) (ar X) X = true
  Cπ : inC (tg X) (ar X) X = true
  coll : ∀ z, WNF z → inC z (ar X) X = true → Lt z (tg X) → Lt z X

theorem nd {X : Tm} (hX : Node X) (wX : WNF X) : Nd X := by
  have hl : 1 ≤ lev X := lev_posY wX (by rintro rfl; cases hX.prin)
  have G := goodYL (wnf_list1 wX)
  have hS := mem_subsL_self (show X ∈ [X] by simp)
  rcases hX with ⟨n, a, rfl⟩ | ⟨p, a, rfl⟩
  · exact ⟨wX, WNF.M' hl, wX.xi.2.1, (lt_M_iffY wX hl).2 (Nat.le_refl _), ⟨hl, .inl rfl⟩, G.xi_self hS, inC_M _ _ _,
      coll_xi0 wX⟩
  · have hP := wX.psi
    refine ⟨wX, hP.piF, hP.aF, lt_psi_targetY wX, ⟨hl, .inr ((lt_M_iffY hP.piF hl).2 (Nat.le_refl _))⟩, hP.Ca, ?_, fun z wz hz h => ?_⟩
    · rcases wX.psi_shape with rfl | ⟨c, rfl, hs⟩ | ⟨n, d, rfl⟩
      · simp only [tg, inC_om, inC_zero]
      · rw [tg, inC_om]; exact inC_of_lt wX hP.piF.om.1 (cxY wX hs)
      · have wd := hP.piF.xi.2.1
        have hb := G.base_self hS
        rw [baseOf_xi_iff] at hb
        exact inC_xi_iff.2 (.inr ⟨inC_up wd wd hP.aF wX wX (.inr (hP.act _ _ rfl)) (.inl rfl) hb.2, hP.act _ _ rfl⟩)
    · have G := goodYL (wnf_list2 wX wz)
      exact G.coll_psiS (mem_subsL_self (by simp)) z (mem_subsL_self (by simp)) hz h

/-- 節点の大小から、Compact 側の比較の条件 `E` に使う事実を出す。`y < tg x` のとき、`x < y` なら
`ar x < ar y` か `y ∉ C(ar x, x)`（目標か引数が入らない） -/
theorem lt_cases {x y : Tm} (hy : Node y) (X : Nd x) (Y : Nd y) (h : Lt x y) :
    ¬ Lt y (tg x) ∨ (Lt y (tg x) ∧ Lt x (tg y) ∧
      ((Lt (ar x) (ar y) ∧ inC (ar x) (ar y) y = true ∧ inC (tg x) (ar y) y = true) ∨
       (Le (ar y) (ar x) ∧ ¬ (inC (ar y) (ar x) x = true ∧ inC (tg y) (ar x) x = true)) ∨
       (ar x = ar y ∧ tg x = tg y))) := by
  by_cases hyπ : Lt y (tg x)
  · have hxκ := transY X.wX Y.wX Y.wπ h Y.lt_tg
    refine .inr ⟨hyπ, hxκ, ?_⟩
    rcases triY X.wa Y.wa with k | k | k
    · exact .inl ⟨k, inC_up X.wa X.wa Y.wa X.wX Y.wX (.inr k) (.inr h) X.Ca,
        inC_up X.wπ X.wa Y.wa X.wX Y.wX (.inr k) (.inr h) X.Cπ⟩
    · refine .inr ?_
      rcases triY Y.wπ X.wπ with j | j | j
      · exact .inl ⟨.inl k.symm, fun c => Lt.asymmY X.wX Y.wπ hxκ (X.coll _ Y.wπ c.2 j)⟩
      · exact .inr ⟨k, j.symm⟩
      · exact absurd hyπ (Lt.asymmY X.wπ Y.wX (Y.coll _ X.wπ (inC_up X.wπ X.wa Y.wa X.wX Y.wX (.inl k) (.inr h) X.Cπ) j))
    · exact .inr (.inl ⟨.inr k, fun c => Lt.asymmY X.wX Y.wX h (X.coll _ Y.wX ((hy.inC _ _).2 (.inr ⟨c.2, c.1, k⟩)) hyπ)⟩)
  · exact .inl hyπ

theorem node_ext {x y : Tm} (hx : Node x) (hy : Node y) (wx : WNF x) (wy : WNF y) (ha : ar x = ar y) (ht : tg x = tg y) : x = y := by
  rcases hx with ⟨n, a, rfl⟩ | ⟨p, a, rfl⟩ <;> rcases hy with ⟨m, b, rfl⟩ | ⟨q, b, rfl⟩ <;> simp only [ar, tg] at ha ht
  · injection ht with ht; rw [ha, ht]
  · subst ht; rcases wy.psi.tgt with e | ⟨_, e, _⟩ | ⟨_, _, e⟩ <;> cases e
  · subst ht; rcases wx.psi.tgt with e | ⟨_, e, _⟩ | ⟨_, _, e⟩ <;> cases e
  · rw [ha, ht]

/-! ### 節点以外の主要項 -/

theorem lt_M_node {m : Nat} {y : Tm} (hm : 1 ≤ m) (Y : Nd y) : Lt y (.M m) → Le (tg y) (.M m) := fun h => by
  have hl := (lt_M_iffY Y.wX hm).1 h
  have h1 := Y.tg_leM.2
  rcases Nat.lt_or_eq_of_le hl with k | k
  · exact .inr (by rcases h1 with e | e
                   · rw [e]; exact lt_of_lev_lt' (by simp only [lev]; omega)
                   · exact transY Y.wπ (WNF.M' Y.tg_leM.1) (WNF.M' hm) e (lt_of_lev_lt' (by simp only [lev]; omega)))
  · rw [k] at h1; exact h1

end MahloOCF.V
