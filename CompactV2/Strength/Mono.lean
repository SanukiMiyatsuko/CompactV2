import CompactV2.Strength.Facts

/-! `emb` が元の標準形の `cmp` と `inC` を保つこと。

`Ξ`・`Ψ` どうしの比較は、像でも元でも同じ条件 `E` で書ける（`lt_iff_E`・`lt_emb_iff`）。`E` に現れる `cmp`・`inC` は
大きさの和が小さいので、`cmp`（`OK.C`）・値としての `inC`（`OK.I`）・添字どうしの `cmp`（`OK.S`）を同時に帰納法で示す。 -/

namespace CompactOCF.W

open Tm

/-! ### 添字の `C` への所属 -/

/-- `Ψ^0_{K_n^+}(b)`（`b < K_n^+`）は `b` より大きい -/
theorem lt_psiS {n : Nat} {b : Tm} (h : WNF (.Psi .zero (succK n) b)) (hb : Lt b (succK n)) :
    Lt b (.Psi .zero (succK n) b) :=
  coll_psiY h b h.psi.aF ((goodY3 h h h).inC_argS (mem3_a _ _ _)) hb

theorem not_psiS_lt_K {n : Nat} (hn : 1 ≤ n) {b : Tm} (h : WNF (.Psi .zero (succK n) b)) :
    ¬ Lt (.Psi .zero (succK n) b) (.K n) := by
  intro h'
  have := (lt_K_iffY h hn).mp h'
  simp only [lev, lev_succK] at this
  omega

/-- 添字の形の項 `x ≤ g` は `C(g, K_n)` に入る -/
theorem idx_inC {n : Nat} (hn : 1 ≤ n) {g : Tm} (wg : WNF g) : ∀ x, WNF x → Idx n x → Le x g →
    inC x g (.K n) = true
  | .zero, _, _, _ => inC_zero _ _
  | .one, _, _, _ => inC_one _ _
  | .K m, _, _, _ => inC_K m _ _
  | .plus a b, w, hi, hx => by
    rw [inC_plus, Bool.and_eq_true]
    exact ⟨idx_inC hn wg a w.plus.1 hi.1 (le_transY w.plus.1 w wg (Or.inr (lt_plus_leftY w)) hx),
      idx_inC hn wg b w.plus.2.1 hi.2 (le_transY w.plus.2.1 w wg (Or.inr (lt_plus_rightY w)) hx)⟩
  | .Om c, w, hi, hx => by
    rcases hi with rfl | hi
    · exact inC_A1 n _ _
    · rw [inC_om]
      exact idx_inC hn wg c w.om.1 (idx_low w.om.1 hi) (le_transY w.om.1 w wg (Or.inr w.om.2.2) hx)
  | .Xi m a, w, hi, _ => inC_xi_iff.mpr (Or.inl ((lt_K_iffY w hn).mpr hi))
  | .Psi x p b, w, hi, hx => by
    rcases hi with hi | ⟨rfl, rfl, hb, hi⟩
    · exact inC_psi_iff.mpr (Or.inl ((lt_K_iffY w hn).mpr hi))
    · have hbg := lt_of_lt_of_leY w.psi.aF w wg (lt_psiS w hb) hx
      exact inC_psi_iff.mpr (Or.inr ⟨inC_A1 n _ _, inC_zero _ _,
        idx_inC hn wg b w.psi.aF hi (Or.inr hbg), hbg⟩)

/-- 添字の形の項 `x ≤ g` が `C(g, d)`（`d` は階 `n` 以下）に入ることは、`K_n` 未満の節点が入ることと同値 -/
theorem idx_inC_iff {n : Nat} (hn : 1 ≤ n) {g d x : Tm} (wg : WNF g) (wd : WNF d) (wx : WNF x)
    (hi : Idx n x) (hx : Le x g) (hd : lev d ≤ n) :
    inC x g d = true ↔ ∀ w, w ∈ fr (.K n) x → inC w g d = true :=
  inC_frY wx (WNF.K' hn) wd wg wg (idx_inC hn wg x wx hi hx)
    (Or.inr ((lt_K_iffY wd hn).mpr hd)) (Or.inl rfl)

theorem fr_low_node {n : Nat} (hn : 1 ≤ n) {X : Tm} (hX : Node X) (w : WNF X) (hl : lev X ≤ n) :
    fr (.K n) X = [X] := by
  have h := (lt_K_iffY w hn).mpr hl
  rcases hX with ⟨m, a, rfl⟩ | ⟨x, p, a, rfl⟩ <;> rw [fr] <;> simp only [h, ↓reduceIte]

theorem fr_psiS {n : Nat} (hn : 1 ≤ n) {b : Tm} (h : WNF (.Psi .zero (succK n) b)) :
    fr (.K n) (.Psi .zero (succK n) b) = fr (.K n) b := by
  rw [fr]
  simp only [not_psiS_lt_K hn h, ↓reduceIte]
  simp [fr, succK]

/-- 像の所属（十分条件）：節点と `K_m`（`m < n`）の像が入り、`x` 未満の添字の像が `G` 未満なら入る -/
theorem emb_inC_of {n : Nat} (hn : 1 ≤ n) {G d' : Tm}
    (hK : ∀ m, 1 ≤ m → m < n → inC (pin m) G d' = true) : ∀ x, D x → Idx n x →
    (∀ v, D v → Idx n v → v.size < x.size → Lt v x → Lt (emb v n) G) →
    (∀ w, w ∈ fr (.K n) x → inC (emb w 0) G d' = true) → inC (emb x n) G d' = true
  | .zero, _, _, _, _ => inC_zero _ _
  | .one, _, _, _, _ => inC_one _ _
  | .K m, d, hi, _, _ => by
    simp only [emb]
    by_cases h : m = n
    · rw [ite_eq_left h]; exact inC_K 1 _ _
    · rw [ite_eq_right h]; exact hK m d.wnf.k (Nat.lt_of_le_of_ne hi h)
  | .plus a b, d, hi, hG, hw => by
    have w := d.wnf
    simp only [emb]
    rw [inC_plus, Bool.and_eq_true]
    exact ⟨emb_inC_of hn hK a d.plus.1 hi.1 (fun v dv hv hs h => hG v dv hv (by size_omega)
        (lt_transY dv.wnf w.plus.1 w h (lt_plus_leftY w))) (fun v hv => hw v (fr_mem_plus_l hv)),
      emb_inC_of hn hK b d.plus.2 hi.2 (fun v dv hv hs h => hG v dv hv (by size_omega)
        (lt_transY dv.wnf w.plus.2.1 w h (lt_plus_rightY w))) (fun v hv => hw v (fr_mem_plus_r hv))⟩
  | .Om c, d, hi, hG, hw => by
    have w := d.wnf
    simp only [emb]
    by_cases h : c = .plus (.K n) .one
    · rw [ite_eq_left h]; exact inC_A1 1 _ _
    · rw [ite_eq_right h, inC_om]
      exact emb_inC_of hn hK c d.om (idx_low w.om.1 (hi.resolve_left h))
        (fun v dv hv hs h => hG v dv hv (by size_omega) (lt_transY dv.wnf w.om.1 w h w.om.2.2))
        (fun v hv => hw v (fr_mem_om hv))
  | .Xi m a, d, hi, _, hw =>
    hw _ (by rw [fr_low_node hn (Or.inl ⟨_, _, rfl⟩) d.wnf hi]; exact List.mem_singleton_self _)
  | .Psi x p b, d, hi, hG, hw => by
    have w := d.wnf
    rcases hi with hi | ⟨rfl, rfl, hb, hi⟩
    · rw [emb_low w hi]
      exact hw _ (by
        rw [fr_low_node hn (Or.inr ⟨_, _, _, rfl⟩) w hi]; exact List.mem_singleton_self _)
    · have hbx := lt_psiS w hb
      simp only [emb, ↓reduceIte]
      refine inC_psi_iff.mpr (Or.inr ⟨inC_A1 1 _ _, inC_zero _ _, ?_,
        hG b d.psi.2.2 hi (by size_omega) hbx⟩)
      exact emb_inC_of hn hK b d.psi.2.2 hi (fun v dv hv hs h => hG v dv hv (by size_omega)
        (lt_transY dv.wnf w.psi.aF w h hbx)) (fun v hv => hw v (by rw [fr_psiS hn w]; exact hv))

/-- 像の所属（必要条件）：`d'` の階が `1` 以下なら、像が入れば節点の像も入る -/
theorem emb_inC_fr {n : Nat} (hn : 1 ≤ n) {G d' : Tm} (hd : lev d' ≤ 1) : ∀ x, D x → Idx n x →
    inC (emb x n) G d' = true → ∀ w, w ∈ fr (.K n) x → inC (emb w 0) G d' = true
  | .zero, _, _, _, w, h | .one, _, _, _, w, h | .K _, _, _, _, w, h => by simp [fr] at h
  | .plus a b, d, hi, hC, w, h => by
    simp only [emb] at hC
    rw [inC_plus, Bool.and_eq_true] at hC
    rw [fr, List.mem_append] at h
    rcases h with h | h
    · exact emb_inC_fr hn hd a d.plus.1 hi.1 hC.1 w h
    · exact emb_inC_fr hn hd b d.plus.2 hi.2 hC.2 w h
  | .Om c, d, hi, hC, w, h => by
    rw [fr] at h
    simp only [emb] at hC
    by_cases hc : c = .plus (.K n) .one
    · subst hc; simp [fr] at h
    · rw [ite_eq_right hc, inC_om] at hC
      exact emb_inC_fr hn hd c d.om (idx_low d.wnf.om.1 (hi.resolve_left hc)) hC w h
  | .Xi m a, d, hi, hC, w, h => by
    rw [fr_low_node hn (Or.inl ⟨_, _, rfl⟩) d.wnf hi, List.mem_singleton] at h
    rw [h]; exact hC
  | .Psi x p b, d, hi, hC, w, h => by
    rcases hi with hi | ⟨rfl, rfl, hb, hi⟩
    · rw [fr_low_node hn (Or.inr ⟨_, _, _, rfl⟩) d.wnf hi, List.mem_singleton] at h
      rw [emb_low d.wnf hi] at hC
      rw [h]; exact hC
    · rw [fr_psiS hn d.wnf] at h
      simp only [emb, ↓reduceIte] at hC
      rcases inC_psi_iff.mp hC with h' | ⟨-, -, hC, -⟩
      · have := lev_le_of_lt_gen h'
        simp only [lev, lev_succK] at this
        omega
      · exact emb_inC_fr hn hd b d.psi.2.2 hi hC w h

theorem cmpP_K_succK (n : Nat) : cmpP (.K n) (succK n) = .lt ∧ cmpP (succK n) (.K n) = .gt := by
  constructor <;> (rw [cmpP.eq_def]; simp [succK, lev])

/-- `K_n^+` 未満の主要な添字の像は `A` 未満 -/
theorem emb_head {n : Nat} (hn : 1 ≤ n) {x : Tm} (dx : D x) (hp : isPrincipal x = true)
    (hx : Idx n x) (hlt : Lt x (succK n)) :
    cmpP (emb x n) A1 = .lt ∧ cmpP A1 (emb x n) = .gt := by
  have wx := dx.wnf
  rcases idx_cases hn hp hx with hl | rfl | rfl | ⟨b, rfl, -⟩
  · rw [emb_low wx hl]
    have := Nat.lt_succ_of_le (lev_emb0_le wx)
    exact ⟨cmpP_of_lev_lt this, cmpP_of_lev_gt this⟩
  · simp only [emb, ↓reduceIte]
    exact cmpP_K_succK 1
  · exact absurd hlt (Lt.irrefl _)
  · simp only [emb, ↓reduceIte]
    refine ⟨(lt_principal_iff rfl rfl).mp (lt_psi_om_self _ _), ?_⟩
    rw [show A1 = Tm.Om (.plus (.K 1) .one) from rfl, cmpP_om_psi0 rfl, cmp_self]
    simp

theorem emb_principal {x : Tm} (n : Nat) (h : isPrincipal x = true) :
    isPrincipal (emb x n) = true := by
  cases x <;> simp only [emb] <;> first | exact h | rfl | (split <;> rfl)

/-- `K_n^+` 未満の添字の像は `A` で始まる和より小さい -/
theorem emb_lt_A1 {n : Nat} (hn : 1 ≤ n) {v : Tm} (d : D v) (hi : Idx n v) (h : Lt v (succK n))
    {t : Tm} {l : List Tm} (ht : summands t = A1 :: l) : Lt (emb v n) t ∧ ¬ Lt t (emb v n) := by
  unfold Lt
  rw [cmp_eq, cmp_eq t, ht]
  have fin : ∀ x xs, cmpP x A1 = .lt ∧ cmpP A1 x = .gt →
      cmpList (x :: xs) (A1 :: l) = .lt ∧ ¬ cmpList (A1 :: l) (x :: xs) = .lt := by
    intro x xs ⟨h1, h2⟩
    rw [cmpList_cons_cons_ne _ _ (by rw [h1]; decide), cmpList_cons_cons_ne _ _ (by rw [h2]; decide),
      h1, h2]
    exact ⟨rfl, by decide⟩
  cases v with
  | zero => exact ⟨cmpList_nil_cons _ _, by simp only [emb, summands]; rw [cmpList_cons_nil]; decide⟩
  | plus a b =>
    have hw := d.wnf
    simp only [emb]
    rw [summands_plus]
    exact fin _ _ (emb_head hn d.plus.1 hw.plus.2.2.1 hi.1
      (lt_transY hw.plus.1 hw (wnf_succK hn) (lt_plus_leftY hw) h))
  | _ =>
    rw [summands_principal (emb_principal n rfl)]
    exact fin _ _ (emb_head hn d rfl hi h)

theorem emb_lt_sh {n : Nat} (hn : 1 ≤ n) {v : Tm} (d : D v) (hi : Idx n v) (h : Lt v (succK n))
    (t : Tm) : Lt (emb v n) (sh t) ∧ ¬ Lt (sh t) (emb v n) :=
  emb_lt_A1 hn d hi h (summands_sh t)

theorem not_sh_lt_emb {n : Nat} (hn : 1 ≤ n) {v : Tm} (d : D v) (hi : Idx n v)
    (h : Le v (succK n)) (t : Tm) : ¬ Lt (sh t) (emb v n) := by
  rcases h with rfl | h
  · have e : emb (succK n) n = A1 := by simp [emb, succK]
    rw [e]
    unfold Lt
    rw [cmp_eq, summands_sh, summands_principal (t := A1) rfl, cmpList_cons_cons_eq _ _ (cmpP_self _),
      cmpList_cons_nil]
    decide
  · exact (emb_lt_sh hn d hi h t).2

/-! ### 同時帰納法 -/

/-- 大きさの和が `N` 未満の範囲での主張 -/
structure OK (N : Nat) : Prop where
  C : ∀ a b, D a → D b → a.size + b.size < N → cmp (emb a 0) (emb b 0) = cmp a b
  I : ∀ a g d, D a → D g → D d → a.size + g.size < N → a.size + d.size < N →
    inC (emb a 0) (sh (emb g 0)) (emb d 0) = inC a g d
  S : ∀ n, 1 ≤ n → ∀ a b, D a → D b → Idx n a → Idx n b → a.size + b.size < N →
    cmp (emb a n) (emb b n) = cmp a b

theorem size_le_of_mem_fr {R x w : Tm} (h : w ∈ fr R x) : w.size ≤ x.size :=
  size_le_of_mem_subs (fr_spec h).1

variable {N : Nat}

/-- 添字の `C(g, d)` への所属（値の引数 `g`） -/
theorem OK.IS (H : OK N) {n : Nat} (hn : 1 ≤ n) {x g d : Tm} (dx : D x) (dg : D g) (dd : D d)
    (hi : Idx n x) (hcap : Le x (succK n)) (hx : Le x g) (hd : lev d ≤ n)
    (h1 : x.size + g.size < N) (h2 : x.size + d.size < N) :
    inC (emb x n) (sh (emb g 0)) (emb d 0) = inC x g d := by
  rw [Bool.eq_iff_iff, idx_inC_iff hn dg.wnf dd.wnf dx.wnf hi hx hd]
  have key : ∀ w, w ∈ fr (.K n) x → inC (emb w 0) (sh (emb g 0)) (emb d 0) = inC w g d := fun w hw =>
    H.I w g d (dx.of_mem_subs (fr_spec hw).1) dg dd (by have := size_le_of_mem_fr hw; omega)
      (by have := size_le_of_mem_fr hw; omega)
  constructor
  · intro h w hw
    rw [← key w hw]
    exact emb_inC_fr hn (lev_emb0_le dd.wnf) x dx hi h w hw
  · intro h
    exact emb_inC_of hn (fun m _ _ => inC_pin m _ _) x dx hi
      (fun v dv hv _ hvx => (emb_lt_sh hn dv hv
        (lt_of_lt_of_leY dv.wnf dx.wnf (wnf_succK hn) hvx hcap) _).1)
      (fun w hw => by rw [key w hw]; exact h w hw)

/-- 節点の像は `K_1^+` 以下の `G` では作れない -/
theorem node_emb_inC {w G d' : Tm} (hw : Node w) (ww : WNF w)
    (hG : ∀ t, ¬ Lt (sh t) G) : inC (emb w 0) G d' = true ↔ Lt (emb w 0) d' := by
  rw [hw.emb ww, inC_psi_iff]
  constructor
  · rintro (h | ⟨-, -, -, h⟩)
    · exact h
    · exact absurd h (hG _)
  · exact Or.inl

theorem lt_congr {a b a' b' : Tm} (h : cmp a b = cmp a' b') : Lt a b ↔ Lt a' b' := by
  unfold Lt; rw [h]

theorem K_lt_node {m : Nat} {X : Tm} (hX : Node X) (wX : WNF X) (h : m < lev X) : Lt (.K m) X :=
  bot_ltY rfl (by simp only [lev]; omega) hX.principal
    (by rcases hX with ⟨n, a, rfl⟩ | ⟨x, p, a, rfl⟩ <;> rfl) wX

/-- 添字の `C(ξ, x)` への所属（`x ∈ M^ξ` の添字 `ξ` 自身が引数） -/
theorem OK.IS' (H : OK N) {x s : Tm} (hx : Node x) (dx : D x) (X : NodeF x) (ds : D s)
    (hi : Idx (lev x) s) (hs : Lt s (ix x)) (h1 : s.size + (ix x).size < N)
    (h2 : s.size + x.size < N) (h3 : x.size + 1 < N) :
    inC (emb s (lev x)) (emb (ix x) (lev x)) (emb x 0) = inC s (ix x) x := by
  have hn := X.lev1
  have h0 : ix x ≠ .zero := by intro e; rw [e] at hs; exact not_lt_zero _ hs
  have hG := not_sh_lt_emb hn X.dξ X.idx X.capξ
  rw [Bool.eq_iff_iff, idx_inC_iff hn X.dξ.wnf X.wX ds.wnf hi (Or.inr hs) (Nat.le_refl _)]
  have key : ∀ w, w ∈ fr (.K (lev x)) s →
      (inC (emb w 0) (emb (ix x) (lev x)) (emb x 0) = true ↔ inC w (ix x) x = true) := by
    intro w hw
    have dw := ds.of_mem_subs (fr_spec hw).1
    rw [node_emb_inC (fr_node hw) dw.wnf hG,
      lt_congr (H.C w x dw dx (by have := size_le_of_mem_fr hw; omega))]
    exact ⟨inC_of_lt_node (fr_node hw), fun h => X.collξ h0 w dw.wnf h (fr_spec hw).2⟩
  constructor
  · intro h w hw
    exact (key w hw).mp (emb_inC_fr hn (lev_emb0_le X.wX) s ds hi h w hw)
  · intro h
    refine emb_inC_of hn (fun m hm hmn => ?_) s ds hi (fun v dv hv hvs hvx => ?_)
      (fun w hw => (key w hw).mpr (h w hw))
    · refine inC_xi_iff.mpr (Or.inl ?_)
      have e : emb (.K m) 0 = pin m := by simp only [emb]; rw [ite_eq_right (by omega)]
      have := H.C (.K m) x (D.K hm) dx (by simp only [Tm.size]; omega)
      rw [e] at this
      exact (lt_congr this).mpr (K_lt_node hx X.wX hmn)
    · exact (lt_congr (H.S _ hn v _ dv X.dξ hv X.idx (by omega))).mpr
        (lt_transY dv.wnf ds.wnf X.dξ.wnf hvx hs)

theorem cmp_eq_of_lt_iff {o o' : Ordering} (h : o = .lt ↔ o' = .lt) (h1 : o ≠ .eq) (h2 : o' ≠ .eq) :
    o = o' := by
  cases o <;> cases o' <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2 |
    exact absurd (h.mp rfl) (by decide) | exact absurd (h.mpr rfl) (by decide)

/-- 節点どうしの比較：像の側も条件 `E` -/
theorem OK.node (H : OK N) {x y : Tm} (hx : Node x) (hy : Node y) (dx : D x) (dy : D y)
    (hN : x.size + y.size ≤ N) : cmpP (emb x 0) (emb y 0) = cmpP x y := by
  by_cases hne : x = y
  · rw [hne, cmpP_self, cmpP_self]
  have X := nodeF hx dx
  have Y := nodeF hy dy
  have wx := X.wX
  have wy := Y.wX
  obtain ⟨sx1, sx2, sx3⟩ := hx.size
  obtain ⟨sy1, sy2, sy3⟩ := hy.size
  have t0x : tg x ≠ .zero := by intro e; have := X.lt_tg; rw [e] at this; exact not_lt_zero _ this
  have t0y : tg y ≠ .zero := by intro e; have := Y.lt_tg; rw [e] at this; exact not_lt_zero _ this
  have lev_le : ∀ {u v : Tm}, NodeF u → NodeF v → Lt u (tg v) → lev u ≤ lev v := fun U V h =>
    (lt_K_iffY U.wX V.lev1).mp (lt_of_lt_of_leY U.wX V.dπ.wnf (WNF.K' V.lev1) h V.tg_le)
  have hlev : Lt y (tg x) → Lt x (tg y) → lev y = lev x := fun h1 h2 =>
    Nat.le_antisymm (lev_le Y X h1) (lev_le X Y h2)
  have cπ : cmp (emb (tg y) 0) (emb (tg x) 0) = cmp (tg y) (tg x) := H.C _ _ Y.dπ X.dπ (by omega)
  have eπ : emb (tg y) 0 = emb (tg x) 0 ↔ tg y = tg x := by
    constructor
    · intro e
      rw [e, cmp_self] at cπ
      exact FWOrder.eq Y.dπ.wnf X.dπ.wnf cπ.symm
    · intro e; rw [e]
  have cab : cmp (sh (emb (ar x) 0)) (sh (emb (ar y) 0)) = cmp (ar x) (ar y) := by
    rw [cmp_sh]; exact H.C _ _ X.da Y.da (by omega)
  have cba : cmp (sh (emb (ar y) 0)) (sh (emb (ar x) 0)) = cmp (ar y) (ar x) := by
    rw [cmp_sh]; exact H.C _ _ Y.da X.da (by omega)
  have hne' : emb x 0 ≠ emb y 0 := by
    rw [hx.emb wx, hy.emb wy]
    intro e
    injection e with e1 e2 e3
    have ea : ar x = ar y := by
      rw [e3, cmp_self] at cab
      exact FWOrder.eq X.da.wnf Y.da.wnf cab.symm
    have et := eπ.mp e2.symm
    have el := hlev (by rw [← et]; exact Y.lt_tg) (by rw [et]; exact X.lt_tg)
    rw [el] at e1
    have := H.S _ X.lev1 (ix x) (ix y) X.dξ Y.dξ X.idx (by rw [← el]; exact Y.idx) (by omega)
    rw [e1, cmp_self] at this
    exact hne (node_ext hx hy wx wy et (FWOrder.eq X.dξ.wnf Y.dξ.wnf this.symm) ea)
  have hlt : Lt (emb x 0) (emb y 0) ↔ Lt x y := by
    rw [lt_iff_E hx hy X.toNd Y.toNd hne]
    have h := lt_psi_psiY (ξ := emb (ix x) (lev x)) (π := emb (tg x) 0) (a := sh (emb (ar x) 0))
      (σ := emb (ix y) (lev y)) (κ := emb (tg y) 0) (b := sh (emb (ar y) 0))
      (by rw [lev_emb0 X.dπ.wnf t0x, lev_emb0 Y.dπ.wnf t0y])
      (by rw [← hx.emb wx, ← hy.emb wy]; exact hne')
    rw [← hx.emb wx, ← hy.emb wy] at h
    rw [h, E, lt_congr (H.C y (tg x) dy X.dπ (by omega)), lt_congr (H.C x (tg y) dx Y.dπ (by omega))]
    refine or_congr Iff.rfl (and_congr_right fun h1 => and_congr_right fun h2 => ?_)
    have el := hlev h1 h2
    have iy : Idx (lev x) (ix y) := by rw [← el]; exact Y.idx
    have cy : Le (ix y) (succK (lev x)) := by rw [← el]; exact Y.capξ
    have q3 := inC_sh (emb (ar x) 0) (sh (emb (ar y) 0)) (emb y 0)
    rw [H.I _ _ _ X.da Y.da dy (by omega) (by omega)] at q3
    have q5 := inC_sh (emb (ar y) 0) (sh (emb (ar x) 0)) (emb x 0)
    rw [H.I _ _ _ Y.da X.da dx (by omega) (by omega)] at q5
    have q4 := H.I (tg x) (ar y) y X.dπ Y.da dy (by omega) (by omega)
    have q6 := H.I (tg y) (ar x) x Y.dπ X.da dx (by omega) (by omega)
    have q7 : Le (ix x) (ar y) → inC (emb (ix x) (lev x)) (sh (emb (ar y) 0)) (emb y 0) =
        inC (ix x) (ar y) y := fun h =>
      H.IS X.lev1 X.dξ Y.da dy X.idx X.capξ h (Nat.le_of_eq el) (by omega) (by omega)
    have q8 : Le (ix y) (ar x) → inC (emb (ix y) (lev x)) (sh (emb (ar x) 0)) (emb x 0) =
        inC (ix y) (ar x) x := fun h =>
      H.IS X.lev1 Y.dξ X.da dx iy cy h (Nat.le_refl _) (by omega) (by omega)
    rw [el, lt_congr cab, q3, q4, cba, q5, q6, cab, eπ,
      lt_congr (H.S _ X.lev1 _ _ X.dξ Y.dξ X.idx iy (by omega)),
      lt_congr (H.S _ X.lev1 _ _ Y.dξ X.dξ iy X.idx (by omega))]
    have wa := X.da.wnf
    have wb := Y.da.wnf
    refine or_congr (and_congr_right fun h => ?_) (or_congr (and_congr_right fun h => ?_)
      (or_congr (and_congr_right fun h => and_congr_right fun _ => and_congr_right fun _ => ?_)
        (and_congr_right fun h => ?_)))
    · rw [q7 (le_transY X.dξ.wnf wa wb X.le (Or.inr h))]
    · rw [q8 (le_transY Y.dξ.wnf wb wa Y.le (le_of_ne_gtY wb wa h))]
    · rw [q7 (by rw [← FWOrder.eq wa wb h]; exact X.le)]
    · rw [H.IS' hx dx X Y.dξ iy h (by omega) (by omega) (by have := (ar y).size_pos; omega)]
  have e1 : cmpP x y ≠ .eq := fun e =>
    hne (eq_of_cmpP_eqY wx wy hx.principal hy.principal e)
  have e2 : cmpP (emb x 0) (emb y 0) ≠ .eq := by
    intro e
    rw [hx.emb wx, hy.emb wy, cmpP_psi_psi (by
      rw [lev_emb0 X.dπ.wnf t0x, lev_emb0 Y.dπ.wnf t0y])] at e
    apply hne'
    rw [hx.emb wx, hy.emb wy]
    exact cmpPsi_eq e
  rw [lt_principal_iff (emb_principal 0 hx.principal) (emb_principal 0 hy.principal),
    lt_principal_iff hx.principal hy.principal] at hlt
  exact cmp_eq_of_lt_iff hlt e2 e1

end CompactOCF.W
