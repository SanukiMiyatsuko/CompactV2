import CompactV2.Mahlo.Lvl

/-! # 逆向きの写像のための、`cut` 未満の節点の補題

添字 `1` の節点（`R`）は、階 `j` ごとに一列に並ぶ（目標はどれも `can j` とみなせる）。 -/

namespace CompactOCF.Bk

open Tm W
open FS (inC_of_lt inC_le wnf_fr mem_fr_self mem_fr_node par)

variable {a b c d f g g' h l r t u v w x y z : Tm} {i j k n : Nat}

theorem lvl_etg (h : D w) (hP : P w) : lvl (etg w) = lvl w := by
  cases hk : h.kd hP.node with
  | o c a => simp [etg, isOm, lvl, X3, ix, ones]
  | c π a h1 h2 =>
    have hX : π ≠ X3 := by rintro rfl; cases h2
    simp [etg, h2, lvl, hX, ones]
  | i ξ π a h0 h1 h2 =>
    obtain ⟨_, _, e⟩ := hP; cases e
    have : isOm π = false := by obtain ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ := h1 <;> rfl
    simp [etg, h2, this, lvl, ones]
  | x ξ k h0 =>
    obtain ⟨_, _, e⟩ := hP; cases e
    simp [etg, isOm, lvl, X3, ix, ones]
  | m1 => obtain ⟨_, _, e⟩ := hP; cases e
  | m2 => obtain ⟨_, _, e⟩ := hP; cases e

/-- 添字 `1` の節点 -/
def R (r : Tm) : Prop := Node r ∧ ix r = .one

theorem R.not_P (h : R r) : ¬ P r := fun k => by have := h.2; rw [k.ix] at this; cases this

/-- 節点は `P`・`R`・`can` のどれか -/
theorem node_cases (h : D w) (hn : Node w) : P w ∨ R w ∨ ∃ j, w = can (j + 1) ∧ lvl w = j + 2 := by
  cases hk : h.kd hn with
  | o c a => exact .inl ⟨_, _, rfl⟩
  | c π a _ _ => exact .inl ⟨_, _, rfl⟩
  | i ξ π a h0 h1 h2 =>
    obtain rfl | rfl := h0
    · exact .inl ⟨_, _, rfl⟩
    · exact .inr (.inl ⟨hn, rfl⟩)
  | x ξ j h0 =>
    obtain rfl | rfl | rfl := h0
    · exact .inl ⟨_, _, rfl⟩
    · exact .inr (.inl ⟨hn, rfl⟩)
    · exact .inr (.inr (can_of h hn rfl))
  | m1 => exact .inr (.inl ⟨hn, rfl⟩)
  | m2 => exact .inr (.inr (can_of h hn rfl))

theorem can_args (h : inC (can (j + 1)) g z = true) (hz : ¬ Lt (can (j + 1)) z) (wg : WNF g) (wg' : WNF g') (hg : Lt g g') :
    Lt (ones (j + 2)) g' ∧ Lt (ones 2) g' := by
  cases j with
  | zero =>
    have h := ((inC_xi_iff.1 h).resolve_left hz).2
    have : Lt (ones 2) g' := lt_of_le_of_ltY (.ones 2) wg wg' (succT_leY (.ones 1) wg h) hg
    exact ⟨this, this⟩
  | succ j =>
    have h := ((inC_psi_iff.1 h).resolve_left hz).2.2.2
    have h1 := lt_transY (.ones _) wg wg' h hg
    exact ⟨h1, lt_transY (.ones 2) (.ones _) wg' (lt_ones (by omega)) h1⟩

/-- `R` の目標 -/
theorem R_tg (h : D r) (hr : R r) : ((∃ j, tg r = can (j + 1) ∧ lvl r = j + 1) ∨ (∃ k, tg r = X3 ∧ ar r = ones (k + 3) ∧ lvl r = k + 2)) ∨
    r = .Xi 1 .one := by
  cases hk : h.kd hr.1 with
  | o c a => cases hr.2
  | c π a _ _ => cases hr.2
  | i ξ π a h0 h1 h2 =>
    have e : ξ = .one := hr.2
    subst e
    have hX : π ≠ X3 := by rintro rfl; exact ne_ones (i := 2) (k := 1) (by omega) h2
    obtain ⟨m, h3, h4⟩ := can_of ⟨(nd hr.1 h.w).wπ, h.o.2.2.resolve_right fun h => hX h.1⟩ h1 h2
    exact .inl (.inl ⟨m, h3, by
      have h4 : lvl π = m + 2 := h4
      simp [lvl, hX, h2, h4]⟩)
  | x ξ k h0 =>
    have e : ξ = .one := hr.2
    subst e
    exact .inl (.inr ⟨k, rfl, rfl, by simp [lvl, summands_ones, show (Tm.one : Tm) ≠ two from ne_ones (i := 0) (k := 1) (by omega)]⟩)
  | m1 => exact .inr rfl
  | m2 => cases hr.2

/-- `R` は、引数が入って小さければ `C` に入る -/
theorem R_in (h : D r) (hr : R r) (wg : WNF g) (h1 : inC (ar r) g z = true) (h2 : Lt (ar r) g) : inC r g z = true := by
  have N := nd hr.1 h.w
  refine (hr.1.inC _ _).2 (.inr ⟨?_, by rw [hr.2]; exact inC_one _ _, h1, h2⟩)
  obtain (⟨j, h3, _⟩ | ⟨k, h3, h4, _⟩) | rfl := R_tg h hr
  · rw [h3]
    have := can_args (h3 ▸ N.Cπ) (h3 ▸ Lt.asymmY h.w N.wπ N.lt_tg) N.wa wg h2
    exact can_in this.1 this.2 wg
  · rw [h3]; rw [h4] at h2
    exact inC_X3 (lt_transY (.ones _) (.ones _) wg (lt_ones (by omega)) h2)
  · exact inC_K _ _ _

theorem R_le (h : D r) (hr : R r) : Le (can (lvl r)) (tg r) := by
  obtain (⟨j, h3, h4⟩ | ⟨k, h3, _, h4⟩) | rfl := R_tg h hr
  · rw [h3, h4]; exact .inl rfl
  · rw [h3, h4]; exact .inr (D.can (j := k + 2)).lt_X3
  · exact .inr (nd (.inl ⟨_, _, rfl⟩) (D.can (j := 1)).w).lt_tg

theorem R.pos (h : D r) (hr : R r) : 1 ≤ lvl r := (lv h hr.1.ne_zero).pos

theorem R_coll (h : D r) (hr : R r) (wz : WNF z) (h1 : inC z (ar r) r = true) (h2 : Lt z (can (lvl r))) : Lt z r :=
  have N := nd hr.1 h.w
  N.coll _ wz h1 (lt_of_lt_of_leY wz D.can.w N.wπ h2 (R_le h hr))

theorem R_inj (hx : D x) (hy : D y) (rx : R x) (ry : R y) (hl : lvl x = lvl y) (ha : ar x = ar y) : x = y := by
  have X := nd rx.1 hx.w
  have Y := nd ry.1 hy.w
  have mix : ∀ {x y : Tm} {j k}, D x → R x → tg x = can (j + 1) → lvl x = j + 1 → ar y = ones (k + 3) → lvl y = k + 2 → lvl x = lvl y → ar x = ar y → False := by
    intro x y j k hx rx h1 h2 h3 h4 hl ha
    have X := nd rx.1 hx.w
    have e : j = k + 1 := by omega
    subst e
    have := ((inC_psi_iff.1 (h1 ▸ X.Cπ)).resolve_left (show ¬ Lt (can (k + 2)) x from h1 ▸ Lt.asymmY hx.w X.wπ X.lt_tg)).2.2.2
    rw [ha, h3] at this
    exact Lt.irrefl _ this
  have low : ∀ {x j}, D x → R x → tg x = can (j + 1) → lvl x = j + 1 → lvl x = 1 → ar x = .one → False := by
    intro x j hx rx h1 h2 h3 h4
    have X := nd rx.1 hx.w
    have e : j = 0 := by omega
    subst e
    have := ((inC_xi_iff.1 (h1 ▸ X.Cπ)).resolve_left (show ¬ Lt (can 1) x from h1 ▸ Lt.asymmY hx.w X.wπ X.lt_tg)).2
    rw [h4] at this
    exact Lt.asymmY (.ones 1) .one this (lt_ones (m := 0) (n := 1) (by omega))
  have hi : ix x = ix y := by rw [rx.2, ry.2]
  obtain (⟨j, h1, h2⟩ | ⟨j, h1, h2, h3⟩) | rfl := R_tg hx rx <;> obtain (⟨k, h4, h5⟩ | ⟨k, h4, h5, h6⟩) | rfl := R_tg hy ry
  · exact node_ext rx.1 ry.1 hx.w hy.w (by rw [h1, h4, show j = k by omega]) hi ha
  · exact (mix hx rx h1 h2 h5 h6 hl ha).elim
  · exact (low hx rx h1 h2 (hl.trans (by simp [lvl])) ha).elim
  · exact (mix hy ry h4 h5 h2 h3 hl.symm ha.symm).elim
  · exact node_ext rx.1 ry.1 hx.w hy.w (by rw [h1, h4]) hi ha
  · have : lvl (.Xi 1 .one) = 1 := by simp [lvl]
    exfalso; omega
  · exact (low hy ry h4 h5 (hl.symm.trans (by simp [lvl])) ha.symm).elim
  · have : lvl (.Xi 1 .one) = 1 := by simp [lvl]
    exfalso; omega
  · rfl

/-- `can` は `ω` 以上の段の `C` に入る -/
theorem A_in (h : Le w0 g) (wg : WNF g) : inC (can (j + 1)) g z = true :=
  can_in (lt_of_lt_of_leY (.ones _) .w0 wg (ones_lt_w0 _) h) (lt_of_lt_of_leY (.ones _) .w0 wg (ones_lt_w0 _) h) wg

/-- 実質の目標も `C` に入る -/
theorem etg_mem (h : D w) (hP : P w) (hz : ¬ Lt w z) (hC : inC w g z = true) : inC (etg w) g z = true := by
  obtain ⟨h1, h2, h3, h4⟩ := ((hP.node.inC _ _).1 hC).resolve_left hz
  obtain ⟨e, _⟩ | ⟨e, _⟩ := etg_spec h hP
  · rw [e]; exact h1
  · rw [e]; exact inC_psi_iff.2 (.inr ⟨h1, inC_one _ _, h3, h4⟩)

/-- `C(g, x)` に入る `x` 以上 `etg x` 未満の節点があれば、`etg x` も `C(g, x)` に入る -/
theorem etg_of_mem (hx : D x) (Px : P x) : ∀ {l}, D l → Node l → ¬ Lt l x → Lt l (etg x) → inC l g x = true → inC (etg x) g x = true := by
  intro l
  induction l using size_induction with
  | h l ih =>
  intro hl nl h1 h2 hC
  have T := et hx Px
  obtain e | h3 := le_of_not_ltY hl.w hx.w h1
  · subst e; exact etg_mem hx Px (Lt.irrefl _) hC
  · obtain h4 | ⟨w, h4, h5⟩ | ⟨h4, h5, _⟩ := FL' hx Px hl nl h3
    · exact (not_lt_of_leY T.d.w hl.w h4 h2).elim
    · have hw := hl.leaf h4
      have hs := (fr_spec h4).2
      have L := nd nl hl.w
      have ⟨k2, k3, k4, _⟩ := ((nl.inC _ _).1 hC).resolve_left h1
      refine ih w (FS.size_leaf nl h4) hw (fr_node h4) h5 (lt_transY hw.w hl.w T.d.w hs h2) ?_
      have key : ∀ {p}, WNF p → inC p g x = true → w ∈ fr l p → inC w g x = true := fun wp hp h =>
        fr_of_inC _ (fun v hv k1 k2 => k1 (lt_of_lt_of_leY (wp.of_mem_subs hv) hx.w hl.w k2 (.inr h3))) hp _ h
      obtain h | h | h := (mem_fr_node nl (Lt.irrefl _)).1 h4
      · exact key L.wξ k3 h
      · exact key L.wπ k2 h
      · exact key L.wa k4 h
    · rw [h5]; exact etg_mem hl h4 h1 hC

/-- `R` の中に見える節点は、引数の中に見える -/
theorem R_fr (h : D r) (hr : R r) (hl : l ∈ fr r r) : l ∈ fr r (ar r) := by
  have N := nd hr.1 h.w
  have hX : fr r X3 = [] := by
    rw [X3, fr, ite_eq_right (show ¬ Lt (.Xi 1 (ones 2)) r from Lt.asymmY h.w .X3 h.lt_X3)]; simp [fr, ones]
  obtain h1 | h1 | h1 := (mem_fr_node hr.1 (Lt.irrefl _)).1 hl
  · rw [hr.2] at h1; cases h1
  · obtain (⟨j, h3, _⟩ | ⟨k, h3, _⟩) | rfl := R_tg h hr
    · rw [h3] at h1
      have hn : ¬ Lt (can (j + 1)) r := h3 ▸ Lt.asymmY h.w N.wπ N.lt_tg
      cases j with
      | zero => rw [can, fr, ite_eq_right (show ¬ Lt (.Xi 1 two) r from hn)] at h1; simp [fr, ones] at h1
      | succ j =>
        rw [can, fr, ite_eq_right (show ¬ Lt (.Psi two X3 (ones (j + 3))) r from hn), hX] at h1
        simp only [List.append_nil, List.mem_append] at h1
        have fo : ∀ k, fr r (ones k) = [] := by
          intro k; induction k with
          | zero => rfl
          | succ k ih => rw [ones, fr, ih]; rfl
        rw [fo, fo] at h1; simp at h1
    · rw [h3, hX] at h1; cases h1
    · cases h1
  · exact h1

/-- 比較 `x < y`（`P` と `R`）が目標によらないときは、`y` の引数が `C(·, x)` に入らない -/
theorem not_mem_of_lt (hx : D x) (Px : P x) (hy : D y) (Ry : R y) (h : Lt x y) (h1 : Lt y (etg x)) (hl : lvl x = lvl y) :
    inC (ar y) (ar y) x = false := by
  cases hC : inC (ar y) (ar y) x with
  | false => rfl
  | true =>
  exfalso
  have T := et hx Px
  have N := nd Ry.1 hy.w
  obtain h4 | ⟨w, h4, h5⟩ | ⟨h4, _⟩ := FL' hx Px hy Ry.1 h
  · exact not_lt_of_leY T.d.w hy.w h4 h1
  · have hw := hy.leaf h4
    have h6 : inC w (ar y) x = true := fr_of_inC _ (fun v hv k1 k2 => k1 (lt_of_lt_of_leY (N.wa.of_mem_subs hv) hx.w hy.w k2 (.inr h))) hC _ (R_fr hy Ry h4)
    have h7 := etg_of_mem hx Px hw (fr_node h4) h5 (lt_transY hw.w hy.w T.d.w (fr_spec h4).2 h1) h6
    have h8 := inC_le T.d.w N.wa N.wa hx.w hy.w h7 (.inl rfl) (.inr h)
    refine Lt.asymmY T.d.w hy.w (R_coll hy Ry T.d.w h8 ?_) h1
    rw [← hl, ← lvl_etg hx Px]
    exact (lv T.d (by obtain ⟨_, e⟩ | ⟨e, _⟩ := T.reg; · rw [e]; intro e; cases e
                      · exact e.ne_zero)).lt
  · exact Ry.not_P h4

end CompactOCF.Bk
