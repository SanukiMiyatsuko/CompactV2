import CompactV2.Mahlo.Geo

/-! # `cut` 未満の標準形はすべて `Ok`（`ok_of_lt_cut`） -/

namespace CompactOCF.Bk

open Tm W
open FS (Fam_iff inC_of_lt)

variable {a b c d f g h l r t u v w x y z : Tm} {i j k n : Nat}

theorem w0_in (h : g ≠ .zero) (d : Tm) : inC w0 g d = true := inC_w0 h

theorem lam_ne : lam ≠ .zero := by intro e; cases e

/-- `C(lam, cut)` に入る節点の部品 -/
theorem lam_parts (hn : Node w) (ww : WNF w) (h : inC w lam cut = true) :
    inC (tg w) lam cut = true ∧ inC (ix w) lam cut = true ∧ inC (ar w) lam cut = true ∧ Lt (ar w) lam := by
  obtain h1 | h1 := (hn.inC _ _).1 h
  · have N := nd hn ww
    have hO : Lt cut (tg w) := lt_of_lt_of_leY WNF.cut .om_one N.wπ cut_countable (le_of_not_ltY N.wπ .om_one (FS.tg_unc hn ww))
    rcases (lt_iff_E hn (.psi _ _ _) N (nd (.psi _ _ _) WNF.cut) (fun e => Lt.irrefl _ (e ▸ h1))).1 h1 with k | ⟨_, _, k | k | k | k⟩
    · exact (k hO).elim
    · exact ⟨k.2.2.2, k.2.2.1, k.2.1, k.1⟩
    · refine (k.2 ⟨?_, inC_zero _ _, by show inC (.Om .one) _ _ = true; rw [inC_om, inC_one]⟩).elim
      have hl : Le lam (ar w) := le_of_ne_gtY .lam N.wa k.1
      have h2 : Lt (ones 2) (ar w) := lt_of_lt_of_leY (.ones 2) .lam N.wa (ones_lt_lam 2) hl
      exact inC_psi_iff.2 (.inr ⟨inC_X3 h2, inC_zero _ _, inC_w0 (by intro e; rw [e] at h2; exact not_lt_zero _ h2),
        lt_of_lt_of_leY .w0 .lam N.wa w0_lt_lam hl⟩)
    · exact (not_lt_zero _ k.2.2.1).elim
    · have := k.2; change inC .zero _ _ = false at this; rw [inC_zero] at this; cases this
  · exact h1

theorem lt_three (hx : WNF x) (h : Lt x (ones 2)) : x = .zero ∨ x = .one ∨ x = two := by
  by_cases h1 : Lt x two
  · exact (lt_two hx h1).imp id .inl
  · rcases le_of_not_ltY hx (.ones 1) h1 with e | e
    · exact .inr (.inr e.symm)
    · have : Le (succT two) x := succT_leY (.ones 1) hx e
      exact absurd h (not_lt_of_leY (.ones 2) hx this)

/-- `Ok` な正則項への崩壊の添字 -/
theorem ix_ok (h : WNF (.Psi x r a)) (ho : Ok r) : x = .zero ∨ x = .one := by
  have hP := h.psi
  have hm := hP.mlt
  obtain ⟨c, rfl, _⟩ | ⟨m, q, rfl⟩ | ⟨ζ, κ, b, rfl, hz⟩ := hP.tgt
  · exact .inl (lt_oneY hP.xiF hm)
  · obtain ⟨_, rfl | rfl⟩ := ho
    · exact .inl (lt_oneY hP.xiF hm)
    · exact lt_two hP.xiF hm
  · obtain ⟨rfl | rfl | rfl, _⟩ := ho
    · exact absurd rfl hz
    · exact .inl (lt_oneY hP.xiF hm)
    · exact lt_two hP.xiF hm

theorem ones_inj_lt (h : Lt (ones i) (ones k)) : i < k := by
  refine Nat.lt_of_not_le fun h1 => ?_
  rcases Nat.lt_or_eq_of_le h1 with h1 | h1
  · exact Lt.asymmY (.ones _) (.ones _) h (lt_ones h1)
  · rw [h1] at h; exact Lt.irrefl _ h

theorem ok_lam : ∀ {t}, WNF t → inC t lam cut = true → Lt t lam → Ok t := by
  intro t
  induction t using size_induction with
  | h t ih =>
  intro wt hC hl
  have wlam := WNF.lam
  have L := nd (.psi .zero X3 w0) wlam
  cases t with
  | zero => trivial
  | one => trivial
  | K n =>
    have := lt_transY wt wlam .X3 hl L.lt_tg
    have := lev_le_of_lt_gen this
    have := wt.k
    simp only [lev, X3] at *; exfalso; omega
  | plus a b =>
    rw [inC_plus, Bool.and_eq_true] at hC
    exact ⟨ih a (by simp only [Tm.size]; omega) wt.plus.1 hC.1 ((lt_plus_prin_iffY wt rfl).1 hl),
      ih b (by simp only [Tm.size]; omega) wt.plus.2.1 hC.2 (lt_transY wt.plus.2.1 wt wlam (lt_plus_rightY wt) hl)⟩
  | Om c =>
    rw [inC_om] at hC
    exact ih c (by simp only [Tm.size]; omega) wt.om.1 hC (lt_transY wt.om.1 wt wlam wt.om.2.2 hl)
  | Xi n a =>
    have N := nd (.inl ⟨n, a, rfl⟩) wt
    have h1 : Lt lam (.K n) := lt_transY wlam .X3 N.wπ L.lt_tg (lt_of_lt_of_leY .X3 (.K' (Nat.le_refl 1)) N.wπ
      (nd (.inl ⟨_, _, rfl⟩) WNF.X3).lt_tg (by
        rcases Nat.lt_or_eq_of_le wt.xi.1 with h | h
        · exact .inr (lt_of_lev_lt' (by simp only [lev]; omega))
        · rw [← h]; exact .inl rfl))
    rcases (lt_iff_E (.inl ⟨n, a, rfl⟩) (.psi _ _ _) N L (fun e => by cases e)).1 hl with k | ⟨_, h2, k | k | k | k⟩
    · exact (k h1).elim
    · have hn : n = 1 := by
        have := lev_le_of_lt_gen h2
        have := wt.xi.1
        simp only [lev, tg, lam, X3] at *; omega
      subst hn
      obtain e | ⟨m, rfl⟩ := fin_of_lt wt.xi.2.1 k.1
      · exact (wt.xi.2.2.1 e).elim
      · refine ⟨rfl, ?_⟩
        have hm : m < 2 := by
          refine Nat.lt_of_not_le fun hm => ?_
          rcases Nat.lt_or_eq_of_le hm with hm | hm
          · refine Lt.asymmY wt .X3 h2 ((lt_iff_E (.inl ⟨_, _, rfl⟩) (.inl ⟨_, _, rfl⟩) (nd (.inl ⟨_, _, rfl⟩) .X3) N (fun e => by
              injection e with _ e; exact ne_ones (by omega) e)).2 (.inr ⟨N.lt_tg, (nd (.inl ⟨_, _, rfl⟩) .X3).lt_tg,
                .inl ⟨lt_ones hm, inC_ones _ _ _, inC_ones _ _ _, inC_K _ _ _⟩⟩))
          · subst hm; exact Lt.irrefl _ h2
        rcases m with _ | _ | m
        · exact .inl rfl
        · exact .inr rfl
        · exfalso; omega
    · have h3 : Le w0 a := le_of_ne_gtY .w0 N.wa k.1
      have h4 := lt_of_lt_of_leY (.ones 2) .w0 N.wa (ones_lt_w0 2) h3
      exact (k.2 ⟨inC_w0 (by intro e; rw [e] at h4; exact not_lt_zero _ h4), inC_zero _ _, inC_X3 h4⟩).elim
    · exact (not_lt_zero _ k.2.2.1).elim
    · have := k.2; change inC .zero _ _ = false at this; rw [inC_zero] at this; cases this
  | Psi ξ π a =>
    have nw : Node (.Psi ξ π a) := .psi _ _ _
    have N := nd nw wt
    obtain ⟨p1, p2, p3, p4⟩ := lam_parts nw wt hC
    have oa : Ok a := ih a (by simp only [Tm.size]; omega) N.wa p3 p4
    rcases triY N.wπ wlam with h1 | h1 | h1
    · have oπ : Ok π := ih π (by simp only [Tm.size]; omega) N.wπ p1 h1
      exact ⟨(ix_ok wt oπ).imp id .inl, oa, .inl oπ⟩
    · change π = lam at h1
      subst h1
      obtain ⟨c, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h, h0⟩ := wt.psi.tgt
      · cases h
      · cases h
      · cases h; exact (h0 rfl).elim
    · rcases FS.FL (.psi _ _ _) wlam nw wt hl with k | ⟨q, h2, h3⟩ | k
      · exact (not_lt_of_leY N.wπ wlam k h1).elim
      · have e : q = w0 := by
          have := (FS.mem_fr_node (.psi _ _ _) (Lt.irrefl _)).1 h2
          have x3 : ¬ Lt X3 lam := Lt.asymmY wlam .X3 L.lt_tg
          rcases this with h | h | h
          · cases h
          · change q ∈ fr lam (.Xi 1 (ones 2)) at h
            rw [fr, ite_eq_right (show ¬ Lt (.Xi 1 (ones 2)) lam from x3)] at h; simp [fr, ones] at h
          · change q ∈ fr lam (.Psi .zero (.Om .one) .zero) at h
            rw [fr, ite_eq_left (show Lt (.Psi .zero (.Om .one) .zero) lam from w0_lt_lam), List.mem_singleton] at h
            exact h
        subst e
        rcases le_of_not_ltY .w0 wt h3 with e | e
        · injection e with _ e
          change Lt lam π at h1
          rw [e] at h1
          exact (Lt.asymmY wlam .om_one h1 ((lt_om_OFG ofLam).2 (ones_lt_lam 0))).elim
        · obtain e | ⟨m, e⟩ := fin_of_lt wt e
          · cases e
          · cases m <;> cases e
      · obtain ⟨e, k⟩ | k := (Fam_iff (.psi _ _ _)).1 k
        · change π = X3 at e
          subst e
          have h5 : Lt a w0 := k.resolve_right fun k => not_lt_zero _ k.2
          have h6 : Lt (ones 2) a := (((Node.inC (.inl ⟨1, ones 2, rfl⟩) _ _).1 N.Cπ).resolve_left (Lt.asymmY wt .X3 N.lt_tg)).2.2.2
          obtain e | ⟨m, rfl⟩ := fin_of_lt N.wa h5
          · subst e; exact (not_lt_zero _ h6).elim
          · have hm := ones_inj_lt h6
            exact ⟨lt_three wt.psi.xiF wt.psi.mlt, ok_ones _, .inr ⟨rfl, m - 3, by rw [Nat.sub_add_cancel (by omega)]⟩⟩
        · exact (tg_ne_K wt 1 k.1).elim

/-- `cut` 未満の標準形は `Ok` -/
theorem ok_of_lt_cut (h : WNF t) (hl : Lt t cut) : D t :=
  ⟨h, ok_lam h (inC_of_lt .cut h hl) (lt_transY h .cut .lam hl (lt_transY .cut .om_one .lam cut_countable
    ((lt_om_OFG ofLam).2 (ones_lt_lam 0))))⟩

end CompactOCF.Bk
