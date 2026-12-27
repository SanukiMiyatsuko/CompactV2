import CompactV2.Mahlo.Sum

/-! MahloV2 の項の `Ω_{t+1}`（`F`）と、先頭の `1` を落とす操作 `-1 + t`（`tau`）。 -/

namespace MahloOCF.V

open Tm

variable {a b c d g r s t u v x y X G B δ : Tm} {j k m n : Nat}

/-- `Ω_{t+1}` -/
def F (t : Tm) : Tm := .Om (succT t)

theorem wnf_F (h : WNF t) : WNF (F t) := .om_succT h

theorem F_lt (hs : WNF s) (ht : WNF t) (h : Lt s t) : Lt (F s) (F t) :=
  lt_om_iffG.2 (lt_of_le_of_ltY (succT_WNF hs) ht (succT_WNF ht) (succT_leY hs ht h) (lt_succT t))

theorem F_le (hs : WNF s) (ht : WNF t) (h : Le s t) : Le (F s) (F t) := h.imp (congrArg F) (F_lt hs ht)

theorem F_lt_iff (hs : WNF s) (ht : WNF t) : Lt (F s) (F t) ↔ Lt s t := by
  refine ⟨fun k => ?_, F_lt hs ht⟩
  rcases triY hs ht with e | e | e
  · exact e
  · rw [e] at k; exact absurd k (Lt.irrefl _)
  · exact absurd k (Lt.asymmY (wnf_F ht) (wnf_F hs) (F_lt ht hs e))

theorem inC_F (h : g ≠ .zero) : inC (F t) g d = inC t g d := by rw [F, inC_om, inC_succT h]

theorem F_ne (h : s ≠ t) (hs : WNF s) (ht : WNF t) : F s ≠ F t := fun e => by
  rcases triY hs ht with k | k | k
  · have := F_lt hs ht k; rw [e] at this; exact Lt.irrefl _ this
  · exact h k
  · have := F_lt ht hs k; rw [e] at this; exact Lt.irrefl _ this

/-- `-1 + t` -/
def tau : Tm → Tm
  | .plus a b => if a = one then b else .plus a b
  | t => if t = one then .zero else t

theorem tau_one : tau one = .zero := by show (if _ then _ else _) = _; exact ite_eq_left rfl
theorem tau_plus : tau (.plus one b) = b := ite_eq_left rfl

/-- 先頭の加数が `1` でなければ変わらない -/
theorem tau_id (h : hd x ≠ one) : tau x = x := by
  cases x <;> first | rfl | exact ite_eq_right h

theorem tau_cases (h : WNF x) (h0 : x ≠ .zero) : (tau x = x ∧ Lt one (hd x)) ∨ (x = one) ∨ ∃ b, x = .plus one b := by
  by_cases k : hd x = one
  · refine .inr ?_
    cases x with
    | plus a b => exact .inr ⟨b, by rw [show a = one from k]⟩
    | _ => exact .inl k
  · refine .inl ⟨tau_id k, ?_⟩
    rcases one_leY (wnf_hd h) (by cases x <;> first | exact h0 | exact prin_ne h.plus.2.2.1) with e | e
    · exact absurd e.symm k
    · exact e

theorem wnf_tau (h : WNF x) : WNF (tau x) := by
  by_cases h0 : x = .zero
  · subst h0; exact h
  · obtain ⟨e, _⟩ | rfl | ⟨b, rfl⟩ := tau_cases h h0
    · rw [e]; exact h
    · rw [tau_one]; exact .zero
    · rw [tau_plus]; exact h.plus.2.1

theorem hd_le (h : WNF x) : Le (hd x) x := by
  cases x <;> first | exact .inl rfl | exact .inr (lt_plus_leftY h)

theorem tau_lt (hx : WNF x) (hy : WNF y) (h0 : x ≠ .zero) (h : Lt x y) : Lt (tau x) (tau y) := by
  have y0 : y ≠ .zero := by rintro rfl; exact not_lt_zero _ h
  have big {z} (hz : WNF z) (k : Lt one (hd z)) : Lt one z := lt_of_lt_of_leY .one (wnf_hd hz) hz k (hd_le hz)
  obtain ⟨e, k⟩ | rfl | ⟨b, rfl⟩ := tau_cases hx h0 <;> obtain ⟨e', k'⟩ | rfl | ⟨b', rfl⟩ := tau_cases hy y0
  · rw [e, e']; exact h
  · exact absurd h (Lt.asymmY .one hx (big hx k))
  · refine absurd h (Lt.asymmY hy hx ?_)
    have := (lt_plus_prin_iffY (y := hd x) hy (by cases x <;> first | rfl | exact absurd rfl h0 | exact hx.plus.2.2.1)).2 k
    exact lt_of_lt_of_leY hy (wnf_hd hx) hx this (hd_le hx)
  · rw [e', tau_one]; exact zero_lt y0
  · exact absurd h (Lt.irrefl _)
  · rw [tau_one, tau_plus]; exact zero_lt hy.plus.2.2.2
  · rw [tau_plus, e']; exact transY hx.plus.2.1 hx hy (lt_plus_rightY hx) h
  · exact absurd h (Lt.asymmY .one hx (lt_plus_leftY hx))
  · rw [tau_plus, tau_plus]; exact lt_plus_plus_same.1 h

theorem tau_le (hx : WNF x) (hy : WNF y) (h0 : x ≠ .zero) (h : Le x y) : Le (tau x) (tau y) := h.imp (congrArg tau) (tau_lt hx hy h0)

theorem inC_tau (hg : g ≠ .zero) (hx : WNF x) : inC (tau x) g d = inC x g d := by
  by_cases h0 : x = .zero
  · subst h0; rfl
  · obtain ⟨e, _⟩ | rfl | ⟨b, rfl⟩ := tau_cases hx h0
    · rw [e]
    · rw [tau_one, inC_one hg, inC_zero]
    · rw [tau_plus, inC_plus, inC_one hg, Bool.true_and]

theorem lev_tau (hx : WNF x) : max 1 (lev (tau x)) = max 1 (lev x) := by
  by_cases h0 : x = .zero
  · subst h0; rfl
  · obtain ⟨e, _⟩ | rfl | ⟨b, rfl⟩ := tau_cases hx h0
    · rw [e]
    · rw [tau_one]; rfl
    · rw [tau_plus]
      have := lev_le_of_lt_gen (lt_plus_rightY hx)
      have h1 : lev (.plus one b) = 1 := rfl
      omega

theorem succT_tau (h : x ≠ .zero) : tau (succT x) = succT (tau x) := by
  cases x with
  | zero => exact absurd rfl h
  | plus a b =>
    show tau (.plus a (succT b)) = succT (tau (.plus a b))
    by_cases k : a = one
    · subst k; rw [tau_plus, tau_plus]
    · rw [tau_id (show hd (.plus a (succT b)) ≠ one from k), tau_id (show hd (.plus a b) ≠ one from k)]; rfl
  | Psi p a =>
    show tau (.plus (.Psi p a) one) = succT (tau (.Psi p a))
    by_cases k : Tm.Psi p a = one
    · rw [k, tau_plus, tau_one]; rfl
    · rw [tau_id (show hd (.plus (.Psi p a) one) ≠ one from k), tau_id (show hd (.Psi p a) ≠ one from k)]; rfl
  | _ => exact tau_id (by intro e; cases e)

theorem predT_succT (h : WNF x) : predT (succT x) = x := by
  rw [predT_of_summands (summands_succT x), ofSummands_summands x h]

/-- `x < y`（`y` は和でない項）なら `-1 + x < y`。`y` は標準形でなくてよい -/
theorem tau_lt_prin (hx : WNF x) (h0 : x ≠ .zero) (hy : isPrincipal y = true) (h : Lt x y) : Lt (tau x) y := by
  obtain ⟨e, _⟩ | rfl | ⟨b, rfl⟩ := tau_cases hx h0
  · rw [e]; exact h
  · rw [tau_one]; exact zero_lt (prin_ne hy)
  · rw [tau_plus]
    have ⟨_, wb, _, b0⟩ := hx.plus
    have h1 := (lt_plus_prin_iffY hx hy).1 h
    have h2 : hd b ≠ .zero := by cases b <;> first | exact b0 | exact prin_ne wb.plus.2.2.1
    have h3 := le_antisymmY (wnf_hd wb) .one (plus_hd hx) (one_leY (wnf_hd wb) h2)
    exact (hd_lt wb hy).1 (h3 ▸ h1)

theorem lt_tau_OF (hx : IsOF x) (wx : WNF x) (hy : WNF y) (h : Lt x y) : Lt x (tau y) := by
  have y0 : y ≠ .zero := by rintro rfl; exact not_lt_zero _ h
  have h1 : ¬ Le x one := fun k => hx.ne_one (le_antisymmY wx .one k (one_leY wx hx.ne_zero))
  obtain ⟨e, _⟩ | rfl | ⟨b, rfl⟩ := tau_cases hy y0
  · rw [e]; exact h
  · exact (h1 (.inr h)).elim
  · exact (h1 ((lt_prin_plus_iffY wx hx.principal hy).1 h)).elim

theorem fixed_tau (hx : WNF x) : omegaFixed (tau x) = omegaFixed x := by
  by_cases h0 : x = .zero
  · subst h0; rfl
  · obtain ⟨e, _⟩ | rfl | ⟨b, rfl⟩ := tau_cases hx h0
    · rw [e]
    · rw [tau_one]; rfl
    · rw [tau_plus]
      show omegaFixed b = false
      refine Bool.eq_false_iff.2 fun hf => ?_
      have hp := fixed_principal hf
      have := plus_hd hx
      rw [hd_prin hp] at this
      have := le_antisymmY hx.plus.2.1 .one this (one_leY hx.plus.2.1 hx.plus.2.2.2)
      subst this; cases hf

theorem wnf_om (h : WNF x) (hf : omegaFixed x = false) : WNF (.Om x) := by
  show isNF (.Om x) = true
  rw [isNF, show isNF x = true from h, hf]; rfl

theorem wnf_xi (hn : 1 ≤ n) (h : WNF x) (hC : inC x x (.M n) = true) : WNF (.Xi n x) := by
  show isNF (.Xi n x) = true
  rw [isNF, show isNF x = true from h, hC, decide_eq_true hn]; rfl

theorem succT_prin (h : isPrincipal x = true) : succT x = .plus x one := by cases x <;> first | rfl | cases h

theorem lt_om_OF (hX : IsOF X) (hl : max 1 (lev x) = lev X) (h : Lt x X) : Lt (.Om x) X :=
  (lt_principal_iff rfl hX.principal).2 ((cmpP_om_OF hX hl).trans h)

theorem lt_M_psi (h : m + 1 = lev x) : Lt (.M m) (.Psi x a) := (lt_principal_iff rfl rfl).2 (cmpP_M_psi h).1

theorem kTerm_lt_psi (h : lev x = n) (h1 : 1 ≤ n) : Lt (kTerm (n - 1)) (.Psi x a) := by
  unfold kTerm; split
  · exact zero_lt (by intro e; cases e)
  · exact lt_M_psi (by omega)

/-- 主要項より小さい三つの部品から `B + G + 1` を作っても小さい -/
theorem low (hy : isPrincipal y = true) (wy : WNF y) (hG : isPrincipal G = true) (wG : WNF G) (h1 : Lt G y) (hB : WNF B) (h2 : Lt B y) :
    Lt (succT (ba G B)) y := ba_lt hy wy hG wG h1 (S := .zero) .zero hB h2

end MahloOCF.V
