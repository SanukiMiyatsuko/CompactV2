import CompactV2.Mahlo.Node

/-! MahloV2 の項の順序数の和 `S + G`（`G` は和でない項）。`S` の加数のうち `G` より小さいものは消える。 -/

namespace MahloOCF.V

open Tm

variable {a b d g r x y B G G' S X : Tm}

/-- 先頭の加数 -/
def hd : Tm → Tm
  | .plus a _ => a
  | t => t

/-- 順序数の和 `S + G` -/
def ba (G : Tm) : Tm → Tm
  | .zero => G
  | .plus a b => if Lt a G then G else .plus a (ba G b)
  | r => if Lt r G then G else .plus r G

theorem hd_prin (h : isPrincipal x = true) : hd x = x := by cases x <;> first | rfl | cases h

theorem wnf_hd (h : WNF x) : WNF (hd x) := by cases x <;> first | exact h.plus.1 | exact h

theorem hd_lt (h : WNF x) (hy : isPrincipal y = true) : Lt (hd x) y ↔ Lt x y := by
  cases x <;> first | exact (lt_plus_prin_iffY h hy).symm | exact Iff.rfl

theorem mk_plus (ha : WNF a) (hb : WNF b) (hp : isPrincipal a = true) (h0 : b ≠ .zero) (h : Le (hd b) a) : WNF (.plus a b) :=
  .mk_plus ha hb hp h0 fun s r e => by
    have : s = hd b := by cases b <;> cases e <;> rfl
    exact this ▸ ne_gt_of_le h

theorem plus_hd (h : WNF (.plus a b)) : Le (hd b) a := by
  have ⟨ha, hb, hp, h0⟩ := h.plus
  refine le_of_ne_gtY (wnf_hd hb) ha ?_
  cases b <;> first | exact h.plus_head rfl | exact (h0 rfl).elim

theorem prin_cases (r : Tm) : r = .zero ∨ (∃ a b, r = .plus a b) ∨ isPrincipal r = true := by
  cases r <;> first | exact .inl rfl | exact .inr (.inl ⟨_, _, rfl⟩) | exact .inr (.inr rfl)

theorem ba_prin (h : isPrincipal r = true) : ba G r = if Lt r G then G else .plus r G := by
  cases r <;> first | rfl | cases h

theorem prin_ne (h : isPrincipal x = true) : x ≠ .zero := by rintro rfl; cases h

theorem ba_ne (hG : isPrincipal G = true) : ba G S ≠ .zero := by
  obtain rfl | ⟨a, b, rfl⟩ | h := prin_cases S
  · exact prin_ne hG
  · rw [ba]; split
    · exact prin_ne hG
    · intro e; cases e
  · rw [ba_prin h]; split
    · exact prin_ne hG
    · intro e; cases e

theorem hd_ba (hG : isPrincipal G = true) : hd (ba G S) = G ∨ hd (ba G S) = hd S := by
  obtain rfl | ⟨a, b, rfl⟩ | h := prin_cases S
  · exact .inl (hd_prin hG)
  · rw [ba]; split
    · exact .inl (hd_prin hG)
    · exact .inr rfl
  · rw [ba_prin h]; split
    · exact .inl (hd_prin hG)
    · exact .inr (hd_prin h).symm

theorem wnf_ba (hG : isPrincipal G = true) (wG : WNF G) : ∀ {S}, WNF S → WNF (ba G S) := by
  intro S
  induction S with
  | plus a b _ ih =>
    intro h
    have ⟨ha, hb, hp, _⟩ := h.plus
    rw [ba]; split <;> rename_i k
    · exact wG
    · refine mk_plus ha (ih hb) hp (ba_ne hG) ?_
      obtain e | e := hd_ba (S := b) hG
      · rw [e]; exact le_of_not_ltY ha wG k
      · rw [e]; exact plus_hd h
  | zero => exact fun _ => wG
  | _ =>
    intro h
    rw [ba_prin rfl]; split <;> rename_i k
    · exact wG
    · exact mk_plus h wG rfl (prin_ne hG) (by rw [hd_prin hG]; exact le_of_not_ltY h wG k)

theorem lt_ba (hG : isPrincipal G = true) (wG : WNF G) : ∀ {S}, WNF S → Lt S (ba G S) := by
  intro S
  induction S with
  | plus a b _ ih =>
    intro h
    rw [ba]; split <;> rename_i k
    · exact (lt_plus_prin_iffY h hG).2 k
    · exact lt_plus_plus_same.2 (ih h.plus.2.1)
  | zero => exact fun _ => zero_lt (prin_ne hG)
  | _ =>
    intro h
    have hw := wnf_ba hG wG h
    rw [ba_prin rfl] at hw ⊢; split <;> rename_i k
    · exact k
    · rw [ite_eq_right k] at hw; exact lt_plus_leftY hw

theorem le_ba (hG : isPrincipal G = true) (wG : WNF G) (hS : WNF S) : Le G (ba G S) := by
  have hw := wnf_ba hG wG hS
  obtain rfl | ⟨a, b, rfl⟩ | h := prin_cases S
  · exact .inl rfl
  · rw [ba] at hw ⊢; split <;> rename_i k
    · exact .inl rfl
    · rw [ite_eq_right k] at hw; exact .inr ((lt_prin_plus_iffY wG hG hw).2 (le_of_not_ltY hS.plus.1 wG k))
  · rw [ba_prin h] at hw ⊢; split <;> rename_i k
    · exact .inl rfl
    · rw [ite_eq_right k] at hw; exact .inr ((lt_prin_plus_iffY wG hG hw).2 (le_of_not_ltY hS wG k))

theorem inC_ba (h : inC G g d = true) : ∀ {S}, inC S g d = true → inC (ba G S) g d = true := by
  intro S
  induction S with
  | plus a b _ ih =>
    intro k
    rw [inC_plus, Bool.and_eq_true] at k
    rw [ba]; split
    · exact h
    · rw [inC_plus, k.1, ih k.2]; rfl
  | zero => exact fun _ => h
  | _ =>
    intro k
    rw [ba_prin rfl]; split
    · exact h
    · rw [inC_plus, k, h]; rfl

/-- `S + G` が `C(g, d)` に入れば `G` も入る -/
theorem inC_ba_r : ∀ {S}, inC (ba G S) g d = true → inC G g d = true := by
  intro S
  induction S with
  | plus a b _ ih =>
    intro k
    rw [ba] at k; split at k
    · exact k
    · rw [inC_plus, Bool.and_eq_true] at k; exact ih k.2
  | zero => exact id
  | _ =>
    intro k
    rw [ba_prin rfl] at k; split at k
    · exact k
    · rw [inC_plus, Bool.and_eq_true] at k; exact k.2

theorem inC_one (h : g ≠ .zero) : inC one g d = true :=
  inC_psi_iff.2 (.inr ⟨by rw [inC_om, inC_zero], inC_zero _ _, zero_lt h⟩)

theorem inC_succT (h : g ≠ .zero) : ∀ x, inC (succT x) g d = inC x g d
  | .zero => by rw [succT, inC_one h, inC_zero]
  | .plus a b => by rw [succT, inC_plus, inC_plus, inC_succT h b]
  | .M _ | .Om _ | .Xi _ _ | .Psi _ _ => by simp only [succT, inC_plus, inC_one h, Bool.and_true]

theorem hd_succT (h : x ≠ .zero) : hd (succT x) = hd x := by cases x <;> first | exact absurd rfl h | rfl

/-- `a + X` より小さい標準形 -/
theorem btw (h : WNF (.plus a X)) (hB : WNF B) (h1 : Lt B (.plus a X)) (h2 : ¬ Lt B a) :
    B = a ∨ ∃ v, B = .plus a v ∧ Lt v X := by
  have ⟨ha, hb, hp, h0⟩ := h.plus
  obtain rfl | ⟨a', b', rfl⟩ | e := prin_cases B
  · exact (h2 (zero_lt (prin_ne hp))).elim
  · by_cases k : a' = a
    · subst k; exact .inr ⟨b', rfl, lt_plus_plus_same.1 h1⟩
    · exact (h2 ((lt_plus_prin_iffY hB hp).2 ((lt_plus_plus_neY hB h k).1 h1))).elim
  · exact .inl (((lt_prin_plus_iffY hB e h).1 h1).resolve_right h2)

/-- `B < S + G`、`G' < G` なら `B + G' + 1 < S + G` -/
theorem ba_lt (hG : isPrincipal G = true) (wG : WNF G) (hG' : isPrincipal G' = true) (wG' : WNF G') (hl : Lt G' G) :
    ∀ {S B}, WNF S → WNF B → Lt B (ba G S) → Lt (succT (ba G' B)) (ba G S) := by
  -- 主要項 `y` より `B` と `G'` が小さい場合
  have low {y B : Tm} (hy : isPrincipal y = true) (wy : WNF y) (h1 : Lt G' y) (hB : WNF B) (h2 : Lt B y) : Lt (succT (ba G' B)) y := by
    have w := wnf_ba hG' wG' hB
    rw [← hd_lt (succT_WNF w) hy, hd_succT (ba_ne hG')]
    obtain e | e := hd_ba (S := B) hG'
    · rw [e]; exact h1
    · rw [e]; exact (hd_lt hB hy).2 h2
  -- 先頭の加数が `a ≥ G` の場合
  have step {a X : Tm} (hw : WNF (.plus a X)) (hk : ¬ Lt a G) (ih : ∀ {B}, WNF B → Lt B X → Lt (succT (ba G' B)) X) :
      ∀ {B}, WNF B → Lt B (.plus a X) → Lt (succT (ba G' B)) (.plus a X) := by
    intro B hB h
    have ⟨ha, hX, hp, h0⟩ := hw.plus
    have hGa := lt_of_lt_of_leY wG' wG ha hl (le_of_not_ltY ha wG hk)
    by_cases h2 : Lt B a
    · exact transY (succT_WNF (wnf_ba hG' wG' hB)) ha hw (low hp ha hGa hB h2) (lt_plus_leftY hw)
    · obtain rfl | ⟨v, rfl, h3⟩ := btw hw hB h h2
      · rw [ba_prin hp, ite_eq_right (Lt.asymmY wG' ha hGa)]
        exact lt_plus_plus_same.2 (ih .zero (zero_lt h0))
      · rw [ba, ite_eq_right (Lt.asymmY wG' ha hGa)]
        exact lt_plus_plus_same.2 (ih hB.plus.2.1 h3)
  intro S
  induction S with
  | plus a b _ ih =>
    intro B h hB hlt
    have hw := wnf_ba hG wG h
    rw [ba] at hlt hw ⊢; split at hlt <;> rename_i k
    · rw [ite_eq_left k]; exact low hG wG hl hB hlt
    · rw [ite_eq_right k] at hw ⊢; exact step hw k (ih h.plus.2.1) hB hlt
  | zero => exact fun _ hB hlt => low hG wG hl hB hlt
  | _ =>
    intro B h hB hlt
    have hw := wnf_ba hG wG h
    rw [ba_prin (G := G) rfl] at hlt hw ⊢; split at hlt <;> rename_i k
    · rw [ite_eq_left k]; exact low hG wG hl hB hlt
    · rw [ite_eq_right k] at hw ⊢; exact step hw k (fun hB h => low hG wG hl hB h) hB hlt

end MahloOCF.V
