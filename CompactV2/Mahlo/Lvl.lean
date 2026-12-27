import CompactV2.Mahlo.Dom

/-! # 階

`can j`（`j ≥ 1`）は `cut` 未満に現れる Mahlo 基数（添字 `2` の節点）の `j` 番目。`Ok` な項 `t` の階 `lvl t` は、
`can (lvl t - 1) ≤ t < can (lvl t)` となる番号（`lv`）。逆向きの写像では `can j` を `M_j` に写す。 -/

namespace CompactOCF.Bk

open Tm W
open FS (inC_of_lt)

variable {a b c d f g h l r t u v w x y z : Tm} {i j k n : Nat}

def can : Nat → Tm
  | 0 => .zero
  | 1 => .Xi 1 two
  | j + 2 => .Psi two X3 (ones (j + 3))

def lvl : Tm → Nat
  | .zero | .K _ => 0
  | .one => 1
  | .plus a _ => lvl a
  | .Om c => max 1 (lvl c)
  | .Xi _ a => if a = .one then 1 else 2
  | .Psi ξ π a => if π = X3 then (summands a).length - (if ξ = two then 1 else 2) else if ix π = two then lvl π - 1 else lvl π

theorem wnf_xi1 {k : Nat} : WNF (.Xi 1 (ones k)) := by
  show isNF (.Xi 1 (ones k)) = true
  rw [isNF, show isNF (ones k) = true from WNF.ones k, inC_ones]; cases k <;> rfl

theorem D.xk {ξ : Tm} {k : Nat} (h : ξ = .zero ∨ ξ = .one ∨ ξ = two) : D (.Psi ξ X3 (ones (k + 3))) := by
  refine ⟨?_, h, ok_ones _, .inr ⟨rfl, k, rfl⟩⟩
  have wx : WNF ξ ∧ Lt ξ (ones 2) ∧ inC ξ ξ X3 = true := by
    obtain rfl | rfl | rfl := h
    · exact ⟨.zero, zero_lt (by intro e; cases e), inC_zero _ _⟩
    · exact ⟨.one, lt_ones (m := 0) (by omega), inC_one _ _⟩
    · exact ⟨.ones 1, lt_ones (by omega), inC_ones _ _ _⟩
  exact WNF.mk_psi wx.1 .X3 (.ones _) rfl (inC_ones _ _ _) (inC_X3 (lt_ones (by omega))) wx.2.2 rfl wx.2.1

theorem D.can : ∀ {j}, D (can j)
  | 0 => .zero
  | 1 => ⟨wnf_xi1, rfl, .inr rfl⟩
  | _ + 2 => .xk (.inr (.inr rfl))

theorem node_can : Node (can (j + 1)) := by cases j <;> first | exact .inl ⟨_, _, rfl⟩ | exact .psi _ _ _
theorem ix_can : ix (can (j + 1)) = two := by cases j <;> rfl
theorem of_can : IsOF (can (j + 1)) := by
  cases j with
  | zero => exact .inl ⟨_, _, rfl⟩
  | succ j => exact .psi (D.can (j := j + 2)).w fun c e => by cases e

/-- 引数が小さければ `C` に入る -/
theorem can_in {g : Tm} (h : Lt (ones (j + 2)) g) (h2 : Lt (ones 2) g) (wg : WNF g) : inC (can (j + 1)) g d = true := by
  cases j with
  | zero => exact inC_xi_iff.2 (.inr ⟨inC_ones _ _ _, lt_transY (.ones 1) (.ones 2) wg (lt_ones (by omega)) h2⟩)
  | succ j => exact inC_psi_iff.2 (.inr ⟨inC_X3 h2, inC_ones _ _ _, inC_ones _ _ _, h⟩)

/-- 目標が `X` の節点は、番号の小さい `can` より大きい -/
theorem can_lt_x {ξ : Tm} (hξ : ξ = .zero ∨ ξ = .one ∨ ξ = two) (h : j ≤ k) : Lt (can (j + 1)) (.Psi ξ X3 (ones (k + 3))) := by
  have w := (D.xk (k := k) hξ).w
  have N := nd (.psi _ _ _) w
  exact N.coll _ D.can.w (can_in (lt_ones (by omega)) (lt_ones (by omega)) N.wa) D.can.lt_X3

theorem can_lt (h : i < j) : Lt (can i) (can j) := by
  cases i with
  | zero => cases j <;> first | omega | exact zero_lt node_can.ne_zero
  | succ i =>
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
    exact can_lt_x (.inr (.inr rfl)) (by omega)

theorem can_le (h : i ≤ j) : Le (can i) (can j) := by
  rcases Nat.lt_or_eq_of_le h with h | h
  · exact .inr (can_lt h)
  · exact .inl (h ▸ rfl)

/-- 添字 `2` の節点は `can` のどれか -/
theorem can_of (h : D w) (hn : Node w) (h2 : ix w = two) : ∃ j, w = can (j + 1) ∧ lvl w = j + 2 := by
  have h0 : two ≠ .zero := by intro e; cases e
  have h1 : two ≠ .one := by intro e; cases e
  cases h.kd hn with
  | o c a => cases h2
  | c π a => cases h2
  | i ξ π a h3 =>
    change ξ = two at h2
    subst h2; exact (h3.elim h0 h1).elim
  | x ξ k h3 =>
    change ξ = two at h2
    subst h2
    exact ⟨k + 1, rfl, by simp [lvl, summands_ones]⟩
  | m1 => cases h2
  | m2 => exact ⟨0, rfl, by simp [lvl, ones]⟩

theorem lvl_can : lvl (can (j + 1)) = j + 2 := by
  cases j with
  | zero => simp [can, lvl, ones]
  | succ j => simp [can, lvl, summands_ones]

/-- `lv`：`can (lvl t - 1) ≤ t < can (lvl t)`。`in_`：`C(g, z)` に入る `z` 以上の項の階より小さい `can` は、`z` 未満か `C(g, z)` の元 -/
structure LV (t : Tm) : Prop where
  pos : 1 ≤ lvl t
  lt : Lt t (can (lvl t))
  le : ∀ j, j + 2 ≤ lvl t → Le (can (j + 1)) t
  in_ : ∀ g z, WNF g → Node z → WNF z → inC t g z = true → ∀ j, j + 2 ≤ lvl t → inC (can (j + 1)) g z = true

theorem two_case (e : t = can (j + 1))
    (triv : (∀ j, j + 2 ≤ lvl t → Le (can (j + 1)) t) → ∀ {g z}, WNF z → Lt t z → ∀ j, j + 2 ≤ lvl t → inC (can (j + 1)) g z = true) : LV t := by
  have hl : lvl t = j + 2 := e ▸ lvl_can
  have h1 : ∀ i, i + 2 ≤ lvl t → Le (can (i + 1)) t := fun i hi => e ▸ can_le (by omega)
  refine ⟨by omega, by rw [hl, e]; exact can_lt (by omega), h1, fun g z wg nz wz hC i hi => ?_⟩
  have nt : Node t := e ▸ node_can
  obtain k | k := (nt.inC _ _).1 hC
  · exact triv h1 wz k i hi
  · rcases Nat.lt_or_eq_of_le (show i ≤ j by omega) with h | h
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      have k' : Lt (ones (m + 3)) g := by have := k.2.2.2; rw [e] at this; exact this
      exact can_in (lt_transY (.ones _) (.ones _) wg (lt_ones (by omega)) k') (lt_transY (.ones _) (.ones _) wg (lt_ones (by omega)) k') wg
    · rw [h, ← e]; exact hC

theorem lv : ∀ {t}, D t → t ≠ .zero → LV t := by
  intro t
  induction t using size_induction with
  | h t ih =>
  intro ht h0
  -- `t < z` なら `can` も `z` 未満
  have triv : (∀ j, j + 2 ≤ lvl t → Le (can (j + 1)) t) → ∀ {g z}, WNF z → Lt t z → ∀ j, j + 2 ≤ lvl t → inC (can (j + 1)) g z = true :=
    fun h {g z} wz k j hj => inC_of_lt wz D.can.w (lt_of_le_of_ltY D.can.w ht.w wz (h j hj) k)
  cases t with
  | zero => exact (h0 rfl).elim
  | K n => exact ht.o.elim
  | one =>
    refine ⟨Nat.le_refl 1, ?_, fun j hj => ?_, fun _ _ _ _ _ _ j hj => ?_⟩
    · rcases one_leY (D.can (j := 1)).w node_can.ne_zero with e | e
      · cases e
      · exact e
    · simp only [lvl] at hj; exfalso; omega
    · simp only [lvl] at hj; exfalso; omega
  | plus a b =>
    have I := ih a (by simp only [Tm.size]; omega) ht.plus.1 (by rintro rfl; cases ht.w.plus.2.2.1)
    have wa := ht.w.plus.1
    refine ⟨I.pos, ?_, fun j hj => .inr ?_, fun g z wg nz wz hC j hj => ?_⟩
    · obtain ⟨i, hi⟩ : ∃ i, lvl a = i + 1 := ⟨lvl a - 1, by have := I.pos; omega⟩
      show Lt _ (can (lvl a))
      have := I.lt
      rw [hi] at this ⊢
      exact (lt_plus_prin_iffY ht.w node_can.principal).2 this
    · exact (lt_prin_plus_iffY D.can.w node_can.principal ht.w).2 (I.le j hj)
    · rw [inC_plus, Bool.and_eq_true] at hC
      exact I.in_ g z wg nz wz hC.1 j hj
  | Om c =>
    have I := ih c (by simp only [Tm.size]; omega) ht.om ht.w.om.2.1
    have e : lvl (.Om c) = lvl c := by have := I.pos; simp only [lvl]; omega
    refine ⟨by rw [e]; exact I.pos, ?_, fun j hj => ?_, fun g z wg nz wz hC j hj => ?_⟩
    · obtain ⟨i, hi⟩ : ∃ i, lvl c = i + 1 := ⟨lvl c - 1, by have := I.pos; omega⟩
      have := I.lt
      rw [e, hi] at *
      exact (lt_om_OFG of_can).2 this
    · rw [e] at hj
      exact .inr (lt_of_le_of_ltY D.can.w ht.w.om.1 ht.w (I.le j hj) ht.w.om.2.2)
    · rw [e] at hj
      rw [inC_om] at hC
      exact I.in_ g z wg nz wz hC j hj
  | Xi n a =>
    obtain ⟨rfl, rfl | rfl⟩ := ht.o
    · have e : lvl (.Xi 1 .one) = 1 := by simp [lvl]
      refine ⟨by rw [e]; exact Nat.le_refl _, ?_, fun j hj => by exfalso; omega, fun _ _ _ _ _ _ j hj => by exfalso; omega⟩
      rw [e]
      have w1 := (D.can (j := 1)).w
      exact (lt_iff_E (.inl ⟨_, _, rfl⟩) node_can (nd (.inl ⟨_, _, rfl⟩) ht.w) (nd node_can w1) (fun e => by injection e with _ e; cases e)).2
        (.inr ⟨(nd node_can w1).lt_tg, (nd (.inl ⟨_, _, rfl⟩) ht.w).lt_tg, .inl ⟨lt_ones (m := 0) (n := 1) (by omega), inC_one _ _, inC_one _ _, inC_K _ _ _⟩⟩)
    · exact two_case (j := 0) rfl triv
  | Psi ξ π a =>
    have nt : Node (.Psi ξ π a) := .psi _ _ _
    have N := nd nt ht.w
    have hs := nt.size
    -- 目標の階を引き継ぐ場合
    have key : D π → Node π → (∀ j, j + 2 ≤ lvl (.Psi ξ π a) → j + 2 ≤ lvl π ∧ can (j + 1) ≠ π) →
        (∀ j, j + 2 ≤ lvl (.Psi ξ π a) → Le (can (j + 1)) (.Psi ξ π a)) ∧
        (∀ g z, WNF g → Node z → WNF z → inC (.Psi ξ π a) g z = true → ∀ j, j + 2 ≤ lvl (.Psi ξ π a) → inC (can (j + 1)) g z = true) := by
      intro dπ nπ hj
      have J := ih π hs.2.1 dπ nπ.ne_zero
      have h1 : ∀ j, j + 2 ≤ lvl (.Psi ξ π a) → Le (can (j + 1)) (.Psi ξ π a) := fun j hj' =>
        have ⟨h2, h3⟩ := hj j hj'
        .inr (N.coll _ D.can.w (J.in_ _ _ N.wa nt ht.w N.Cπ j h2) ((J.le j h2).resolve_left h3))
      refine ⟨h1, fun g z wg nz wz hC j hj' => ?_⟩
      obtain k | k := (nt.inC _ _).1 hC
      · exact triv h1 wz k j hj'
      · exact J.in_ g z wg nz wz k.1 j (hj j hj').1
    cases ht.kd nt with
    | o c a =>
      have dc : D (.Om c) := ⟨N.wπ, ht.o.2.2.resolve_right fun h => by cases h.1⟩
      have J := ih (.Om c) hs.2.1 dc (by intro e; cases e)
      have e : lvl (.Psi .zero (.Om c) a) = lvl (.Om c) := by simp [lvl, X3, ix, ones]
      have h1 : ∀ j, j + 2 ≤ lvl (.Psi .zero (.Om c) a) → Le (can (j + 1)) (.Psi .zero (.Om c) a) := fun j hj => by
        have h2 := (J.le j (e ▸ hj)).resolve_left fun e => by cases j <;> cases e
        exact .inr ((lt_OF_psiOm of_can D.can.w ht.w).2 ((lt_OF_omG of_can D.can.w dc.om.w).1 h2))
      refine ⟨e ▸ J.pos, ?_, h1, fun g z wg nz wz hC j hj => ?_⟩
      · rw [e]; exact lt_transY ht.w dc.w D.can.w N.lt_tg J.lt
      · obtain k | k := (nt.inC _ _).1 hC
        · exact triv h1 wz k j hj
        · exact J.in_ g z wg nz wz k.1 j (e ▸ hj)
    | c π a h1 h2 =>
      have hX : π ≠ X3 := by rintro rfl; cases h2
      have dπ : D π := ⟨N.wπ, ht.o.2.2.resolve_right fun h => hX h.1⟩
      have J := ih π hs.2.1 dπ h1.ne_zero
      have e : lvl (.Psi .zero π a) = lvl π := by simp [lvl, hX, h2, ones]
      have ⟨h3, h4⟩ := key dπ h1 fun j hj => ⟨e ▸ hj, fun e => by rw [← e, ix_can] at h2; cases h2⟩
      exact ⟨e ▸ J.pos, by rw [e]; exact lt_transY ht.w dπ.w D.can.w N.lt_tg J.lt, h3, h4⟩
    | i ξ π a h0 h1 h2 =>
      have hX : π ≠ X3 := by rintro rfl; exact ne_ones (i := 2) (k := 1) (by omega) h2
      have dπ : D π := ⟨N.wπ, ht.o.2.2.resolve_right fun h => hX h.1⟩
      obtain ⟨m, h3, h4⟩ := can_of dπ h1 h2
      have e : lvl (.Psi ξ π a) = m + 1 := by simp [lvl, hX, h2, h4]
      have ⟨h5, h6⟩ := key dπ h1 fun j hj => ⟨by omega, fun e' => by
        rw [h3] at e'
        have := can_lt (i := j + 1) (j := m + 1) (by omega)
        rw [e'] at this; exact Lt.irrefl _ this⟩
      exact ⟨by omega, by rw [e, ← h3]; exact N.lt_tg, h5, h6⟩
    | x ξ k hξ =>
      by_cases h2 : ξ = two
      · subst h2; exact two_case (j := k + 1) rfl triv
      · have e : lvl (.Psi ξ X3 (ones (k + 3))) = k + 2 := by simp [lvl, h2, summands_ones]
        have h1 : ∀ j, j + 2 ≤ lvl (.Psi ξ X3 (ones (k + 3))) → Le (can (j + 1)) (.Psi ξ X3 (ones (k + 3))) := fun j hj =>
          .inr (can_lt_x hξ (by omega))
        refine ⟨by omega, ?_, h1, fun g z wg nz wz hC j hj => ?_⟩
        · rw [e]
          refine lt_case3 nt node_can N (nd node_can (D.can (j := k + 2)).w) rfl rfl ?_ ?_
          · obtain rfl | rfl | rfl := hξ
            · exact zero_lt (by intro e; cases e)
            · exact lt_ones (m := 0) (n := 1) (by omega)
            · exact (h2 rfl).elim
          · obtain rfl | rfl | rfl := hξ
            · exact inC_zero _ _
            · exact inC_one _ _
            · exact inC_ones _ _ _
        · obtain k' | k' := (nt.inC _ _).1 hC
          · exact triv h1 wz k' j hj
          · have k' : Lt (ones (k + 3)) g := k'.2.2.2
            exact can_in (lt_transY (.ones _) (.ones _) wg (lt_ones (by omega)) k') (lt_transY (.ones _) (.ones _) wg (lt_ones (by omega)) k') wg

/-- 階は順序を保つ -/
theorem lvl_le (ha : D a) (hb : D b) (h : Lt a b) : lvl a ≤ lvl b := by
  by_cases a0 : a = .zero
  · subst a0; exact Nat.zero_le _
  have b0 : b ≠ .zero := by rintro rfl; exact not_lt_zero _ h
  have A := lv ha a0
  have B := lv hb b0
  refine Nat.le_of_not_lt fun k => ?_
  obtain ⟨j, hj⟩ : ∃ j, lvl a = j + 2 := ⟨lvl a - 2, by have := B.pos; omega⟩
  have h1 := A.le j (by omega)
  have h2 := lt_of_lt_of_leY hb.w D.can.w D.can.w B.lt (can_le (j := j + 1) (by omega))
  exact Lt.asymmY ha.w hb.w h (lt_of_lt_of_leY hb.w D.can.w ha.w h2 h1)

/-- `can (j + 1)` より小さい項の階は `j + 1` 以下 -/
theorem lvl_lt_can (ha : D a) (h : Lt a (can (j + 1))) : lvl a ≤ j + 1 := by
  by_cases a0 : a = .zero
  · subst a0; exact Nat.zero_le _
  have A := lv ha a0
  refine Nat.le_of_not_lt fun k => ?_
  exact Lt.asymmY ha.w D.can.w h (((A.le j k).resolve_left fun e => Lt.irrefl _ (e ▸ h)))

end CompactOCF.Bk
