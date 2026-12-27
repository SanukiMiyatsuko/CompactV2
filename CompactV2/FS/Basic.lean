import CompactV2.FS.Defs

/-! ノルム・和・`Ω`・見える節点についての補題 -/

namespace CompactOCF.FS

open Tm W

variable {a b c d g p r s t u v w x y z R : Tm} {i j k n m : Nat}

/-! ### ノルム -/

theorem nm_subs : ∀ {x w}, w ∈ subs x → nm w ≤ nm x
  | .zero, w, h | .one, w, h | .K _, w, h => by rw [List.mem_singleton.1 h]; exact Nat.le_refl _
  | .plus a b, w, h => by
    obtain rfl | h := List.mem_cons.1 h
    · exact Nat.le_refl _
    · have := (List.mem_append.1 h).imp nm_subs nm_subs; simp only [nm]; omega
  | .Om a, w, h | .Xi _ a, w, h => by
    obtain rfl | h := List.mem_cons.1 h
    · exact Nat.le_refl _
    · have := nm_subs h; simp only [nm]; omega
  | .Psi ξ π a, w, h => by
    obtain rfl | h := List.mem_cons.1 h
    · exact Nat.le_refl _
    · have := (List.mem_append.1 h).imp (fun h => (List.mem_append.1 h).imp nm_subs nm_subs) nm_subs
      simp only [nm]; omega

theorem nm_pos (h : x ≠ .zero) : 1 ≤ nm x := by
  cases x <;> simp only [nm] <;> first | exact absurd rfl h | omega

theorem nm_ix (h : Node z) : nm (ix z) + 1 ≤ nm z := by
  obtain ⟨n, a, rfl⟩ | ⟨ξ, π, a, rfl⟩ := h <;> simp only [nm, ix] <;> omega

theorem nm_ar (h : Node z) : nm (ar z) + 1 ≤ nm z := by
  obtain ⟨n, a, rfl⟩ | ⟨ξ, π, a, rfl⟩ := h <;> simp only [nm, ar] <;> omega

theorem nm_tg (h : Node z) (hz : WNF z) : nm (tg z) + nOm (tg z) ≤ nm z := by
  obtain ⟨n, a, rfl⟩ | ⟨ξ, π, a, rfl⟩ := h
  · have := nm_pos hz.xi.2.2.1; simp only [nm, tg, nOm]; omega
  · simp only [nm, tg]; omega

theorem nm_fam (hs : nm s + 1 ≤ k) (hy : nm y + 1 ≤ k) (hx : nm x + nOm x ≤ k) : nm (fam x s y) ≤ k := by
  cases x <;> simp only [fam, nm] <;> first | omega | (simp only [nm] at hx; omega)

theorem nm_succT : nm (succT x) ≤ nm x + 1 := by
  induction x with
  | zero => exact Nat.le_refl _
  | plus a b _ ih => simp only [succT, nm]; omega
  | _ => simp only [succT, nm]; omega

theorem nm_succT_ge : nm x ≤ nm (succT x) := by
  induction x with
  | zero => exact Nat.zero_le _
  | plus a b _ ih => simp only [succT, nm]; omega
  | _ => simp only [succT, nm]; omega

theorem nm_predT : ∀ {c}, nm (predT c) ≤ nm c
  | .plus a b => by
    have := nm_predT (c := b)
    rw [predT]; split
    · exact Nat.le_max_left _ _
    · simp only [nm]; omega
  | .zero | .one | .K _ | .Om _ | .Xi _ _ | .Psi _ _ _ => Nat.zero_le _

theorem nm_omOf : nm (omOf c) ≤ nm c + 1 := by
  unfold omOf; split
  · simp only [nm]; omega
  · split
    · exact Nat.le_succ _
    · exact Nat.le_refl _

/-! ### `C(g, d)` への所属 -/

theorem inC_of_lt (hd : WNF d) : ∀ {z}, WNF z → Lt z d → inC z g d = true
  | .zero, _, _ => inC_zero _ _
  | .one, _, _ => inC_one _ _
  | .K _, _, _ => inC_K _ _ _
  | .plus a b, h, l => by
    rw [inC_plus, Bool.and_eq_true]
    exact ⟨inC_of_lt hd h.plus.1 (lt_transY h.plus.1 h hd (lt_plus_leftY h) l),
      inC_of_lt hd h.plus.2.1 (lt_transY h.plus.2.1 h hd (lt_plus_rightY h) l)⟩
  | .Om a, h, l => by rw [inC_om]; exact inC_of_lt hd h.om.1 (lt_transY h.om.1 h hd h.om.2.2 l)
  | .Xi _ _, _, l => inC_xi_iff.2 (.inl l)
  | .Psi _ _ _, _, l => inC_psi_iff.2 (.inl l)

/-- `C(g, d)` は `g`・`d` について単調 -/
theorem inC_le {g' d' : Tm} (hx : WNF x) (hg : WNF g) (hg' : WNF g') (hd : WNF d) (hd' : WNF d') (h : inC x g d = true) (h1 : Le g g')
    (h2 : Le d d') : inC x g' d' = true :=
  inC_mono x g d g' d' h (fun _ hv k => lt_of_lt_of_leY (hx.of_mem_subs hv) hd hd' k h2)
    fun _ hv k => lt_of_lt_of_leY (hx.of_mem_subs hv) hg hg' k h1

theorem inC_succT (h : inC x g d = true) : inC (succT x) g d = true := by
  induction x with
  | zero => exact inC_one _ _
  | plus a b _ ih => rw [inC_plus, Bool.and_eq_true] at h; rw [succT, inC_plus, h.1, ih h.2]; rfl
  | _ => simp only [succT, inC_plus, h, inC_one, Bool.and_self]

/-! ### 先頭の加数 -/

theorem zero_le : Le .zero x := by
  by_cases h : x = .zero
  · exact .inl h.symm
  · exact .inr (zero_lt h)

theorem hd_prin (h : isPrincipal x = true) : hd x = x := by cases x <;> first | rfl | cases h

theorem wnf_hd (h : WNF x) : WNF (hd x) := by cases x <;> first | exact h.plus.1 | exact h

theorem prin_hd (h : WNF x) (h0 : x ≠ .zero) : isPrincipal (hd x) = true := by
  cases x <;> first | exact h.plus.2.2.1 | exact (h0 rfl).elim | rfl

theorem hd_le (h : WNF x) : Le (hd x) x := by
  cases x <;> first | exact .inr (lt_plus_leftY h) | exact .inl rfl

theorem hd_lt (h : WNF x) (hy : isPrincipal y = true) : Lt (hd x) y ↔ Lt x y := by
  cases x <;> first | exact (lt_plus_prin_iffY h hy).symm | exact Iff.rfl

theorem nm_hd : nm (hd x) ≤ nm x := by cases x <;> simp only [hd, nm] <;> omega

theorem size_hd : (hd x).size ≤ x.size := by cases x <;> simp only [hd, Tm.size] <;> omega

theorem plus_hd (h : WNF (.plus a b)) : Le (hd b) a := by
  have ⟨ha, hb, hp, h0⟩ := h.plus
  refine le_of_ne_gtY (wnf_hd hb) ha ?_
  cases b <;> first | exact h.plus_head rfl | exact (h0 rfl).elim

theorem mk_plus (ha : WNF a) (hb : WNF b) (hp : isPrincipal a = true) (h0 : b ≠ .zero) (h : Le (hd b) a) : WNF (.plus a b) :=
  .mk_plus ha hb hp h0 fun s r e => by
    have : s = hd b := by cases b <;> cases e <;> rfl
    exact this ▸ ne_gt_of_le h

theorem not_prin (h : isPrincipal x = false) : x = .zero ∨ ∃ a b, x = .plus a b := by
  cases x <;> first | exact .inl rfl | exact .inr ⟨_, _, rfl⟩ | cases h

theorem prin_ne (h : isPrincipal x = true) : x ≠ .zero := by rintro rfl; cases h

/-- `a` 以上 `a + b` 未満の項 -/
theorem btw (h : WNF (.plus a b)) (hv : WNF v) (h1 : Lt v (.plus a b)) (h2 : ¬ Lt v a) :
    v = a ∨ ∃ v', v = .plus a v' ∧ Lt v' b := by
  have ⟨ha, hb, hp, h0⟩ := h.plus
  cases e : isPrincipal v with
  | true => exact .inl (((lt_prin_plus_iffY hv e h).1 h1).resolve_right h2)
  | false =>
    obtain rfl | ⟨a', b', rfl⟩ := not_prin e
    · exact (h2 (zero_lt (prin_ne hp))).elim
    · by_cases k : a' = a
      · subst k; exact .inr ⟨b', rfl, lt_plus_plus_same.1 h1⟩
      · exact (h2 ((lt_plus_prin_iffY hv hp).2 ((lt_plus_plus_neY hv h k).1 h1))).elim

theorem lt_plus_prin (h : WNF (.plus a b)) (hw : WNF w) (pw : isPrincipal w = true) : Lt w (.plus a b) ↔ Le w a :=
  lt_prin_plus_iffY hw pw h

/-! ### 後続 -/

theorem isSucc_plus (hb : b ≠ .zero) : isSucc (.plus a b) = isSucc b := by
  unfold isSucc
  rw [summands_plus]
  cases h : summands b with
  | nil => exact absurd h (summands_ne_nil hb)
  | cons c l => rw [List.getLast?_cons_cons]

theorem succT_predT : ∀ {c}, WNF c → isSucc c = true → succT (predT c) = c ∧ WNF (predT c) ∧ ∀ g d, inC c g d = true → inC (predT c) g d = true
  | .plus a b, h, hs => by
    have ⟨ha, hb, hp, h0⟩ := h.plus
    rw [isSucc_plus h0] at hs
    have ⟨h1, h2, h3⟩ := succT_predT hb hs
    rw [predT]
    split <;> rename_i e
    · subst e
      refine ⟨?_, ha, fun g d k => ?_⟩
      · cases a <;> first | rfl | cases hp
      · rw [inC_plus, Bool.and_eq_true] at k; exact k.1
    · have h4 : predT b ≠ .zero := fun k => e (by rw [k] at h1; exact h1.symm)
      refine ⟨by rw [succT, h1], mk_plus ha h2 hp h4 ?_, fun g d k => ?_⟩
      · have : hd (predT b) = hd b := by
          cases b with
          | plus a' b' => rw [predT]; split <;> first | rfl | (rename_i e'; subst e'; exact hd_prin hb.plus.2.2.1)
          | _ => exact (h4 rfl).elim
        rw [this]; exact plus_hd h
      · rw [inC_plus, Bool.and_eq_true] at k ⊢; exact ⟨k.1, h3 g d k.2⟩
  | .one, _, _ => ⟨rfl, .zero, fun _ _ _ => inC_zero _ _⟩
  | .zero, _, hs | .K _, _, hs | .Om _, _, hs | .Xi _ _, _, hs | .Psi _ _ _, _, hs => by simp [isSucc, summands] at hs

/-! ### `Ω` とその不動点 -/

theorem fixed_shape (hz : WNF z) (hf : omegaFixed z = true) : (∃ m, z = .K m) ∨ IsOF z := by
  cases z with
  | K m => exact .inl ⟨m, rfl⟩
  | Xi n a => exact .inr (.inl ⟨n, a, rfl⟩)
  | Psi ξ π a =>
    obtain ⟨c, rfl, rfl⟩ | h := hz.shape
    · cases hf
    · exact .inr (.psi hz (notOm_of_shape h))
  | _ => cases hf

theorem fixed_prin (hf : omegaFixed z = true) : isPrincipal z = true := by cases z <;> first | rfl | cases hf

theorem lt_fix_om (hz : WNF z) (hf : omegaFixed z = true) (hc : WNF c) : Lt z (.Om c) ↔ Lt z c := by
  obtain ⟨m, rfl⟩ | h := fixed_shape hz hf
  · exact lt_K_omY hz.k hc
  · exact lt_OF_omG h hz hc

theorem lt_om_fix (hz : WNF z) (hf : omegaFixed z = true) (hc : WNF (.Om c)) : Lt (.Om c) z ↔ Lt c z := by
  obtain ⟨m, rfl⟩ | h := fixed_shape hz hf
  · rw [lt_K_iffY hc hz.k, lt_K_iffY hc.om.1 hz.k]; rfl
  · exact lt_om_OFG h

theorem lt_fix_psi (hz : WNF z) (hf : omegaFixed z = true) (h : WNF (.Psi .zero (.Om c) a)) : Lt z (.Psi .zero (.Om c) a) ↔ Lt z c :=
  ⟨fun k => (lt_fix_om hz hf h.psiOm.1).1 (lt_transY hz h h.psi.piF k (lt_psi_targetY h)),
    fun k => lt_transY hz h.psiOm.1 h k (FWOrder.cx h)⟩

theorem wnf_om (hc : WNF c) (h0 : c ≠ .zero) (hf : omegaFixed c = false) : WNF (.Om c) :=
  .om_ofY hc h0 (fun m e => by subst e; cases hf) fun h => by rw [h.fixed] at hf; cases hf

theorem om_nfix (h : WNF (.Om c)) : omegaFixed c = false :=
  Bool.eq_false_iff.2 fun hf => Lt.irrefl _ ((lt_fix_om h.om.1 hf h.om.1).1 h.om.2.2)

theorem wnf_omOf (h : WNF c) : WNF (omOf c) := by
  unfold omOf; split
  · exact .one
  · split
    · exact h
    · exact wnf_om h ‹_› (Bool.eq_false_of_ne_true ‹_›)

theorem prin_omOf : isPrincipal (omOf c) = true := by
  unfold omOf; split
  · rfl
  · split
    · exact fixed_prin ‹_›
    · rfl

theorem inC_omOf (h : inC c g d = true) : inC (omOf c) g d = true := by
  unfold omOf; split
  · exact inC_one _ _
  · split
    · exact h
    · rw [inC_om]; exact h

/-- `a < c` なら `Ω_a < Ω_c` -/
theorem omOf_lt_om (ha : WNF a) (hc : WNF (.Om c)) (h : Lt a c) : Lt (omOf a) (.Om c) := by
  unfold omOf; split
  · exact lt_of_le_of_ltY .one hc.om.1 hc (one_leY hc.om.1 hc.om.2.1) hc.om.2.2
  · split
    · exact lt_transY ha hc.om.1 hc h hc.om.2.2
    · exact (lt_om_iffY ha hc.om.1).2 h

/-- `Ω_a` より大きい和でない項の形 -/
theorem omOf_lt (ha : WNF a) (hz : WNF z) (h : Lt (omOf a) z) : (omegaFixed z = true → Lt a z) ∧ (∀ c, z = .Om c → Lt a c) ∧
    ∀ c b, z = .Psi .zero (.Om c) b → Lt a c := by
  unfold omOf at h
  split at h <;> rename_i h0
  · subst h0
    exact ⟨fun hf => zero_lt (prin_ne (fixed_prin hf)), fun c e => by subst e; exact zero_lt hz.om.2.1,
      fun c b e => by subst e; exact zero_lt hz.psi.piF.om.2.1⟩
  split at h <;> rename_i hf
  · exact ⟨fun _ => h, fun c e => by subst e; exact (lt_fix_om ha hf hz.om.1).1 h, fun c b e => by subst e; exact (lt_fix_psi ha hf hz).1 h⟩
  · have ho := wnf_om ha h0 (Bool.eq_false_of_ne_true hf)
    exact ⟨fun hf => (lt_om_fix hz hf ho).1 h, fun c e => by subst e; exact (lt_om_iffY ha hz.om.1).1 h,
      fun c b e => by subst e; exact (lt_om_psiY hz).1 h⟩

/-- 和でない項の形 -/
theorem prin_cases (hz : WNF z) (pz : isPrincipal z = true) : z = .one ∨ omegaFixed z = true ∨ (∃ c, z = .Om c) ∨ ∃ c b, z = .Psi .zero (.Om c) b := by
  cases z with
  | zero | plus => cases pz
  | one => exact .inl rfl
  | K | Xi => exact .inr (.inl rfl)
  | Om c => exact .inr (.inr (.inl ⟨c, rfl⟩))
  | Psi ξ π a =>
    obtain ⟨c, rfl, rfl⟩ | h := hz.shape
    · exact .inr (.inr (.inr ⟨c, a, rfl⟩))
    · exact .inr (.inl (IsOF.psi hz (notOm_of_shape h)).fixed)

/-! ### 見える節点 -/

theorem isNd_iff : isNd x = true ↔ Node x := by
  constructor
  · intro h; cases x <;> first | exact .inl ⟨_, _, rfl⟩ | exact .inr ⟨_, _, _, rfl⟩ | cases h
  · rintro (⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩) <;> rfl

instance : Decidable (Node x) := decidable_of_iff _ isNd_iff


theorem wnf_fr (h : WNF x) (hw : w ∈ fr R x) : WNF w := h.of_mem_subs (fr_spec hw).1

theorem mx_mem : ∀ {l : List Tm}, mx l = .zero ∨ mx l ∈ l
  | [] => .inl rfl
  | a :: l => by
    rw [mx]; split
    · exact .inr List.mem_cons_self
    · exact mx_mem.imp id (List.mem_cons_of_mem _)

theorem wnf_mx {l : List Tm} (h : ∀ w, w ∈ l → WNF w) : WNF (mx l) := mx_mem.elim (fun e => e ▸ .zero) (h _)

theorem le_mx : ∀ {l : List Tm}, (∀ w, w ∈ l → WNF w) → w ∈ l → Le w (mx l)
  | a :: l, h, hw => by
    have ⟨ha, hl⟩ := List.forall_mem_cons.1 h
    have hm := wnf_mx hl
    rw [mx]
    obtain rfl | hw := List.mem_cons.1 hw
    · split
      · exact .inl rfl
      · exact le_of_not_ltY hm ha ‹_›
    · have := le_mx hl hw
      split
      · exact .inr (lt_of_le_of_ltY (hl _ hw) hm ha this ‹_›)
      · exact this

theorem mx_ge {l : List Tm} (h : ∀ w, w ∈ l → WNF w) (hv : WNF v) (h0 : v ≠ .zero) : ¬ Lt (mx l) v ↔ ∃ w, w ∈ l ∧ ¬ Lt w v :=
  ⟨fun k => mx_mem.elim (fun e => (k (e ▸ zero_lt h0)).elim) fun e => ⟨_, e, k⟩,
    fun ⟨_, h1, h2⟩ k => h2 (lt_of_le_of_ltY (h _ h1) (wnf_mx h) hv (le_mx h h1) k)⟩

theorem sees_iff (ht : WNF t) (hw : WNF w) (h0 : w ≠ .zero) : sees x w t = true ↔ ∃ l, l ∈ fr x t ∧ ¬ Lt l w := by
  rw [← mx_ge (fun _ => wnf_fr ht) hw h0]
  simp only [sees, Bool.not_eq_true', decide_eq_false_iff_not]

theorem sees_zero : sees x .zero t = true := by
  simp only [sees, Bool.not_eq_true', decide_eq_false_iff_not]; exact not_lt_zero _

/-- 見える `w` は、見ている項以下 -/
theorem sees_le (hx : WNF x) (ht : WNF t) (hw : WNF w) (h : sees x w t = true) : ¬ Lt t w := by
  by_cases h0 : w = .zero
  · subst h0; exact not_lt_zero _
  obtain ⟨l, h1, h2⟩ := (sees_iff ht hw h0).1 h
  exact fun k => h2 (lt_of_le_of_ltY (wnf_fr ht h1) ht hw (fr_leY hx ht h1) k)

theorem sees_plus : ∀ {w}, WNF (.plus a b) → WNF w → (sees x w (.plus a b) = true ↔ sees x w a = true ∨ sees x w b = true) := by
  intro w h hw
  by_cases h0 : w = .zero
  · subst h0; simp only [sees_zero, true_or]
  rw [sees_iff h hw h0, sees_iff h.plus.1 hw h0, sees_iff h.plus.2.1 hw h0, fr]
  constructor
  · rintro ⟨l, h1, h2⟩; exact (List.mem_append.1 h1).imp (⟨l, ·, h2⟩) (⟨l, ·, h2⟩)
  · rintro (⟨l, h1, h2⟩ | ⟨l, h1, h2⟩)
    · exact ⟨l, List.mem_append_left _ h1, h2⟩
    · exact ⟨l, List.mem_append_right _ h1, h2⟩

theorem fr_self (h : Node w) (hl : Lt w x) : w ∈ fr x w := by
  obtain ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ := h
  · exact fr_mem_xi_self hl
  · exact fr_mem_psi_self hl

theorem sees_self (h : Node w) (hw : WNF w) (hl : Lt w x) : sees x w w = true :=
  (sees_iff hw hw h.ne_zero).2 ⟨w, fr_self h hl, Lt.irrefl _⟩

/-- 節点の中に見えるもの -/
theorem mem_fr_node (hz : Node z) (h : ¬ Lt z R) : w ∈ fr R z ↔ w ∈ fr R (ix z) ∨ w ∈ fr R (tg z) ∨ w ∈ fr R (ar z) := by
  obtain ⟨n, a, rfl⟩ | ⟨ξ, π, a, rfl⟩ := hz <;> rw [fr] <;> simp only [h, ↓reduceIte, ix, tg, ar, List.mem_append]
  · simp only [fr, List.not_mem_nil, false_or, or_self]
  · exact or_assoc

/-- 目標より下に見えるものは、節点より小さい -/
theorem leaf_lt (hz : Node z) (wz : WNF z) (h : w ∈ fr (tg z) (ix z) ∨ w ∈ fr (tg z) (tg z) ∨ w ∈ fr (tg z) (ar z)) : Lt w z := by
  obtain ⟨n, a, rfl⟩ | ⟨ξ, π, a, rfl⟩ := hz
  · obtain h | h | h := h
    · exact FWOrder.k2x wz w h
    · cases h
    · exact FWOrder.k2x wz w h
  · obtain h | h | h := h
    · exact FWOrder.k2s wz w h
    · exact FWOrder.k2t wz w h
    · exact FWOrder.k2 wz w h

/-- 見えるものが `R'` 未満なら、`R'`（`≤ R`）の下に見えるものは同じ -/
theorem fr_eq {R' : Tm} (hR : WNF R) (hR' : WNF R') (hle : Le R' R) : ∀ {p}, WNF p → (∀ w, w ∈ fr R p → Lt w R') → fr R' p = fr R p
  | .zero, _, _ | .one, _, _ | .K _, _, _ => rfl
  | .plus a b, h, k => by
    rw [fr, fr, fr_eq hR hR' hle h.plus.1 fun w hw => k w (fr_mem_plus_l hw), fr_eq hR hR' hle h.plus.2.1 fun w hw => k w (fr_mem_plus_r hw)]
  | .Om a, h, k => by rw [fr, fr]; exact fr_eq hR hR' hle h.om.1 fun w hw => k w (fr_mem_om hw)
  | .Xi n a, h, k => by
    by_cases hl : Lt (.Xi n a) R
    · have := k _ (fr_mem_xi_self hl)
      rw [fr, fr]; simp only [hl, this, ↓reduceIte]
    · have : ¬ Lt (.Xi n a) R' := fun k => hl (lt_of_lt_of_leY h hR' hR k hle)
      rw [fr, fr]; simp only [hl, this, ↓reduceIte]
      exact fr_eq hR hR' hle h.xi.2.1 fun w hw => k w (fr_mem_xi hl hw)
  | .Psi ξ π a, h, k => by
    by_cases hl : Lt (.Psi ξ π a) R
    · have := k _ (fr_mem_psi_self hl)
      rw [fr, fr]; simp only [hl, this, ↓reduceIte]
    · have : ¬ Lt (.Psi ξ π a) R' := fun k => hl (lt_of_lt_of_leY h hR' hR k hle)
      have H := fun w => (mem_fr_node (w := w) (.inr ⟨ξ, π, a, rfl⟩) hl).2
      rw [fr, fr]; simp only [hl, this, ↓reduceIte]
      rw [fr_eq hR hR' hle h.psi.xiF fun w hw => k w (H w (.inl hw)), fr_eq hR hR' hle h.psi.piF fun w hw => k w (H w (.inr (.inl hw))),
        fr_eq hR hR' hle h.psi.aF fun w hw => k w (H w (.inr (.inr hw)))]

theorem mem_fr_self (hz : Node z) (wz : WNF z) :
    w ∈ fr z z ↔ w ∈ fr (tg z) (ix z) ∨ w ∈ fr (tg z) (tg z) ∨ w ∈ fr (tg z) (ar z) := by
  have N := nd hz wz
  have h1 {p} (wp : WNF p) (hp : ∀ w, w ∈ fr (tg z) p → Lt w z) : fr z p = fr (tg z) p := fr_eq N.wπ wz (.inr N.lt_tg) wp hp
  rw [mem_fr_node hz (Lt.irrefl _), h1 N.wξ fun w h => leaf_lt hz wz (.inl h), h1 N.wπ fun w h => leaf_lt hz wz (.inr (.inl h)),
    h1 N.wa fun w h => leaf_lt hz wz (.inr (.inr h))]

/-- 節点の中に見える節点のノルムは小さい -/
theorem nm_leaf (hz : Node z) (wz : WNF z) (h : w ∈ fr z z) : nm w + 1 ≤ nm z := by
  obtain h | h | h := (mem_fr_node hz (Lt.irrefl _)).1 h
  · have := nm_subs (fr_spec h).1; have := nm_ix hz; omega
  · have h1 := nm_tg hz wz
    have h2 := nm_subs (fr_spec h).1
    cases e : tg z <;> rw [e] at h h1 h2 <;> try (simp only [nOm] at h1; omega)
    rw [fr] at h
    have := nm_subs (fr_spec h).1
    simp only [nm, nOm] at h1; omega
  · have := nm_subs (fr_spec h).1; have := nm_ar hz; omega

theorem size_leaf (hz : Node z) (h : w ∈ fr z z) : w.size < z.size := by
  have := hz.size
  obtain h | h | h := (mem_fr_node hz (Lt.irrefl _)).1 h <;> have := size_le_of_mem_subs (fr_spec h).1 <;> omega

end CompactOCF.FS
