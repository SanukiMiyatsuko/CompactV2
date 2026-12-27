import CompactV2.FS.Basic

/-! 条件の列 `E` と、和の下の近似

* `cut`：`w` が見える項だけを考えるときの上限
* `ad`：`w` が見えない近似を直す
* `PP`（和でない項の近似）から `Ap`（すべての項の近似）を作る -/

namespace CompactOCF.FS

open Tm W

variable {a b c d f g p q r s t u v w x y z : Tm} {i j k n m : Nat} {E : List (Tm × Tm)} {A : List (Tm × Tm) → Tm → Tm}

/-! ### 条件 -/

/-- 条件 `z ∈ C(g, d)`（`(g, d) ∈ E`） -/
def K (E : List (Tm × Tm)) (z : Tm) : Prop := ∀ e, e ∈ E → inC z e.1 e.2 = true

theorem K_plus : K E (.plus a b) ↔ K E a ∧ K E b := by
  simp only [K, inC_plus, Bool.and_eq_true]
  exact ⟨fun h => ⟨fun e he => (h e he).1, fun e he => (h e he).2⟩, fun h e he => ⟨h.1 e he, h.2 e he⟩⟩

theorem K_zero : K E .zero := fun _ _ => inC_zero _ _
theorem K_one : K E .one := fun _ _ => inC_one _ _
theorem K_K : K E (.K n) := fun _ _ => inC_K _ _ _
theorem K_om : K E (.Om c) ↔ K E c := by simp only [K, inC_om]

theorem K_cons {e : Tm × Tm} : K (e :: E) z ↔ inC z e.1 e.2 = true ∧ K E z := List.forall_mem_cons

theorem K_hd (h : K E x) : K E (hd x) := by cases x <;> first | exact (K_plus.1 h).1 | exact h

/-- 条件 `E` を満たす `u` 未満の標準形 -/
structure In (E : List (Tm × Tm)) (u z : Tm) : Prop where
  w : WNF z
  lt : Lt z u
  k : K E z

/-- 仮定：条件の列と、近似する項 -/
structure Hu (E : List (Tm × Tm)) (u : Tm) : Prop where
  w : WNF u
  k : K E u
  e : E = [] → Lt u (.Om .one)

/-- 条件の列。先頭ほど `d` が大きく `g` が小さい -/
inductive Gd : List (Tm × Tm) → Prop
  | nil : Gd []
  | cons {g d : Tm} {E : List (Tm × Tm)} : WNF g → Node d ∨ (∃ n, d = .K n) ∨ (∃ c, d = .Om c) → inC g g d = true → K E g → Hu E d → (∀ e, e ∈ E → Le e.2 d ∧ Le g e.1) →
      Gd E → Gd ((g, d) :: E)

theorem Gd.wnf (h : Gd E) : ∀ e, e ∈ E → WNF e.1 ∧ WNF e.2 := by
  induction h with
  | nil => intro e h; cases h
  | cons h1 _ _ _ h4 _ _ ih =>
    intro e h
    obtain rfl | h := List.mem_cons.1 h
    · exact ⟨h1, h4.w⟩
    · exact ih e h

/-- `r` が、条件 `E` を満たす `u` 未満の項の近似であること -/
structure Ap (k : Nat) (E : List (Tm × Tm)) (u r : Tm) : Prop where
  mem : In E u r
  le : nm r ≤ k
  up : ∀ z, In E u z → Lt r z → k ≤ nm z

/-- 和でない項だけの近似 -/
structure PP (k : Nat) (E : List (Tm × Tm)) (u p : Tm) : Prop where
  pr : p = .zero ∨ isPrincipal p = true
  mem : In E u p
  le : nm p ≤ k
  up : ∀ z, In E u z → isPrincipal z = true → Lt p z → k ≤ nm z

/-! ### `p + p + ⋯` -/

theorem rep_spec (hp : WNF p) (pp : isPrincipal p = true) : ∀ {n}, WNF (rep p n) ∧ hd (rep p n) = p ∧ rep p n ≠ .zero ∧ nm (rep p n) = nm p + n
  | 0 => ⟨hp, hd_prin pp, prin_ne pp, rfl⟩
  | n + 1 => by
    have ⟨h1, h2, h3, h4⟩ := rep_spec hp pp (n := n)
    exact ⟨mk_plus hp h1 pp h3 (.inl h2), rfl, nofun, by simp only [rep, nm, h4]; omega⟩

theorem rep_K (h : K E p) : ∀ {n}, K E (rep p n)
  | 0 => h
  | _ + 1 => K_plus.2 ⟨h, rep_K h⟩

theorem rep_lt (hp : WNF p) (pp : isPrincipal p = true) : ∀ {n D}, WNF D → Lt (rep p n) D → Le (hd D) p → nm p + n ≤ nm D := by
  intro n
  induction n with
  | zero =>
    intro D hD h h'
    obtain h' | h' := h'
    · rw [← h']; exact nm_hd
    · exact (Lt.asymmY hp hD h ((hd_lt hD pp).1 h')).elim
  | succ n ih =>
    intro D hD h h'
    have ⟨h1, _⟩ := rep_spec hp pp (n := n + 1)
    have h2 : ¬ Lt D p := fun k => Lt.asymmY h1 hD h (lt_transY hD hp h1 k (lt_plus_leftY h1))
    cases e : isPrincipal D with
    | true =>
      rw [hd_prin e] at h'
      obtain rfl | h' := h'
      · exact (Lt.asymmY h1 hD h (lt_plus_leftY h1)).elim
      · exact (h2 h').elim
    | false =>
      obtain rfl | ⟨a, D', rfl⟩ := not_prin e
      · exact (not_lt_zero _ h).elim
      · obtain rfl | h' := h'
        · have := ih hD.plus.2.1 (lt_plus_plus_same.1 h) (plus_hd hD)
          simp only [nm]; omega
        · exact (h2 ((lt_plus_prin_iffY hD pp).2 h')).elim

/-- 和でない `u` の下の近似 -/
theorem PP.ap (pu : isPrincipal u = true) (h : PP k E u p) : Ap k E u (if p = .zero then .zero else rep p (k - nm p)) := by
  have H {z} (hz : In E u z) (h0 : z ≠ .zero) (k' : Lt p (hd z)) : k ≤ nm z :=
    Nat.le_trans (h.up _ ⟨wnf_hd hz.w, (hd_lt hz.w pu).2 hz.lt, K_hd hz.k⟩ (prin_hd hz.w h0) k') nm_hd
  split <;> rename_i h0
  · subst h0
    refine ⟨h.mem, Nat.zero_le _, fun z hz k' => ?_⟩
    have h1 : z ≠ .zero := by rintro rfl; exact Lt.irrefl _ k'
    exact H hz h1 (zero_lt (prin_ne (prin_hd hz.w h1)))
  · have pp := h.pr.resolve_left h0
    have hp := h.mem.w
    have ⟨h1, h2, h3, h4⟩ := rep_spec hp pp (n := k - nm p)
    have := h.le
    refine ⟨⟨h1, (hd_lt h1 pu).1 (h2.symm ▸ h.mem.lt), rep_K h.mem.k⟩, by rw [h4]; omega, fun z hz k' => ?_⟩
    by_cases k2 : Lt p (hd z)
    · exact H hz (by rintro rfl; exact not_lt_zero _ k') k2
    · have := rep_lt hp pp hz.w k' (le_of_not_ltY hp (wnf_hd hz.w) k2)
      omega

theorem pl_spec (hu : WNF (.plus a b)) (hK : K E a) (hk : nm a ≤ k) (h : Ap (k - 1) E b r) (h1 : 1 ≤ k) : Ap k E (.plus a b) (pl a r) := by
  have ⟨ha, hb, pa, hb0⟩ := hu.plus
  have hr := h.mem.w
  have key {z : Tm} (hz : In E (.plus a b) z) (k' : ¬ Lt z a) (h2 : z ≠ a) (h3 : ∀ z', z = .plus a z' → Lt r z') : k ≤ nm z := by
    obtain rfl | ⟨z', rfl, h4⟩ := btw hu hz.w hz.lt k'
    · exact (h2 rfl).elim
    · have := h.up z' ⟨hz.w.plus.2.1, h4, (K_plus.1 hz.k).2⟩ (h3 _ rfl)
      simp only [nm]; omega
  unfold pl; split <;> rename_i h0
  · subst h0
    exact ⟨⟨ha, lt_plus_leftY hu, hK⟩, hk, fun z hz k' => key hz (Lt.asymmY ha hz.w k') (fun e => Lt.irrefl _ (e ▸ k'))
      fun z' e => by subst e; exact zero_lt hz.w.plus.2.2.2⟩
  · have hW : WNF (.plus a r) := by
      refine mk_plus ha hr pa h0 (le_of_not_ltY ha (wnf_hd hr) fun k' => ?_)
      have := (lt_plus_prin_iffY hu (prin_hd hr h0)).2 k'
      have h5 := lt_of_lt_of_leY hu (wnf_hd hr) hr this (hd_le hr)
      exact Lt.irrefl _ (lt_transY hu hb hu (lt_transY hu hr hb h5 h.mem.lt) (lt_plus_rightY hu))
    have := h.le
    exact ⟨⟨hW, lt_plus_plus_same.2 h.mem.lt, K_plus.2 ⟨hK, h.mem.k⟩⟩, by simp only [nm]; omega,
      fun z hz k' => key hz (Lt.asymmY ha hz.w (lt_transY ha hW hz.w (lt_plus_leftY hW) k'))
        (fun e => Lt.asymmY ha hW (lt_plus_leftY hW) (e ▸ k')) fun z' e => by subst e; exact lt_plus_plus_same.1 k'⟩

/-! ### `cut` -/

theorem cut_prin (h : isPrincipal b = true) : cut x w b = if Lt w b then b else .zero := by cases b <;> first | rfl | cases h

/-- `r = cut x w c` の性質 -/
structure Cut (x w c r : Tm) : Prop where
  wf : WNF r
  head : r ≠ .zero → hd r = hd c ∧ ¬ Lt (hd c) w
  le : Le r c
  C : ∀ g d, inC c g d = true → inC r g d = true
  up : ∀ s, WNF s → Lt s c → sees x w s = true → Lt s r
  tr : ∀ z v, WNF z → Node v → v ∈ subs r → z.size < v.size → Lt z c → Lt z r

theorem Cut.refl (hc : WNF c) (h : ¬ Lt (hd c) w) : Cut x w c c :=
  ⟨hc, fun _ => ⟨rfl, h⟩, .inl rfl, fun _ _ h => h, fun _ _ h _ => h, fun _ _ _ _ _ _ h => h⟩

theorem Cut.zero (h : ∀ s, WNF s → Lt s c → sees x w s = true → False) : Cut x w c .zero where
  wf := .zero
  head h := (h rfl).elim
  le := by
    by_cases h0 : c = .zero
    · exact .inl h0.symm
    · exact .inr (zero_lt h0)
  C _ _ _ := inC_zero _ _
  up s h1 h2 h3 := (h s h1 h2 h3).elim
  tr _ _ _ hv h := by rw [List.mem_singleton.1 h] at hv; cases isNd_iff.2 hv

theorem cut_spec (hw : Node w) (ww : WNF w) (hx : WNF x) : ∀ {c}, WNF c → Cut x w c (cut x w c) := by
  have pw := hw.principal
  have hP {c} (hc : WNF c) (pc : isPrincipal c = true) : Cut x w c (cut x w c) := by
    rw [cut_prin pc]
    split <;> rename_i h
    · exact .refl hc (by rw [hd_prin pc]; exact Lt.asymmY ww hc h)
    · exact .zero fun s hs h1 h2 => sees_le hx hs ww h2 (lt_of_lt_of_leY hs hc ww h1 (le_of_not_ltY ww hc h))
  intro c
  induction c with
  | zero => intro _; exact .zero fun s _ h => (not_lt_zero _ h).elim
  | plus a b _ ih =>
    intro hc
    have ⟨ha, hb, pa, hb0⟩ := hc.plus
    have ih := ih hb
    rw [cut]
    by_cases h1 : sees x w a = true
    · rw [ite_eq_left h1]; exact .refl hc (sees_le hx ha ww h1)
    rw [ite_eq_right h1]
    have up {s : Tm} (hs : WNF s) (h2 : Lt s (.plus a b)) (h3 : sees x w s = true) : Lt s a ∨ ∃ s', s = .plus a s' ∧ Lt s' (cut x w b) := by
      by_cases h4 : Lt s a
      · exact .inl h4
      · obtain rfl | ⟨s', rfl, h5⟩ := btw hc hs h2 h4
        · exact (h1 h3).elim
        · exact .inr ⟨s', rfl, ih.up s' hs.plus.2.1 h5 (((sees_plus hs ww).1 h3).resolve_left h1)⟩
    split <;> rename_i h0
    · rw [h0] at up
      split <;> rename_i h2
      · refine ⟨ha, fun _ => ⟨hd_prin pa, Lt.asymmY ww ha h2⟩, .inr (lt_plus_leftY hc), fun g d h => by rw [inC_plus, Bool.and_eq_true] at h; exact h.1,
          fun s hs h3 h4 => ?_, fun z v hz _ hv h3 h4 => ?_⟩
        · obtain h | ⟨_, _, h⟩ := up hs h3 h4
          · exact h
          · exact (not_lt_zero _ h).elim
        · by_cases h5 : Lt z a
          · exact h5
          · have := size_le_of_mem_subs hv
            obtain rfl | ⟨s', rfl, h5⟩ := btw hc hz h4 h5
            · omega
            · simp only [Tm.size] at h3; omega
      · refine .zero fun s hs h3 h4 => ?_
        obtain h | ⟨_, _, h⟩ := up hs h3 h4
        · exact sees_le hx hs ww h4 (lt_of_lt_of_leY hs ha ww h (le_of_not_ltY ww ha h2))
        · exact not_lt_zero _ h
    · have ⟨h2, h3⟩ := ih.head h0
      have hW := mk_plus ha ih.wf pa h0 (h2.symm ▸ plus_hd hc)
      refine ⟨hW, fun _ => ⟨rfl, fun h => h3 (lt_of_le_of_ltY (wnf_hd hb) ha ww (plus_hd hc) h)⟩, ih.le.imp (congrArg _) lt_plus_plus_same.2,
        fun g d h => ?_, fun s hs h4 h5 => ?_, fun z v hz nv hv h4 h5 => ?_⟩
      · rw [inC_plus, Bool.and_eq_true] at h ⊢; exact ⟨h.1, ih.C g d h.2⟩
      · obtain h | ⟨s', rfl, h⟩ := up hs h4 h5
        · exact lt_transY hs ha hW h (lt_plus_leftY hW)
        · exact lt_plus_plus_same.2 h
      · by_cases h6 : Lt z a
        · exact lt_transY hz ha hW h6 (lt_plus_leftY hW)
        obtain rfl | ⟨s', rfl, h7⟩ := btw hc hz h5 h6
        · exact lt_plus_leftY hW
        obtain rfl | hv := List.mem_cons.1 hv
        · cases isNd_iff.2 nv
        obtain hv | hv := List.mem_append.1 hv
        · have := size_le_of_mem_subs hv
          simp only [Tm.size] at h4; omega
        · exact lt_plus_plus_same.2 (ih.tr s' v hz.plus.2.1 nv hv (by simp only [Tm.size] at h4; omega) h7)
  | _ => intro hc; exact hP hc rfl

/-! ### `ad` -/

/-- `g` を替えるには、中の節点の引数だけ見ればよい -/
theorem inC_args : ∀ {p}, inC p g d = true → (∀ v, v ∈ subs p → Node v → Lt (ar v) g → Lt (ar v) f) → inC p f d = true
  | .zero, _, _ => inC_zero _ _
  | .one, _, _ => inC_one _ _
  | .K _, _, _ => inC_K _ _ _
  | .plus a b, h, H => by
    rw [inC_plus, Bool.and_eq_true] at h ⊢
    exact ⟨inC_args h.1 fun v hv => H v (subs_plus_l hv), inC_args h.2 fun v hv => H v (subs_plus_r hv)⟩
  | .Om a, h, H => by rw [inC_om] at h ⊢; exact inC_args h fun v hv => H v (subs_om hv)
  | .Xi n a, h, H => inC_xi_iff.2 <| (inC_xi_iff.1 h).imp id fun h =>
    ⟨inC_args h.1 fun v hv => H v (subs_xi hv), H _ (self_mem_subs _) (.inl ⟨n, a, rfl⟩) h.2⟩
  | .Psi ξ π a, h, H => inC_psi_iff.2 <| (inC_psi_iff.1 h).imp id fun h =>
    ⟨inC_args h.1 fun v hv => H v (subs_psi_p hv), inC_args h.2.1 fun v hv => H v (subs_psi_s hv), inC_args h.2.2.1 fun v hv => H v (subs_psi_a hv),
      H _ (self_mem_subs _) (.inr ⟨ξ, π, a, rfl⟩) h.2.2.2⟩

theorem ad_prin (h : isPrincipal r = true) : ad w k r = if Lt r w ∨ k ≤ nm w then w else .plus r w := by
  cases r <;> first | rfl | cases h

/-- 上限が残るなら、`w` は上限より小さい -/
theorem cut_lt (hw : Node w) (ww : WNF w) (hx : WNF x) (hc : WNF c) (h : cut x w c ≠ .zero) : Lt w c := by
  cases pc : isPrincipal c with
  | true => rw [cut_prin pc] at h; exact Decidable.byContradiction fun k => h (ite_eq_right k)
  | false =>
    obtain rfl | ⟨a, b, rfl⟩ := not_prin pc
    · exact (h rfl).elim
    · exact lt_of_le_of_ltY ww hc.plus.1 hc (le_of_not_ltY hc.plus.1 ww ((cut_spec hw ww hx hc).head h).2) (lt_plus_leftY hc)

/-- `t = ad w k r` の性質 -/
structure Ad (x w : Tm) (k : Nat) (r t : Tm) : Prop where
  wf : WNF t
  h0 : t ≠ .zero
  head : t = w ∨ hd t = hd r ∧ ¬ Lt (hd r) w
  see : sees x w t = true
  le : nm t ≤ k
  C : ∀ g d, inC r g d = true → inC w g d = true → inC t g d = true
  sf : ∀ g g' d, inC r g d = true → Lt w d → (∀ v, v ∈ subs t → Node v → (∀ z, WNF z → z.size < v.size → Lt z r → Lt z t) → Lt (ar v) g → Lt (ar v) g') →
    inC t g' d = true
  up : ∀ D, WNF D → (∀ l, l ∈ fr x D → ¬ Lt l w → nm w ≤ nm l) → sees x w D = true → Lt t D → ¬ Lt r D → k ≤ nm D

theorem ad_spec (hw : Node w) (ww : WNF w) (wx : Lt w x) : ∀ {r k}, WNF r → nm r ≤ k → nm w ≤ k → sees x w r = false → Ad x w k r (ad w k r) := by
  have pw := hw.principal
  have hs := sees_self hw ww wx
  -- `t = w` となる場合
  have hW {r k} (hr : WNF r) (hk : nm w ≤ k) (h : Lt r w ∨ k ≤ nm w) : Ad x w k r w := by
    refine ⟨ww, prin_ne pw, .inl rfl, hs, hk, fun _ _ _ h => h, fun _ _ _ _ h _ => inC_of_lt_node hw h, fun D hD Hw h1 h2 h3 => ?_⟩
    obtain h | h := h
    · exact (h3 (lt_transY hr ww hD h h2)).elim
    · obtain ⟨l, h4, h5⟩ := (sees_iff hD ww hw.ne_zero).1 h1
      exact Nat.le_trans h (Nat.le_trans (Hw l h4 h5) (nm_subs (fr_spec h4).1))
  have hP {r k} (pr : isPrincipal r = true) (hr : WNF r) (hk' : nm r ≤ k) (hk : nm w ≤ k) : Ad x w k r (ad w k r) := by
    rw [ad_prin pr]
    split <;> rename_i h
    · exact hW hr hk h
    · obtain ⟨h1, h2⟩ := not_or.1 h; clear h
      have W := mk_plus hr ww pr (prin_ne pw) (by rw [hd_prin pw]; exact le_of_not_ltY hr ww h1)
      refine ⟨W, nofun, .inr ⟨(hd_prin pr).symm, by rwa [hd_prin pr]⟩, (sees_plus W ww).2 (.inr hs), by simp only [nm]; omega, fun g d h h' => by rw [inC_plus, h, h']; rfl,
        fun g g' d h h' H => ?_, fun D hD _ _ h3 h4 => (h4 (lt_transY hr W hD (lt_plus_leftY W) h3)).elim⟩
      rw [inC_plus, inC_of_lt_node hw h', Bool.and_true]
      exact inC_args h fun v hv nv => H v (subs_plus_l hv) nv fun z hz _ h3 => lt_transY hz hr W h3 (lt_plus_leftY W)
  intro r
  induction r with
  | zero => intro k hr _ hk _; exact hW hr hk (.inl (zero_lt (prin_ne pw)))
  | plus a b _ ih =>
    intro k hr hk' hk hsee
    have ⟨ha, hb, pa, hb0⟩ := hr.plus
    have h1 : sees x w a = false ∧ sees x w b = false := by
      constructor <;> refine Bool.eq_false_iff.2 fun k => Bool.false_ne_true (hsee ▸ (sees_plus hr ww).2 ?_)
      · exact .inl k
      · exact .inr k
    rw [ad]
    split <;> rename_i h
    · exact hW hr hk (h.imp (lt_plus_prin_iffY hr pw).2 id)
    · obtain ⟨h2, h3⟩ := not_or.1 h; clear h
      simp only [nm] at hk'
      have I := ih (k := k - 1) hb (by omega) (by omega) h1.2
      have W := mk_plus ha I.wf pa I.h0 (I.head.elim (fun e => by rw [e, hd_prin pw]; exact le_of_not_ltY ha ww h2) fun e => e.1 ▸ plus_hd hr)
      have := I.le
      refine ⟨W, nofun, .inr ⟨rfl, h2⟩, (sees_plus W ww).2 (.inr I.see), by simp only [nm]; omega, fun g d h h' => ?_, fun g g' d h h' H => ?_, fun D hD Hw h4 h5 h6 => ?_⟩
      · rw [inC_plus, Bool.and_eq_true] at h ⊢; exact ⟨h.1, I.C g d h.2 h'⟩
      · rw [inC_plus, Bool.and_eq_true] at h ⊢
        have key {z : Tm} (hz : WNF z) (h5 : Lt z (.plus a b)) (H : ∀ s', z = .plus a s' → Lt s' b → Lt s' (ad w (k - 1) b)) : Lt z (.plus a (ad w (k - 1) b)) := by
          by_cases h6 : Lt z a
          · exact lt_transY hz ha W h6 (lt_plus_leftY W)
          obtain rfl | ⟨s', rfl, h7⟩ := btw hr hz h5 h6
          · exact lt_plus_leftY W
          · exact lt_plus_plus_same.2 (H s' rfl h7)
        refine ⟨inC_args h.1 fun v hv nv => H v (subs_plus_l hv) nv fun z hz h4 h5 => key hz h5 fun s' e _ => ?_,
          I.sf g g' d h.2 h' fun v hv nv Hv => H v (subs_plus_r hv) nv fun z hz h4 h5 => key hz h5 fun s' e h7 => ?_⟩
        · have := size_le_of_mem_subs hv
          subst e; simp only [Tm.size] at h4; omega
        · subst e; exact Hv s' hz.plus.2.1 (by simp only [Tm.size] at h4; omega) h7
      · have h7 : ∃ D', D = .plus a D' ∧ ¬ Lt b D' := by
          obtain rfl | h7 := le_of_not_ltY hr hD h6
          · exact ⟨b, rfl, Lt.irrefl _⟩
          · obtain rfl | ⟨D', rfl, h8⟩ := btw hr hD h7 (Lt.asymmY ha hD (lt_transY ha W hD (lt_plus_leftY W) h5))
            · exact (Lt.asymmY ha W (lt_plus_leftY W) h5).elim
            · exact ⟨D', rfl, Lt.asymmY hD.plus.2.1 hb h8⟩
        obtain ⟨D', rfl, h7⟩ := h7
        have := I.up D' hD.plus.2.1 (fun l hl => Hw l (fr_mem_plus_r hl)) (((sees_plus hD ww).1 h4).resolve_left (by rw [h1.1]; nofun)) (lt_plus_plus_same.1 h5) h7
        simp only [nm]; omega
  | _ => intro k hr hk' hk _; exact hP rfl hr hk' hk

/-- `r < cut c` なら、直したものも `c` 未満 -/
theorem ad_lt (hw : Node w) (ww : WNF w) (wx : Lt w x) (hx : WNF x) : ∀ {c}, WNF c → ∀ {r k}, WNF r → nm r ≤ k → nm w ≤ k → sees x w r = false →
    Lt r (cut x w c) → Lt (ad w k r) c := by
  intro c
  induction c with
  | zero => intro _ r k _ _ _ _ h; exact (not_lt_zero _ h).elim
  | plus a b _ ih =>
    intro hc r k hr hk' hk hs h
    have I := ad_spec hw ww wx hr hk' hk hs
    have hl := cut_lt hw ww hx hc fun e => not_lt_zero _ (e ▸ h)
    obtain e | ⟨e, _⟩ := I.head
    · rwa [e]
    have ⟨ha, hb, pa, hb0⟩ := hc.plus
    by_cases h1 : Lt r a
    · exact lt_transY I.wf ha hc ((hd_lt I.wf pa).1 (e ▸ (hd_lt hr pa).2 h1)) (lt_plus_leftY hc)
    have C := cut_spec hw ww hx hc
    have h2 := lt_of_lt_of_leY hr C.wf hc h C.le
    rw [cut] at h
    obtain rfl | ⟨r', rfl, h3⟩ := btw hc hr h2 h1
    · rw [ite_eq_right (by rw [hs]; nofun)] at h
      split at h <;> rename_i h4
      · split at h
        · exact (Lt.irrefl _ h).elim
        · exact (not_lt_zero _ h).elim
      · rw [ad_prin pa] at e ⊢
        split
        · exact hl
        · exact lt_plus_plus_same.2 (cut_lt hw ww hx hb h4)
    · have h5 : sees x w a = false ∧ sees x w r' = false := by
        constructor <;> refine Bool.eq_false_iff.2 fun k => Bool.false_ne_true (hs ▸ (sees_plus hr ww).2 ?_)
        · exact .inl k
        · exact .inr k
      rw [ite_eq_right (by rw [h5.1]; nofun)] at h
      split at h <;> rename_i h4
      · split at h
        · exact (Lt.asymmY ha hr (lt_plus_leftY hr) h).elim
        · exact (not_lt_zero _ h).elim
      · simp only [nm] at hk'
        rw [ad]; split <;> rename_i h6
        · exact hl
        · have h7 := (not_or.1 h6).2; clear h6
          exact lt_plus_plus_same.2 (ih hb hr.plus.2.1 (by omega) (by omega) h5.2 (lt_plus_plus_same.1 h))
  | _ =>
    intro hc r k hr hk' hk hs h
    have I := ad_spec hw ww wx hr hk' hk hs
    have hl := cut_lt hw ww hx hc fun e => not_lt_zero _ (e ▸ h)
    obtain e | ⟨e, _⟩ := I.head
    · rwa [e]
    · have C := cut_spec hw ww hx hc
      exact (hd_lt I.wf rfl).1 (e ▸ (hd_lt hr rfl).2 (lt_of_lt_of_leY hr C.wf hc h C.le))

end CompactOCF.FS
