import CompactV2.FS.Step

/-! 一段の近似の繰り返し（`bel`）と、始まりの項（`obs`） -/

namespace CompactOCF.FS

open Tm W

variable {a b c d f g l p q r s t u v w x y z V X ζ : Tm} {i j k n m : Nat} {E : List (Tm × Tm)} {A : List (Tm × Tm) → Tm → Tm} {B : Tm → Tm}

/-! ### 条件を満たす項の部品 -/

/-- `z` の中に見えるものは条件を満たす -/
theorem K_self (hE : Gd E) (hz : WNF z) (h : K E z) (hl : l ∈ fr z z) : K E l := fun e he => by
  have hd := (hE.wnf e he).2
  by_cases k : Lt z e.2
  · exact inC_of_lt_node (fr_node hl) (lt_of_le_of_ltY (wnf_fr hz hl) hz hd (fr_leY hz hz hl) k)
  · exact fr_of_inC z (fun _ hv h1 h2 => h1 (lt_of_lt_of_leY (hz.of_mem_subs hv) hd hz h2 (le_of_not_ltY hz hd k))) (h e he) l hl

theorem In.self (hE : Gd E) (hu : WNF u) (hz : In E u z) (hl : l ∈ fr z z) : In E u l :=
  ⟨wnf_fr hz.w hl, lt_of_le_of_ltY (wnf_fr hz.w hl) hz.w hu (fr_leY hz.w hz.w hl) hz.lt, K_self hE hz.w hz.k hl⟩

/-- 目標の列の節点は、引数が条件の `g` 未満なら条件を満たす -/
theorem K_ch (hE : Gd E) (hz : WNF z) (h : K E z) (hn : Node z) (hc : Ch z y) (ha : ∀ e, e ∈ E → Lt (ar y) e.1) : K E y := fun e he => by
  have ⟨h1, h2⟩ := hE.wnf e he
  have wy := (hc.wnf hz).1
  by_cases k : Lt z e.2
  · by_cases hyz : y = z
    · exact hyz ▸ h e he
    · exact inC_le wy h1 h1 hz h2 (hc.mem hz hn hyz h1 fun _ => ha e he) (.inl rfl) (.inr k)
  · exact (hc.K (E := [e]) (fun f hf => by rw [List.mem_singleton.1 hf]; exact ⟨h1, h2⟩) hz (fun f hf => by rw [List.mem_singleton.1 hf]; exact h e he)
      fun f hf => by rw [List.mem_singleton.1 hf]; exact le_of_not_ltY hz h2 k).1 e (List.mem_singleton.2 rfl)

/-- 家族の節点の引数は、条件の `g` 未満 -/
theorem VI.ar_lt (hE : Gd E) (I : VI E u V) (hy : Node y) (wy : WNF y) (h : Fam V y) : ∀ e, e ∈ E → Lt (ar y) e.1 := fun e he => by
  have Y := nd hy wy
  have h1 := (hE.wnf e he).1
  have hs (h : Lt (ar y) (ar V)) : Lt (ar y) e.1 := lt_of_lt_of_leY Y.wa I.a h1 h (I.hg e he)
  obtain ⟨e1, h2 | h2⟩ | h2 := (Fam_iff I.n).1 h
  · exact hs h2
  · obtain ⟨n, b, rfl, _⟩ | ⟨ζ, x, b, rfl, _⟩ := I.tt
    · obtain ⟨m, p, rfl⟩ | ⟨ξ, π, p, rfl⟩ := hy
      · have h3 : p = b := h2.1
        subst h3; exact (Lt.irrefl _ h2.2).elim
      · exact (tg_ne_K wy n e1).elim
    · rw [h2.1]; exact I.hs _ _ _ rfl (fun h => not_lt_zero _ (by rw [show ix (Tm.Psi ζ x b) = ζ from rfl, h] at h2; exact h2.2)) e he
  · have hn := Fam_node h2
    exact hs (lt_of_le_of_ltY Y.wa (nd hn I.t).wa I.a (Fam_ar hn I.t Y.wa h2) (I.lo hn))

/-! ### 一段 -/

theorem step_spec (HA : ∀ E c, Gd E → Hu E c → c ≠ .zero → Ap (k - 1) E c (A E c)) (hE : Gd E) (hu : Hu E u) (ku : Kd u) (hd : ∀ e, e ∈ E → Le e.2 u)
    (hw : w = .zero ∨ Wn k E u w) : ∀ {V}, VI E u V →
    (step A k E u w V = .zero ∧ ∀ y, ¬ Cd k E u w V y) ∨ (St k E u w (step A k E u w V) ∧ ∀ y, Cd k E u w V y → Fam (step A k E u w V) y ∨ y = step A k E u w V) := by
  -- 一段目で見つかったとき
  have found {V r : Tm} (I : VI E u V) (h1 : St k E u w r) (h2 : tg r = tg V) (h3 : ∀ y, Cd k E u w V y → tg y = tg V → pr y V → pr y r ∨ y = r) :
      St k E u w r ∧ ∀ y, Cd k E u w V y → Fam r y ∨ y = r := by
    refine ⟨h1, fun y hy => ?_⟩
    obtain ⟨e, h⟩ | h := (Fam_iff I.n).1 hy.fam
    · exact (h3 y hy e h).imp (fun h => (Fam_iff h1.vi.n).2 (.inl ⟨e.trans h2.symm, h⟩)) id
    · exact .inl ((Fam_iff h1.vi.n).2 (.inr (h2 ▸ h)))
  intro V
  induction V with
  | Xi n b =>
    intro I
    have none (h : ∀ y, Cd k E u w (.Xi n b) y → tg y = .K n → pr y (.Xi n b) → False) : ∀ y, ¬ Cd k E u w (.Xi n b) y := fun y hy => h y hy hy.fam.1 hy.fam.2
    -- `Ξ_n(p)` では添字は引数と同じ
    have hpr {y : Tm} (hy : Cd k E u w (.Xi n b) y) (e : tg y = .K n) (h : pr y (.Xi n b)) : Lt (ar y) b := by
      obtain h | ⟨h1, h2⟩ := h
      · exact h
      · obtain ⟨m, p, rfl⟩ | ⟨ξ, π, p, rfl⟩ := hy.n
        · have h1 : p = b := h1
          subst h1; exact (Lt.irrefl _ h2).elim
        · exact (tg_ne_K hy.wf n e).elim
    rw [step]; split <;> rename_i h0
    · obtain ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ := stepA_spec HA hE hu ku hd hw I rfl rfl (by simp only [tg, nm, nOm]; omega) rfl
      · exact .inl ⟨h1, none fun y hy e h => h2 y hy e (hpr hy e h)⟩
      · exact .inr (found I h1 h2 fun y hy e h => h4 y hy e (hpr hy e h))
    · refine .inl ⟨rfl, none fun y hy e _ => ?_⟩
      have := hy.nm; have := nm_tg hy.n hy.wf
      rw [e] at this; simp only [nm, nOm] at this; omega
  | Psi ζ x b _ ih _ =>
    intro I
    have hr : isRegTerm x = true := by obtain ⟨_, _, h, _⟩ | ⟨_, _, _, h, hr, _⟩ := I.tt <;> cases h; exact hr
    -- 一段目に候補がないとき
    have next (h : ∀ y, Cd k E u w (.Psi ζ x b) y → tg y = x → pr y (.Psi ζ x b) → False) :
        (step A k E u w x = .zero ∧ ∀ y, ¬ Cd k E u w (.Psi ζ x b) y) ∨
        (St k E u w (step A k E u w x) ∧ ∀ y, Cd k E u w (.Psi ζ x b) y → Fam (step A k E u w x) y ∨ y = step A k E u w x) := by
      have H {y : Tm} (hy : Cd k E u w (.Psi ζ x b) y) : Cd k E u w x y :=
        { hy with fam := ((Fam_iff I.n).1 hy.fam).resolve_left fun h' => h y hy h'.1 h'.2 }
      by_cases hn : isNd x = true
      · have hn := isNd_iff.1 hn
        exact (ih (.of_ch hE hu.w hu.k hd I.ch hn)).imp (fun h => ⟨h.1, fun y hy => h.2 y (H hy)⟩) fun h => ⟨h.1, fun y hy => h.2 y (H hy)⟩
      · refine .inl ⟨?_, fun y hy => hn (isNd_iff.2 (Fam_node (H hy).fam))⟩
        cases x <;> first | rfl | exact (hn rfl).elim
    rw [step]
    dsimp only
    by_cases h0 : nm x + nOm x ≤ k
    · simp only [h0, ite_true]
      obtain ⟨h1, h2⟩ | ⟨h1, h2, h3, h4, h5⟩ := stepS_spec HA hE hu ku hd hw I h0 rfl
      · simp only [h1, ite_true]
        obtain ⟨h3, h4⟩ | ⟨h3, h4, h5, h6⟩ := stepA_spec HA hE hu ku hd hw I rfl rfl h0 rfl
        · simp only [show tg (Tm.Psi ζ x b) = x from rfl, show ar (Tm.Psi ζ x b) = b from rfl] at h3
          simp only [h3, ite_true]
          exact next fun y hy e h => h.elim (h4 y hy e) fun h => h2 y hy e h.1 h.2
        · have h7 := h3.vi.n.ne_zero
          simp only [show tg (Tm.Psi ζ x b) = x from rfl, show ar (Tm.Psi ζ x b) = b from rfl] at h7 h3 h4 h5 h6
          simp only [h7, ite_false]
          refine .inr (found I h3 h4 fun y hy e h => ?_)
          exact h.elim (h6 y hy e) fun h => (h2 y hy e h.1 h.2).elim
      · simp only [h1.vi.n.ne_zero, ite_false]
        refine .inr (found I h1 h2 fun y hy e h => ?_)
        obtain h | ⟨h6, h7⟩ := h
        · exact .inl (.inl (h3.symm ▸ h))
        · obtain h8 | h8 := h5 y hy e h6 h7
          · exact .inr (node_ext hy.n h1.vi.n hy.wf h1.wf (h2.trans e.symm) h8 (h6.trans h3.symm))
          · exact .inl (.inr ⟨h6.trans h3.symm, h8⟩)
    · simp only [h0, ite_false, ite_true]
      refine next fun y hy e _ => ?_
      have := hy.nm; have := nm_tg hy.n hy.wf
      rw [e] at this; omega
  | _ => intro I; have := isNd_iff.2 I.n; cases this

/-! ### 不変条件 -/

theorem Ch.nm_le (hx : WNF x) (h : Ch x y) : nm y ≤ nm x := by
  induction h with
  | refl => exact Nat.le_refl _
  | next h hy ih => have := nm_tg hy (h.wnf hx).1; omega

theorem rt_ge (hu : WNF u) : WNF (rt u) ∧ Le u (rt u) := (ch_rt u).wnf hu

theorem VI.rtEq (I : VI E u V) : rt V = rt u := (rt_node I.n).trans I.ch.rtEq

/-- `w` より大きくノルムが `k` 未満の節点には `w` が見え、目標の列の終わりが `u` と同じなら `V` の家族に入る -/
def J (k : Nat) (E : List (Tm × Tm)) (u V w : Tm) : Prop :=
  ∀ z, In E u z → Node z → Lt w z → nm z < k → (w = .zero ∨ Seen z w) ∧ (rt z = rt u → Fam V (st u z))

/-- 始まりの項 `w`（目標の列の終わりは `u` と同じ） -/
structure Wr (E : List (Tm × Tm)) (u w : Tm) : Prop where
  n : Node w
  i : In E u w
  r : rt w = rt u

/-- `w` より大きい、和でない小さい項には `w` が見える -/
theorem J.see (hu : WNF u) (h : J k E u V w) (hw : Wr E u w) (hz : In E u z) (pz : isPrincipal z = true) (h1 : Lt w z) (h2 : nm z < k) : Seen z w := by
  have ⟨wr, hr⟩ := rt_ge hu
  have h3 : ¬ Lt (rt w) u := by rw [hw.r]; exact not_lt_of_leY hu wr hr
  have ww := hw.i.w
  cases z with
  | zero | plus => cases pz
  | one => exact (hw.n.ne_zero (lt_oneY ww h1)).elim
  | K i => exact (h3 (CL_K hz.w hz.lt hu hw.n ww h1)).elim
  | Om c => exact CL_om hz.w hz.lt hu hw.n ww h1 h3
  | Xi => exact ((h _ hz (.inl ⟨_, _, rfl⟩) h1 h2).1).resolve_left hw.n.ne_zero
  | Psi => exact ((h _ hz (.inr ⟨_, _, _, rfl⟩) h1 h2).1).resolve_left hw.n.ne_zero

theorem nm_fr (pz : isPrincipal z = true) (wz : WNF z) (hl : l ∈ fr z z) : nm l + 1 ≤ nm z := by
  cases z with
  | zero | plus => cases pz
  | one | K => cases hl
  | Om c => rw [fr] at hl; have := nm_subs (fr_spec hl).1; simp only [nm]; omega
  | Xi => exact nm_leaf (.inl ⟨_, _, rfl⟩) wz hl
  | Psi => exact nm_leaf (.inr ⟨_, _, _, rfl⟩) wz hl

/-- `w` 以上の和でない項のノルムは、`w` のノルム以上（`w` 以外ならより大きい）か、`k` 以上 -/
theorem J.big (hE : Gd E) (hu : WNF u) (h : J k E u V w) (hw : Wr E u w) : ∀ {z}, In E u z → isPrincipal z = true → Lt w z → nm w + 1 ≤ nm z ∨ k ≤ nm z := by
  intro z
  induction z using size_induction with
  | h z ih =>
  intro hz pz h1
  refine (Nat.lt_or_ge (nm z) k).elim (fun h2 => .inl ?_) .inr
  obtain ⟨l, h3, h4⟩ := h.see hu hw hz pz h1 h2
  have h5 := nm_fr pz hz.w h3
  have hl := hz.self hE hu h3
  obtain rfl | h4 := le_of_not_ltY hl.w hw.i.w h4
  · exact h5
  · have := ih l (Nat.lt_of_le_of_ne (size_le_of_mem_subs (fr_spec h3).1) fun e => by
      have := eq_of_mem_subs_size (fr_spec h3).1 (Nat.le_of_eq e.symm); subst this; omega) hl (show Node l from fr_node h3).principal h4
    omega

theorem J.wn (hE : Gd E) (hu : WNF u) (h : J k E u V w) (hw : Wr E u w) (hk : nm w < k) : Wn k E u w :=
  ⟨hw.n, hw.i.w, hw.i.lt, hw.i.k, hk, fun l hl hn h1 => (le_of_not_ltY hl.w hw.i.w h1).elim (fun e => e ▸ Nat.le_refl _) fun h1 => by
    have := h.big hE hu hw hl hn.principal h1; omega⟩

/-- `w` で終わる場合 -/
theorem J.exit (hE : Gd E) (hu : WNF u) (h : J k E u V w) (hw : Wr E u w) (h1 : k ≤ nm w) (h2 : nm w ≤ k) : PP k E u w :=
  ⟨.inr hw.n.principal, hw.i, h2, fun z hz pz h3 => by have := h.big hE hu hw hz pz h3; omega⟩

theorem J.next (hE : Gd E) (hu : Hu E u) (I : VI E u V) (h : J k E u V w) (hw : w = .zero ∨ Wn k E u w) (R : St k E u w r) (hr : Lt w r)
    (hc : ∀ y, Cd k E u w V y → Fam r y ∨ y = r) : J k E u r r := fun z hz hn h1 h2 => by
  have wu := hu.w
  have ⟨wru, hru⟩ := rt_ge wu
  have hge {y : Tm} (h : rt y = rt u) : ¬ Lt (rt y) u := by rw [h]; exact not_lt_of_leY wu wru hru
  have ww : WNF w := hw.elim (fun h => h ▸ .zero) (·.wf)
  have rn := R.vi.n
  have rr := R.vi.rtEq
  have str : st u r = r := by
    rw [st_eq rn, ite_eq_right fun h => not_lt_of_leY wu R.vi.t (R.vi.ch.wnf wu).2 h.2]
  have key {z : Tm} (hz : In E u z) (hn : Node z) (h1 : Lt r z) (h2 : nm z < k) (h3 : rt z = rt u) : Fam r (st u z) := by
    have ⟨s1, s2, s3, s4⟩ := st_spec (u := u) hn hz.w
    have ⟨s5, s6⟩ := s1.wnf hz.w
    have hwz := lt_transY ww R.wf hz.w hr h1
    have hF := (h z hz hn hwz h2).2 h3
    have hwy := lt_of_lt_of_leY ww hz.w s5 hwz s6
    have hK := K_ch hE hz.w hz.k hn s1 (I.ar_lt hE s2 s5 hF)
    have hmem := s1.nm_le hz.w
    refine (hc _ ⟨s2, s5, s3 hz.lt, hK, by omega, s4 (hge h3), hF, (h _ ⟨s5, s3 hz.lt, hK⟩ s2 hwy (by omega)).1⟩).resolve_right fun e => ?_
    exact not_lt_of_leY hz.w s5 s6 (e ▸ h1)
  refine ⟨.inr ?_, key hz hn h1 h2⟩
  obtain h3 | h3 | h3 := CL hn hz.w hz.lt wu rn R.wf h1 (hge rr)
  · exact h3
  · exact (not_lt_of_leY hz.w ((st_spec (u := u) hn hz.w).1.wnf hz.w).1 ((st_spec (u := u) hn hz.w).1.wnf hz.w).2 (by rw [← h3, str]; exact h1)).elim
  · have ⟨s1, s2, s3, s4⟩ := st_spec (u := u) hn hz.w
    have s5 := (s1.wnf hz.w).1
    rw [str] at h3
    have h4 := key hz hn h1 h2 (by rw [← s1.rtEq, ← Fam_rt h3 rn, rr])
    exact (Fam_irrefl rn (Fam_trans R.vi.toVl ((nd s2 s5).vl s2) R.vi.toVl h4 h3)).elim

/-! ### 始まりの項 -/

/-- `V` の家族に入らない節点 -/
structure Ng (E : List (Tm × Tm)) (u V z : Tm) : Prop extends Wr E u z where
  f : ¬ Fam V (st u z)

theorem par_spec (hE : Gd E) (hu : WNF u) (hz : In E u z) : par z = .zero ∨ Node (par z) ∧ In E u (par z) :=
  mx_mem.imp id fun h => ⟨fr_node h, hz.self hE hu h⟩

/-- 家族に入らない節点の最大のもの -/
theorem obs_spec (hE : Gd E) (hu : WNF u) (I : VI E u V) : ∀ {n f}, f.size ≤ n → (f = .zero ∨ Node f ∧ In E u f) → (∀ z, Ng E u V z → Le z f) →
    (obs u V n f = .zero ∨ Ng E u V (obs u V n f)) ∧ ∀ z, Ng E u V z → Le z (obs u V n f) := by
  intro n
  induction n with
  | zero => intro f h; exact absurd (Nat.lt_of_lt_of_le f.size_pos h) (Nat.lt_irrefl _)
  | succ n ih =>
    intro f h h1 h2
    rw [obs]
    split <;> rename_i h3
    · have hf := isNd_iff.1 h3
      have hi := (h1.resolve_left hf.ne_zero).2
      rw [I.rtEq]
      split <;> rename_i h4
      · exact ⟨.inr ⟨⟨hf, hi, h4.1⟩, h4.2⟩, h2⟩
      · refine ih ?_ (par_spec hE hu hi) fun z hz => ?_
        · have : (par f).size < f.size := mx_mem.elim (fun e => by rw [show par f = .zero from e]; have := hf.size; simp only [Tm.size]; have := (ar f).size_pos; omega) (size_leaf hf)
          omega
        · have ⟨wru, hru⟩ := rt_ge hu
          have hr : ¬ Lt (rt z) u := by rw [hz.r]; exact not_lt_of_leY hu wru hru
          have hS (h : rt f = rt u ∧ ¬ Fam V (st u f)) : Le z (par f) := (h4 h).elim
          have ⟨s1, s2, _⟩ := st_spec (u := u) hz.n hz.i.w
          have ⟨t1, t2, _⟩ := st_spec (u := u) hf hi.w
          have Z := (nd s2 (s1.wnf hz.i.w).1).vl s2
          have T := (nd t2 (t1.wnf hi.w).1).vl t2
          obtain e | hl := h2 z hz
          · subst e; exact hS ⟨hz.r, hz.f⟩
          · obtain ⟨l, h5, h6⟩ | h5 | h5 := CL hf hi.w hi.lt hu hz.n hz.i.w hl hr
            · have wl := wnf_fr hi.w h5
              exact le_transY hz.i.w wl (wnf_mx fun _ => wnf_fr hi.w) (le_of_not_ltY wl hz.i.w h6) (le_mx (fun _ => wnf_fr hi.w) h5)
            · exact hS ⟨by rw [← t1.rtEq, ← h5, s1.rtEq]; exact hz.r, h5 ▸ hz.f⟩
            · exact hS ⟨by rw [← t1.rtEq, ← Fam_rt h5 s2, s1.rtEq]; exact hz.r, fun h => hz.f (Fam_trans I.toVl T Z h h5)⟩
    · refine ⟨.inl rfl, fun z hz => ?_⟩
      have := h1.resolve_right fun h => h3 (isNd_iff.2 h.1)
      exact this ▸ h2 z hz

theorem obs_J (hu : WNF u) (I : VI E u V) (h : w = .zero ∨ Ng E u V w) (h1 : ∀ z, Ng E u V z → Le z w) : J k E u V w := fun z hz hn hl _ => by
  have ww : WNF w := h.elim (· ▸ .zero) (·.i.w)
  have hF (h2 : rt z = rt u) : Fam V (st u z) := by
    by_cases h3 : Fam V (st u z)
    · exact h3
    · exact (not_lt_of_leY hz.w ww (h1 z ⟨⟨hn, hz, h2⟩, h3⟩) hl).elim
  refine ⟨h.imp id fun hw => ?_, hF⟩
  have ⟨wru, hru⟩ := rt_ge hu
  have ⟨s1, s2, _⟩ := st_spec (u := u) hw.n ww
  have ⟨t1, t2, _⟩ := st_spec (u := u) hn hz.w
  have W := (nd s2 (s1.wnf ww).1).vl s2
  have Z := (nd t2 (t1.wnf hz.w).1).vl t2
  obtain h5 | h5 | h5 := CL hn hz.w hz.lt hu hw.n ww hl (by rw [hw.r]; exact not_lt_of_leY hu wru hru)
  · exact h5
  · exact (hw.f (h5 ▸ hF (by rw [← t1.rtEq, ← h5, s1.rtEq]; exact hw.r))).elim
  · exact (hw.f (Fam_trans I.toVl Z W (hF (by rw [← t1.rtEq, ← Fam_rt h5 s2, s1.rtEq]; exact hw.r)) h5)).elim

/-! ### `bel` -/

variable (HA : ∀ E c, Gd E → Hu E c → c ≠ .zero → Ap (k - 1) E c (A E c)) (hE : Gd E) (hu : Hu E u) (ku : Kd u) (hd : ∀ e, e ∈ E → Le e.2 u)
  -- 家族が尽きたとき
  (HL : ∀ V w, VI E u V → (w = .zero ∨ Wr E u w ∧ nm w < k) → J k E u V w → (∀ z, In E u z → Node z → Lt w z → nm z < k → rt z ≠ rt u) → PP k E u (last A B k E w (rt u)))
include HA hE hu ku hd HL

theorem bel_spec : ∀ {n V w}, VI E u V → J k E u V w → (w = .zero ∨ Wr E u w) → nm w ≤ k → k ≤ n + nm w → 1 ≤ k → PP k E u (bel A B k E u n V w) := by
  have hexit {V w : Tm} (h : J k E u V w) (hw : w = .zero ∨ Wr E u w) (h1 : k ≤ nm w) (h2 : nm w ≤ k) (h3 : 1 ≤ k) : PP k E u w :=
    h.exit hE hu.w (hw.resolve_left fun e => by subst e; exact absurd (Nat.le_trans h3 h1) (Nat.not_lt_zero _)) h1 h2
  intro n
  induction n with
  | zero => intro V w I h hw h1 h2 h3; rw [bel]; exact hexit h hw (by omega) h1 h3
  | succ n ih =>
    intro V w I h hw h1 h2 h3
    rw [bel]
    split <;> rename_i h4
    · exact hexit h hw h4 h1 h3
    have h4 := Nat.lt_of_not_le h4
    have hw' : w = .zero ∨ Wn k E u w := hw.imp id fun hw => h.wn hE hu.w hw h4
    dsimp only
    obtain ⟨h5, h6⟩ | ⟨h5, h6⟩ := step_spec HA hE hu ku hd hw' I
    · rw [ite_eq_left h5, I.rtEq]
      refine HL V w I (hw.imp id fun h => ⟨h, h4⟩) h fun z hz hn h7 h8 h9 => h6 (st u z) ?_
      have ⟨s1, s2, s3, s4⟩ := st_spec (u := u) hn hz.w
      have ⟨s5, s6⟩ := s1.wnf hz.w
      have ⟨wru, hru⟩ := rt_ge hu.w
      have hF := (h z hz hn h7 h8).2 h9
      have hK := K_ch hE hz.w hz.k hn s1 (I.ar_lt hE s2 s5 hF)
      have := s1.nm_le hz.w
      have ww : WNF w := hw.elim (fun h => h ▸ .zero) (·.i.w)
      exact ⟨s2, s5, s3 hz.lt, hK, by omega, s4 (by rw [h9]; exact not_lt_of_leY hu.w wru hru), hF,
        (h _ ⟨s5, s3 hz.lt, hK⟩ s2 (lt_of_lt_of_leY ww hz.w s5 h7 s6) (by omega)).1⟩
    · generalize step A k E u w V = r at *
      rw [ite_eq_right h5.vi.n.ne_zero]
      have hr : Lt w r ∧ nm w < nm r := by
        refine hw'.elim (fun e => ?_) fun hw' => ?_
        · subst e; exact ⟨zero_lt h5.vi.n.ne_zero, nm_pos h5.vi.n.ne_zero⟩
        · obtain ⟨l, h7, h8⟩ := h5.see.resolve_left hw'.n.ne_zero
          have h9 := nm_leaf h5.vi.n h5.wf h7
          have wl := wnf_fr h5.wf h7
          have hl : In E u r := ⟨h5.wf, h5.lt, h5.K⟩
          have := hw'.H l (hl.self hE hu.w h7) (fr_node h7) h8
          exact ⟨lt_of_le_of_ltY hw'.wf wl h5.wf (le_of_not_ltY wl hw'.wf h8) (leaf_lt h5.vi.n h5.wf ((mem_fr_self h5.vi.n h5.wf).1 h7)), by omega⟩
      exact ih h5.vi (h.next hE hu I hw' h5 hr.1 h6) (.inr ⟨h5.vi.n, ⟨h5.wf, h5.lt, h5.K⟩, h5.vi.rtEq⟩) h5.nm (by omega) h3

/-- `V` の家族の近似 -/
theorem core_spec (I : VI E u V) (h1 : 1 ≤ k) (hf : f = .zero ∨ Node f ∧ In E u f) (h : ∀ z, Ng E u V z → Le z f)
    (HB : ∀ v, Node v → In E u v → obs u V f.size f = v → PP k E v (B v)) : PP k E u (core A B k E u V f) := by
  have ⟨h2, h3⟩ := obs_spec hE hu.w I (Nat.le_refl _) hf h
  have hJ := obs_J (k := k) hu.w I h2 h3
  unfold core
  dsimp only
  split <;> rename_i h4
  · have hw := h2.resolve_left fun e => by rw [e] at h4; exact Nat.not_lt_zero _ h4
    have P := HB _ hw.n hw.i rfl
    refine ⟨P.pr, ⟨P.mem.w, lt_transY P.mem.w hw.i.w hu.w P.mem.lt hw.i.lt, P.mem.k⟩, P.le, fun z hz pz h5 => ?_⟩
    obtain h6 | h6 | h6 := triY hz.w hw.i.w
    · exact P.up z ⟨hz.w, h6, hz.k⟩ pz h5
    · rw [h6]; exact Nat.le_of_lt h4
    · have := hJ.big hE hu.w hw.toWr hz pz h6; omega
  · exact bel_spec HA hE hu ku hd HL I hJ (h2.imp id (·.toWr)) (Nat.le_of_not_lt h4) (Nat.le_add_right _ _) h1

end CompactOCF.FS
