import CompactV2.FS.Bel

/-! 家族が尽きたときの近似（`tower`・`lim`・`last`） -/

namespace CompactOCF.FS

open Tm W

variable {a b c d f g l p q r s t u v w x y z V X ζ : Tm} {i j k n m : Nat} {E : List (Tm × Tm)} {A : List (Tm × Tm) → Tm → Tm} {B : Tm → Tm}

/-! ### `Ω` の塔 -/

theorem In.hd (hz : In E u z) (pu : isPrincipal u = true) : In E u (hd z) := ⟨wnf_hd hz.w, (hd_lt hz.w pu).2 hz.lt, K_hd hz.k⟩

theorem In.om (hu : WNF u) (hz : In E u (.Om c)) : In E u c := ⟨hz.w.om.1, lt_transY hz.w.om.1 hz.w hu hz.w.om.2.2 hz.lt, K_om.1 hz.k⟩

theorem In.psi (hE : Gd E) (hu : WNF u) (hz : In E u (.Psi .zero (.Om c) b)) : In E u c := by
  have wc := hz.w.psiOm.1
  have hc := FWOrder.cx hz.w
  refine ⟨wc, lt_transY wc hz.w hu hc hz.lt, fun e he => ?_⟩
  obtain h | h := inC_psi_iff.1 (hz.k e he)
  · exact inC_of_lt (hE.wnf e he).2 wc (lt_transY wc hz.w (hE.wnf e he).2 hc h)
  · exact (inC_om _ _ _).symm.trans h.1

theorem tow_spec (hs : WNF s) (h : WNF (.Om s)) : ∀ n, WNF (tow s n) ∧ WNF (.Om (tow s n)) ∧ Le s (tow s n) ∧ nm (tow s n) = nm s + n
  | 0 => ⟨hs, h, .inl rfl, rfl⟩
  | n + 1 => by
    have ⟨h1, h2, h3, h4⟩ := tow_spec hs h n
    exact ⟨h2, wnf_om h2 nofun rfl, le_transY hs h1 h2 h3 (.inr h2.om.2.2), by simp only [tow, nm, h4]; omega⟩

theorem nm_succ_prin (pv : isPrincipal v = true) : nm (succT v) ≤ max (nm v) 2 := by
  cases v <;> first | exact Nat.le_refl _ | cases pv

theorem fix_succ (hu : WNF u) (hf : omegaFixed u = true) (hv : WNF v) (h : Lt v u) : Lt (succT v) u :=
  (succT_leY hv hu h).resolve_left fun e => by
    subst e
    cases v <;> cases hf

/-- `v` の上の塔 -/
theorem tower_spec (hE : Gd E) (hu : WNF u) (hfu : omegaFixed u = true) (h1 : 1 ≤ k) (hv : v = .zero ∨ isPrincipal v = true ∧ In E u v ∧ nm v ≤ k)
    (hf : ∀ z, In E u z → omegaFixed z = true → nm z < k → Le z v)
    (hg : v ≠ .zero → ∀ z, In E u z → isPrincipal z = true → Lt v z → nm z < k → nm v ≤ nm z ∧ 2 ≤ nm z) : PP k E u (tower k v) := by
  have pu := fixed_prin hfu
  have wv : WNF v := hv.elim (· ▸ .zero) (·.2.1.w)
  have hvu : Lt v u := hv.elim (fun h => h ▸ zero_lt (prin_ne pu)) (·.2.1.lt)
  have ws := succT_WNF wv
  have wO := wv.om_succT
  have hsu := fix_succ hu hfu wv hvu
  -- `v + 1` 以上の項のノルム
  have base {c : Tm} (hc : In E u c) (h2 : nm c < nm (succT v)) (h3 : nm c < k) : Lt c (succT v) := by
    by_cases hv0 : v = .zero
    · subst hv0
      have : nm c < 1 := h2
      by_cases h : c = .zero
      · rw [h]; exact zero_lt nofun
      · have := nm_pos h; omega
    have pv := (hv.resolve_left hv0).1
    refine Decidable.byContradiction fun h4 => ?_
    have hvc : Lt v c := lt_of_lt_of_leY wv ws hc.w (lt_succT v) (le_of_not_ltY hc.w ws h4)
    have hc0 : c ≠ .zero := by rintro rfl; exact not_lt_zero _ hvc
    have h5 := nm_succ_prin pv
    have h6 := nm_hd (x := c)
    by_cases h7 : Lt v (hd c)
    · have := hg hv0 _ (hc.hd pu) (prin_hd hc.w hc0) h7 (by omega); omega
    · have h8 := le_antisymmY (wnf_hd hc.w) wv (le_of_not_ltY wv (wnf_hd hc.w) h7) (le_of_not_ltY (wnf_hd hc.w) wv fun k => Lt.asymmY wv hc.w hvc ((hd_lt hc.w pv).1 k))
      cases c with
      | plus a b =>
        have h8 : a = v := h8
        subst h8
        have := nm_pos hc.w.plus.2.2.2
        simp only [nm] at h2; omega
      | _ => exact Lt.irrefl _ (show Lt v v from h8 ▸ hvc)
  have below : ∀ n {c}, In E u c → nm c < nm (succT v) + n → nm c < k → Lt c (tow (succT v) n) := by
    intro n
    induction n with
    | zero => intro c hc h2 h3; exact base hc h2 h3
    | succ n ih =>
      intro c hc h2 h3
      have ⟨wT, wOT, hsT, _⟩ := tow_spec ws wO n
      refine (hd_lt hc.w rfl).1 ?_
      by_cases hc0 : c = .zero
      · subst hc0; exact zero_lt nofun
      have hz := hc.hd pu
      have hzn := nm_hd (x := c)
      have T0 : tow (succT v) n ≠ .zero := wOT.om.2.1
      have pz := prin_hd hc.w hc0
      generalize hd c = z at *
      obtain rfl | hfz | ⟨e, rfl⟩ | ⟨e, b, rfl⟩ := prin_cases hz.w pz
      · exact lt_of_le_of_ltY .one wT wOT (one_leY wT T0) wOT.om.2.2
      · have h4 := hf z hz hfz (by omega)
        refine (lt_fix_om hz.w hfz wT).2 (lt_of_le_of_ltY hz.w wv wT h4 (lt_of_lt_of_leY wv ws wT (lt_succT v) hsT))
      · have he := hz.om hu
        simp only [nm] at hzn
        exact (lt_om_iffY he.w wT).2 (ih he (by omega) (by omega))
      · have he := hz.psi hE hu
        simp only [nm, nOm] at hzn
        exact lt_transY hz.w hz.w.psi.piF wOT (lt_psi_targetY hz.w) ((lt_om_iffY he.w wT).2 (ih he (by omega) (by omega)))
  have mem : ∀ n, In E u (tow (succT v) n) := by
    have Kv : K E (succT v) := fun e he => inC_succT (hv.elim (fun h => h ▸ inC_zero _ _) (·.2.1.k e he))
    intro n
    induction n with
    | zero => exact ⟨ws, hsu, Kv⟩
    | succ n ih => exact ⟨(tow_spec ws wO n).2.1, (lt_om_fix hu hfu (tow_spec ws wO n).2.1).2 ih.lt, K_om.2 ih.k⟩
  have fin (n : Nat) (hn : nm (succT v) + n = k) (pr : isPrincipal (tow (succT v) n) = true) : PP k E u (tow (succT v) n) :=
    ⟨.inr pr, mem n, by rw [(tow_spec ws wO n).2.2.2]; omega, fun z hz _ h => Decidable.byContradiction fun h2 =>
      Lt.asymmY (mem n).w hz.w h (below n hz (by omega) (by omega))⟩
  unfold tower
  split <;> rename_i h0
  · subst h0
    refine fin (k - 1) (by simp only [succT, nm]; omega) ?_
    cases k - 1 <;> rfl
  · obtain ⟨pv, hv, hk⟩ := hv.resolve_left h0
    split <;> rename_i h2
    · refine ⟨.inr pv, hv, hk, fun z hz _ h => Decidable.byContradiction fun h3 => ?_⟩
      exact not_lt_of_leY ws hz.w (succT_leY wv hz.w h) (base hz (by omega) (by omega))
    · refine fin (k - nm (succT v)) (by omega) ?_
      cases h3 : k - nm (succT v) with
      | zero => omega
      | succ n => rfl

/-! ### `Ω_c` の下 -/

theorem fixl_spec : ∀ {c}, WNF c → WNF (fixl c) ∧ (fixl c = .zero ∨ omegaFixed (fixl c) = true) ∧ Le (fixl c) c ∧ (fixl c).size ≤ c.size ∧
    (∀ g d, WNF d → inC c g d = true → inC (fixl c) g d = true) ∧ ∀ z, WNF z → omegaFixed z = true → Le z c → Le z (fixl c)
  | .zero, _ | .one, _ => ⟨.zero, .inl rfl, zero_le, Nat.le_refl _, fun _ _ _ _ => inC_zero _ _, fun z wz hf h => by
    obtain rfl | h := h
    · cases hf
    · first | exact (not_lt_zero _ h).elim | (rw [lt_oneY wz h] at hf; cases hf)⟩
  | .K n, h => ⟨h, .inr rfl, .inl rfl, Nat.le_refl _, fun _ _ _ h => h, fun _ _ _ h => h⟩
  | .Xi n a, h => ⟨h, .inr rfl, .inl rfl, Nat.le_refl _, fun _ _ _ h => h, fun _ _ _ h => h⟩
  | .plus a b, h => by
    have ⟨h1, h2, h3, h4, h5, h6⟩ := fixl_spec h.plus.1
    refine ⟨h1, h2, le_transY h1 h.plus.1 h h3 (.inr (lt_plus_leftY h)), by simp only [fixl, Tm.size]; omega,
      fun g d hd h => h5 g d hd (by rw [inC_plus, Bool.and_eq_true] at h; exact h.1), fun z wz hf hz => h6 z wz hf ?_⟩
    obtain rfl | hz := hz
    · cases hf
    · exact (lt_plus_prin h wz (fixed_prin hf)).1 hz
  | .Om c, h => by
    have ⟨h1, h2, h3, h4, h5, h6⟩ := fixl_spec h.om.1
    refine ⟨h1, h2, le_transY h1 h.om.1 h h3 (.inr h.om.2.2), by simp only [fixl, Tm.size]; omega, fun g d hd h => h5 g d hd (by rwa [inC_om] at h), fun z wz hf hz => h6 z wz hf ?_⟩
    obtain rfl | hz := hz
    · cases hf
    · exact .inr ((lt_fix_om wz hf h.om.1).1 hz)
  | .Psi ξ π a, h => by
    obtain ⟨c, rfl, rfl⟩ | h' := h.shape
    · have wc := h.psiOm.1
      have ⟨h1, h2, h3, h4, h5, h6⟩ := fixl_spec wc
      have hc := FWOrder.cx h
      refine ⟨h1, h2, le_transY h1 wc h h3 (.inr hc), by show (fixl c).size ≤ _; simp only [Tm.size]; omega, fun g d hd h' => h5 g d hd ?_, fun z wz hf hz => h6 z wz hf ?_⟩
      · obtain h' | h' := inC_psi_iff.1 h'
        · exact inC_of_lt hd wc (lt_transY wc h hd hc h')
        · exact (inC_om _ _ _).symm.trans h'.1
      · obtain rfl | hz := hz
        · cases hf
        · exact .inr ((lt_fix_psi wz hf h).1 hz)
    · have e : fixl (.Psi ξ π a) = .Psi ξ π a := by
        have hf := (IsOF.psi h (notOm_of_shape h')).fixed
        obtain ⟨_, _, rfl⟩ | ⟨_, _, _, rfl, _⟩ := h' <;> rw [fixl, ite_eq_left hf] <;> nofun
      rw [e]
      exact ⟨h, .inr (IsOF.psi h (notOm_of_shape h')).fixed, .inl rfl, Nat.le_refl _, fun _ _ _ h => h, fun _ _ _ h => h⟩

/-- 不動点が `x` 以下しか無い項のノルム -/
theorem nm_fixl (wx : WNF x) (hf : omegaFixed x = true) : ∀ {t}, WNF t → (∀ z, WNF z → omegaFixed z = true → Le z t → Le z x) → ¬ Lt t x →
    nm x ≤ nm t ∧ (isPrincipal t = true → t ≠ x → nm x + 1 ≤ nm t) := by
  have px := fixed_prin hf
  have x0 := prin_ne px
  have hP {t : Tm} (wt : WNF t) (ht : omegaFixed t = true) (h : ∀ z, WNF z → omegaFixed z = true → Le z t → Le z x) (h1 : ¬ Lt t x) :
      nm x ≤ nm t ∧ (isPrincipal t = true → t ≠ x → nm x + 1 ≤ nm t) := by
    have := (h t wt ht (.inl rfl)).resolve_right h1
    subst this; exact ⟨Nat.le_refl _, fun _ h => (h rfl).elim⟩
  intro t
  induction t using size_induction with
  | h t ih =>
  intro wt h h1
  cases pt : isPrincipal t with
  | false =>
    obtain rfl | ⟨a, b, rfl⟩ := not_prin pt
    · exact (h1 (zero_lt x0)).elim
    · have := (ih a (by simp only [Tm.size]; omega) wt.plus.1 (fun z wz hz hl => h z wz hz (le_transY wz wt.plus.1 wt hl (.inr (lt_plus_leftY wt)))) fun k => h1 ((lt_plus_prin_iffY wt px).2 k)).1
      exact ⟨by simp only [nm]; omega, nofun⟩
  | true =>
    obtain rfl | ht | ⟨e, rfl⟩ | ⟨e, b, rfl⟩ := prin_cases wt pt
    · exact ((one_leY wx x0).elim (fun e => by subst e; cases hf) h1).elim
    · exact pt ▸ hP wt ht h h1
    · have := (ih e (by simp only [Tm.size]; omega) wt.om.1 (fun z wz hz hl => h z wz hz (le_transY wz wt.om.1 wt hl (.inr wt.om.2.2))) fun k => h1 ((lt_om_fix wx hf wt).2 k)).1
      exact ⟨by simp only [nm]; omega, fun _ _ => by simp only [nm]; omega⟩
    · have we := wt.psiOm.1
      have := (ih e (by simp only [Tm.size]; omega) we (fun z wz hz hl => h z wz hz (le_transY wz we wt hl (.inr (FWOrder.cx wt)))) fun k =>
        h1 (lt_transY wt wt.psi.piF wx (lt_psi_targetY wt) ((lt_om_fix wx hf wt.psi.piF).2 k))).1
      exact ⟨by simp only [nm, nOm]; omega, fun _ _ => by simp only [nm, nOm]; omega⟩

/-- `Ω_a`（`a < c`）は、`Ω_c` と `Ψ^0_{Ω_c}(b)` より小さい -/
theorem omOf_lt_u (hu : WNF u) (hu' : u = .Om c ∨ u = .Psi .zero (.Om c) b) (ha : WNF a) (h : Lt a c) : Lt (omOf a) u := by
  obtain rfl | rfl := hu'
  · exact omOf_lt_om ha hu h
  · unfold omOf; split
    · exact lt_of_le_of_ltY .one hu.psiOm.1 hu (one_leY hu.psiOm.1 hu.psi.piF.om.2.1) (FWOrder.cx hu)
    · split
      · exact lt_transY ha hu.psiOm.1 hu h (FWOrder.cx hu)
      · exact (lt_om_psiY hu).2 h

theorem lim_spec (HA : ∀ E c, Gd E → Hu E c → c ≠ .zero → Ap (k - 1) E c (A E c)) (hE : Gd E) (hu : Hu E u) (h1 : 1 ≤ k)
    (hu' : u = .Om c ∨ ∃ b, u = .Psi .zero (.Om c) b) (hc : ∀ z, In E u z → tg z = .Om c → k ≤ nm z)
    (HB : In E u (fixl c) → omegaFixed (fixl c) = true → PP k E (fixl c) (B (fixl c))) : PP k E u (lim A B k E c) := by
  have wO : WNF (.Om c) := hu'.elim (fun h => h ▸ hu.w) fun ⟨b, h⟩ => (h ▸ hu.w).psi.piF
  have huO : Le u (.Om c) := hu'.elim .inl fun ⟨b, h⟩ => .inr (h ▸ lt_psi_targetY (h ▸ hu.w))
  have hcu : Lt c u := hu'.elim (fun h => h ▸ wO.om.2.2) fun ⟨b, h⟩ => h ▸ FWOrder.cx (h ▸ hu.w)
  have wc := wO.om.1
  have kc : K E c := by
    obtain rfl | ⟨b, rfl⟩ := hu'
    · exact K_om.1 hu.k
    · intro e he
      obtain h | h := inC_psi_iff.1 (hu.k e he)
      · exact inC_of_lt (hE.wnf e he).2 wc (lt_transY wc hu.w (hE.wnf e he).2 hcu h)
      · exact (inC_om _ _ _).symm.trans h.1
  have ⟨wx, x1, x2, _, x3, x4⟩ := fixl_spec wc
  have hx : In E u (fixl c) := ⟨wx, lt_of_le_of_ltY wx wc hu.w x2 hcu, fun e he => x3 _ _ (hE.wnf e he).2 (kc e he)⟩
  have fixc {z : Tm} (wz : WNF z) (hf : omegaFixed z = true) (h : Lt z u) : Lt z c := (lt_fix_om wz hf wc).1 (lt_of_lt_of_leY wz hu.w wO h huO)
  -- `u` 未満の不動点は `fixl c` 以下
  have hfx {z : Tm} (hz : In E u z) (y : Tm) (wy : WNF y) (hf : omegaFixed y = true) (h : Le y z) : Le y (fixl c) :=
    x4 y wy hf (.inr (fixc wy hf (lt_of_le_of_ltY wy hz.w hu.w h hz.lt)))
  unfold lim
  dsimp only
  generalize fixl c = x at *
  split <;> rename_i h0
  · have xf := x1.resolve_left h0.1
    split <;> rename_i h2
    · refine ⟨.inr (fixed_prin xf), hx, h2, fun z hz pz h => ?_⟩
      have := (nm_fixl wx xf hz.w (hfx hz) (Lt.asymmY wx hz.w h)).2 pz fun e => Lt.irrefl _ (e ▸ h)
      omega
    · have P := HB hx xf
      refine ⟨P.pr, ⟨P.mem.w, lt_transY P.mem.w wx hu.w P.mem.lt hx.lt, P.mem.k⟩, P.le, fun z hz pz h => ?_⟩
      by_cases h3 : Lt z x
      · exact P.up z ⟨hz.w, h3, hz.k⟩ pz h
      · have := (nm_fixl wx xf hz.w (hfx hz) h3).1; omega
  · have P := HA E c hE ⟨wc, kc, fun h => lt_transY wc hu.w .om_one hcu (hu.e h)⟩ wO.om.2.1
    generalize A E c = r at *
    have wr := P.mem.w
    have := P.le
    have := nm_omOf (c := r)
    refine ⟨.inr prin_omOf, ⟨wnf_omOf wr, hu'.elim (fun h => omOf_lt_u (b := .zero) hu.w (.inl h) wr P.mem.lt) fun ⟨b, h⟩ => omOf_lt_u hu.w (.inr h) wr P.mem.lt,
      fun e he => inC_omOf (P.mem.k e he)⟩, by omega, fun z hz pz h => ?_⟩
    have ⟨l1, l2, l3⟩ := omOf_lt wr hz.w h
    obtain rfl | hf | ⟨e, rfl⟩ | ⟨e, b, rfl⟩ := prin_cases hz.w pz
    · have h2 := lt_oneY (wnf_omOf wr) h
      have := prin_omOf (c := r)
      rw [h2] at this; cases this
    · have h2 := hfx hz z hz.w hf (.inl rfl)
      have x0 : x ≠ .zero := by
        rintro rfl
        obtain rfl | h2 := h2
        · cases hf
        · exact not_lt_zero _ h2
      have h3 : ¬ k ≤ nm x + 1 := fun h => h0 ⟨x0, h⟩
      have h4 := P.up x ⟨wx, fixc wx (x1.resolve_left x0) hx.lt, hx.k⟩ (lt_of_lt_of_leY wr hz.w wx (l1 hf) h2)
      omega
    · have he := hz.om hu.w
      have h2 := P.up e ⟨he.w, (lt_om_iffY he.w wc).1 (lt_of_lt_of_leY hz.w hu.w wO hz.lt huO), he.k⟩ (l2 e rfl)
      simp only [nm]; omega
    · have he := hz.psi hE hu.w
      obtain h2 | h2 := (lt_psi_omY hz.w wc).1 (lt_of_lt_of_leY hz.w hu.w wO hz.lt huO)
      · exact hc _ hz (h2 ▸ rfl)
      · have h2 := P.up e ⟨he.w, h2, he.k⟩ (l3 e b rfl)
        simp only [nm, nOm]; omega

/-! ### `last` -/

/-- `K_j` 未満の節点の目標の列の終わりは `K_j` 以下 -/
theorem rt_le_K (hj : WNF (.K j)) : ∀ {z}, Node z → WNF z → Lt z (.K j) → Le (rt z) (.K j) := by
  intro z
  induction z using size_induction with
  | h z ih =>
  intro hz wz h
  have Z := nd hz wz
  have h1 : Le (tg z) (.K j) := le_transY Z.wπ (.K' (lev_pos hz wz)) hj Z.tg_leK (le_of_not_ltY hj (.K' (lev_pos hz wz)) fun k => by
    have := (lt_K_iffY hj (lev_pos hz wz)).1 k; have := (lt_K_iffY wz hj.k).1 h; simp only [lev] at *; omega)
  rw [rt_node hz]
  by_cases hn : isNd (tg z) = true
  · have hn := isNd_iff.1 hn
    obtain e | h1 := h1
    · rw [e] at hn; exact (not_node_K hn).elim
    · exact ih _ (tg_size hz) hn Z.wπ h1
  · rw [rt_not fun h => hn (isNd_iff.2 h)]; exact h1

theorem rt_kind : ∀ {u}, Kd u → WNF u → (∃ j, rt u = .K j) ∨ ∃ c, rt u = .Om c := by
  intro u
  induction u using size_induction with
  | h u ih =>
  rintro (hn | ⟨n, rfl⟩ | ⟨c, rfl⟩) wu
  · rw [rt_node hn]; exact ih _ (tg_size hn) (Nd.kd hn wu) (nd hn wu).wπ
  · exact .inl ⟨n, rfl⟩
  · exact .inr ⟨c, rfl⟩

theorem rt_Om (ku : Kd u) (wu : WNF u) (h : rt u = .Om c) : u = .Om c ∨ ∃ b, u = .Psi .zero (.Om c) b := by
  obtain hn | ⟨n, rfl⟩ | ⟨e, rfl⟩ := ku
  · exact .inr ⟨_, node_Om hn wu ((h ▸ ch_rt u).om wu hn)⟩
  · cases h
  · exact .inl h

theorem last_K (hE : Gd E) (hu : Hu E u) (ku : Kd u) (h1 : 1 ≤ k) (e : rt u = .K j)
    (hw : w = .zero ∨ Wr E u w ∧ nm w < k) (h : J k E u V w) (hn : ∀ z, In E u z → Node z → Lt w z → nm z < k → rt z ≠ rt u) :
    PP k E u (tower k (if w = .zero ∧ 1 < j then .K (j - 1) else w)) := by
  have wu := hu.w
  have ⟨wj, huj⟩ : WNF (.K j) ∧ Le u (.K j) := e ▸ rt_ge wu
  have hfu : omegaFixed u = true := by
    obtain hn | ⟨n, rfl⟩ | ⟨c, rfl⟩ := ku
    · exact (node_OF hn wu fun c h => by rw [rt_node hn, h] at e; cases e).fixed
    · rfl
    · cases e
  -- `K_i`（`i < j`）は `u` 未満
  have hK {i : Nat} (hi : 1 ≤ i) (hij : i < j) : Lt (.K i) u := by
    have wi : WNF (.K i) := .K' hi
    have hl : Lt (.K i) (.K j) := (lt_K_iffY wi wj.k).2 hij
    obtain hn | ⟨n, rfl⟩ | ⟨c, rfl⟩ := ku
    · obtain h | h | h := triY wi wu
      · exact h
      · subst h; exact (not_node_K hn).elim
      · exact (Lt.irrefl _ (e ▸ CL_K wi hl wj hn wu h)).elim
    · cases e; exact hl
    · cases e
  -- `Ω` の不動点は、ある `K_i`（`i < j`）以下
  have hle {z : Tm} (hz : In E u z) (hf : omegaFixed z = true) (hl : Lt w z) (h2 : nm z < k) : ∃ i, 1 ≤ i ∧ i < j ∧ Le z (.K i) := by
    have hzj : Lt z (.K j) := lt_of_lt_of_leY hz.w wu wj hz.lt huj
    obtain ⟨i, rfl⟩ | hO := fixed_shape hz.w hf
    · exact ⟨i, hz.w.k, (lt_K_iffY hz.w wj.k).1 hzj, .inl rfl⟩
    have hz' : Node z := hO.imp id fun ⟨_, _, _, h, _⟩ => ⟨_, _, _, h⟩
    have ⟨wr, hr⟩ := rt_ge hz.w
    obtain ⟨i, ei⟩ | ⟨c, ec⟩ := rt_kind (.inl hz') hz.w
    · rw [ei] at wr hr
      refine ⟨i, wr.k, ?_, hr⟩
      obtain h3 | h3 := ei ▸ rt_le_K wj hz' hz.w hzj
      · exact (hn z hz hz' hl h2 (by rw [ei, h3, e])).elim
      · exact (lt_K_iffY wr wj.k).1 h3
    · rw [node_Om hz' hz.w ((ec ▸ ch_rt z).om hz.w hz')] at hf
      cases hf
  by_cases h0 : w = .zero
  · subst h0
    by_cases hj : 1 < j
    · rw [ite_eq_left ⟨rfl, hj⟩]
      have h3 : 1 ≤ j - 1 := by omega
      have w1 : WNF (.K (j - 1)) := .K' h3
      have hf {z : Tm} (hz : In E u z) (hf : omegaFixed z = true) (h2 : nm z < k) : Le z (.K (j - 1)) := by
        obtain ⟨i, i1, i2, i3⟩ := hle hz hf (zero_lt (prin_ne (fixed_prin hf))) h2
        have wi : WNF (.K i) := .K' i1
        refine le_transY hz.w wi w1 i3 (le_of_not_ltY w1 wi fun k => ?_)
        have := (lt_K_iffY w1 i1).1 k; simp only [lev] at this; omega
      refine tower_spec hE wu hfu h1 (.inr ⟨rfl, ⟨w1, hK h3 (by omega), K_K⟩, h1⟩) (fun z hz => hf hz) fun _ z hz pz hl h2 => ?_
      suffices 2 ≤ nm z by exact ⟨by simp only [nm]; omega, this⟩
      obtain rfl | hfz | ⟨e', rfl⟩ | ⟨e', b, rfl⟩ := prin_cases hz.w pz
      · cases lt_oneY w1 hl
      · exact (not_lt_of_leY hz.w w1 (hf hz hfz h2) hl).elim
      · have := nm_pos hz.w.om.2.1; simp only [nm]; omega
      · have := nm_pos hz.w.psi.piF.om.2.1; simp only [nm, nOm]; omega
    · rw [ite_eq_right fun h => hj h.2]
      refine tower_spec hE wu hfu h1 (.inl rfl) (fun z hz hf h2 => ?_) fun h => (h rfl).elim
      obtain ⟨i, i1, i2, _⟩ := hle hz hf (zero_lt (prin_ne (fixed_prin hf))) h2
      exfalso; omega
  · have ⟨hw, hk⟩ := hw.resolve_left h0
    rw [ite_eq_right fun h => h0 h.1]
    refine tower_spec hE wu hfu h1 (.inr ⟨hw.n.principal, hw.i, Nat.le_of_lt hk⟩) (fun z hz hf h2 => le_of_not_ltY hw.i.w hz.w fun hl => ?_) fun _ z hz pz hl h2 => ?_
    · obtain ⟨i, i1, i2, i3⟩ := hle hz hf hl h2
      have wi : WNF (.K i) := .K' i1
      have := CL_K wi (hK i1 i2) wu hw.n hw.i.w (lt_of_lt_of_leY hw.i.w hz.w wi hl i3)
      rw [hw.r] at this
      exact not_lt_of_leY wu (rt_ge wu).1 (rt_ge wu).2 this
    · have := h.big hE wu hw hz pz hl; have := nm_pos h0; exact ⟨by omega, by omega⟩

theorem last_spec (HA : ∀ E c, Gd E → Hu E c → c ≠ .zero → Ap (k - 1) E c (A E c)) (hE : Gd E) (hu : Hu E u) (ku : Kd u) (h1 : 1 ≤ k)
    (hs : ∀ c, rt u = .Om c → isSucc c = true) (HB : ∀ c, rt u = .Om c → In E u (fixl c) → omegaFixed (fixl c) = true → PP k E (fixl c) (B (fixl c)))
    (hw : w = .zero ∨ Wr E u w ∧ nm w < k) (h : J k E u V w) (hn : ∀ z, In E u z → Node z → Lt w z → nm z < k → rt z ≠ rt u) : PP k E u (last A B k E w (rt u)) := by
  have wu := hu.w
  obtain ⟨j, e⟩ | ⟨c, e⟩ := rt_kind ku wu
  · rw [e]; exact last_K hE hu ku h1 e hw h hn
  have ⟨wO, huO⟩ : WNF (.Om c) ∧ Le u (.Om c) := e ▸ rt_ge wu
  have hu' := rt_Om ku wu e
  have wc := wO.om.1
  have hcO {z : Tm} (hz : In E u z) : Lt z (.Om c) := lt_of_lt_of_leY hz.w wu wO hz.lt huO
  rw [e, last]
  split <;> rename_i h0
  · -- `w = Ψ^0_{Ω_c}(⋯)`
    have ⟨hw, hk⟩ := hw.resolve_left h0
    have ew := node_Om hw.n hw.i.w (((hw.r.trans e) ▸ ch_rt w).om hw.i.w hw.n)
    refine ⟨.inr hw.n.principal, hw.i, Nat.le_of_lt hk, fun z hz pz hl => Decidable.byContradiction fun h2 => ?_⟩
    have ww := hw.i.w
    have hcw : Lt c w := by rw [ew] at ww ⊢; exact FWOrder.cx ww
    have hOe {e' : Tm} (we : WNF e') (h3 : Lt w (.Om e')) : ¬ Lt e' c := fun h4 => by
      rw [ew] at h3 ww
      exact not_lt_of_leY wc we ((lt_psi_omY ww we).1 h3) h4
    obtain rfl | hf | ⟨e', rfl⟩ | ⟨e', b, rfl⟩ := prin_cases hz.w pz
    · exact h0 (lt_oneY ww hl)
    · exact Lt.asymmY hz.w wc ((lt_fix_om hz.w hf wc).1 (hcO hz)) (lt_transY wc ww hz.w hcw hl)
    · exact hOe hz.w.om.1 hl ((lt_om_iffY hz.w.om.1 wc).1 (hcO hz))
    · have we := hz.w.psiOm.1
      refine hOe we (lt_transY ww hz.w hz.w.psi.piF hl (lt_psi_targetY hz.w)) (((lt_psi_omY hz.w wc).1 (hcO hz)).resolve_left fun h3 => ?_)
      exact hn _ hz (.inr ⟨_, _, _, rfl⟩) hl (by omega) (by rw [e, ← h3]; rfl)
  · have h0 : w = .zero := Decidable.not_not.1 h0
    subst h0
    split <;> rename_i h2
    · have ⟨p1, p2, p3⟩ := succT_predT wc (hs c e)
      have hpc : Lt (predT c) c := by have := lt_succT (predT c); rwa [p1] at this
      have kc : K E c := by
        obtain h | ⟨b, h⟩ := hu'
        · exact K_om.1 (h ▸ hu.k)
        · intro f hf
          have := hu.k f hf
          rw [h] at this
          obtain h3 | h3 := inC_psi_iff.1 this
          · exact inC_of_lt (hE.wnf f hf).2 wc (lt_transY wc wu (hE.wnf f hf).2 (h ▸ FWOrder.cx (h ▸ wu)) (h ▸ h3))
          · exact (inC_om _ _ _).symm.trans h3.1
      have := nm_omOf (c := predT c); have := nm_predT (c := c)
      refine ⟨.inr prin_omOf, ⟨wnf_omOf p2, hu'.elim (fun h => omOf_lt_u (b := .zero) wu (.inl h) p2 hpc) fun ⟨b, h⟩ => omOf_lt_u wu (.inr h) p2 hpc,
        fun f hf => inC_omOf (p3 _ _ (kc f hf))⟩, by omega, fun z hz pz h => Decidable.byContradiction fun h2 => ?_⟩
      have ⟨l1, l2, l3⟩ := omOf_lt p2 hz.w h
      have hge {y : Tm} (wy : WNF y) (h : Lt (predT c) y) : ¬ Lt y c := not_lt_of_leY wc wy (p1 ▸ succT_leY p2 wy h)
      obtain rfl | hf | ⟨e', rfl⟩ | ⟨e', b, rfl⟩ := prin_cases hz.w pz
      · have h2 := lt_oneY (wnf_omOf p2) h
        have := prin_omOf (c := predT c)
        rw [h2] at this; cases this
      · exact hge hz.w (l1 hf) ((lt_fix_om hz.w hf wc).1 (hcO hz))
      · exact hge hz.w.om.1 (l2 _ rfl) ((lt_om_iffY hz.w.om.1 wc).1 (hcO hz))
      · refine hge hz.w.psiOm.1 (l3 _ _ rfl) (((lt_psi_omY hz.w wc).1 (hcO hz)).resolve_left fun h3 => ?_)
        exact hn _ hz (.inr ⟨_, _, _, rfl⟩) (zero_lt nofun) (by omega) (by rw [e, ← h3]; rfl)
    · refine lim_spec HA hE hu h1 hu' (fun z hz e' => ?_) (HB c e)
      have hz' : Node z := isNd_iff.1 (by cases z <;> first | rfl | cases e')
      have := nm_tg hz' hz.w
      rw [e'] at this; simp only [nm, nOm] at this; omega

end CompactOCF.FS
