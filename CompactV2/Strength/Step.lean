import CompactV2.Strength.Mono

/-! 同時帰納法の各段。主要項どうしの比較（`OK.prin`）、和（`cmp_map`）、値としての所属（`OK.stepI`）、
添字どうしの比較（`OK.stepS`）を示し、`emb` が `cmp` を保つこと（`cmp_emb`）を得る。 -/

namespace CompactOCF.W

open Tm

variable {N : Nat}

/-! ### 節点以外の主要項 -/

theorem cmpP_one_lt {y : Tm} (h1 : y ≠ .one) (hl : 1 ≤ lev y) :
    cmpP .one y = .lt ∧ cmpP y .one = .gt := by
  rcases Nat.lt_or_eq_of_le hl with h | h
  · exact ⟨cmpP_of_lev_lt h, cmpP_of_lev_gt h⟩
  · constructor <;>
    · rw [cmpP.eq_def]
      have e : lev .one = 1 := rfl
      simp only [e, ← h, Nat.lt_irrefl, ↓reduceIte]

theorem cmpP_K_K (m n : Nat) : cmpP (.K m) (.K n) = compare m n := by
  rcases Nat.lt_trichotomy m n with h | h | h
  · rw [cmpP_of_lev_lt (by simp only [lev]; omega), Nat.compare_eq_lt.mpr h]
  · subst h; rw [cmpP_self]; exact (Nat.compare_eq_eq.mpr rfl).symm
  · rw [cmpP_of_lev_gt (by simp only [lev]; omega), Nat.compare_eq_gt.mpr h]

theorem cmp_gt_of_lt {a b : Tm} (wa : WNF a) (wb : WNF b) (h : Lt b a) : cmp a b = .gt := by
  rw [FWOrder.swap wb wa, h]; rfl

theorem cmpP_swap {x y : Tm} (wx : WNF x) (wy : WNF y) (hx : isPrincipal x = true)
    (hy : isPrincipal y = true) : cmpP y x = (cmpP x y).swap := by
  rw [← cmp_principal hx hy, ← cmp_principal hy hx]; exact FWOrder.swap wx wy

/-- `Ω_c` と `K_m` の比較は `c` と `K_m` の比較 -/
theorem cmpP_om_K {c : Tm} {m : Nat} (w : WNF (.Om c)) (hm : 1 ≤ m) :
    cmpP (.Om c) (.K m) = cmp c (.K m) := by
  have wc := w.om.1
  have wK := WNF.K' hm
  rcases Nat.lt_trichotomy (lev c) (m + 1) with h | h | h
  · rw [cmpP_of_lev_lt (by simp only [lev]; exact h)]
    exact (lt_of_lev_lt' (by simp only [lev]; exact h)).symm
  · have hK : Lt (.K m) c := by
      rcases triY wK wc with e | e | e
      · exact e
      · exact absurd e.symm w.om_ne_k
      · have := (lt_K_iffY wc hm).mp e; omega
    rw [cmp_gt_of_lt wc wK hK, cmpP.eq_def]
    simp [lev, h, w.om_ne_k]
  · rw [cmpP_of_lev_gt (by simp only [lev]; exact h),
      cmp_gt_of_lt wc wK (lt_of_lev_lt' (by simp only [lev]; exact h))]

theorem cmpP_om_om' {c d : Tm} (wc : WNF c) (wd : WNF d) : cmpP (.Om c) (.Om d) = cmp c d := by
  rcases Nat.lt_trichotomy (lev c) (lev d) with h | h | h
  · rw [cmpP_of_lev_lt (by simp only [lev]; exact h)]; exact (lt_of_lev_lt' h).symm
  · exact cmpP_om_om h
  · rw [cmpP_of_lev_gt (by simp only [lev]; exact h), cmp_gt_of_lt wc wd (lt_of_lev_lt' h)]

/-- `Ω` の不動点になる `Ψ` との比較 -/
theorem cmpP_om_fixed {c x p a : Tm} (hf : omegaFixed (.Psi x p a) = true) (hl : lev c = lev p) :
    cmpP (.Om c) (.Psi x p a) = cmp c (.Psi x p a) ∧
      cmpP (.Psi x p a) (.Om c) = (cmp c (.Psi x p a)).swap := by
  constructor <;>
  · rw [cmpP.eq_def]
    simp only [lev, hl, Nat.lt_irrefl, ↓reduceIte]
    rw [cmpOmX.eq_def]
    simp [hf]

theorem emb_ne_zero {x : Tm} (n : Nat) (h : x ≠ .zero) : emb x n ≠ .zero := by
  cases x <;> simp only [emb] <;> first | exact absurd rfl h | (intro e; cases e; done) |
    (split <;> intro e <;> cases e)

/-- `Ω_c` と節点の比較 -/
theorem OK.om_node (H : OK N) {c y : Tm} (dc : D (.Om c)) (hy : Node y) (dy : D y)
    (hN : (Tm.Om c).size + y.size ≤ N) :
    cmpP (emb (.Om c) 0) (emb y 0) = cmpP (.Om c) y ∧
      cmpP (emb y 0) (emb (.Om c) 0) = cmpP y (.Om c) := by
  have wo := dc.wnf
  have wy := dy.wnf
  have wc := wo.om.1
  have hs : c.size + y.size < N := by simp only [Tm.size] at hN; omega
  have hcy := H.C c y dc.om dy hs
  have ho : emb (.Om c) 0 = .Om (emb c 0) := by
    simp only [emb]; rw [ite_eq_right (ne_K0_one wc)]
  rw [cmpP_swap wo wy rfl hy.principal, ho]
  have lc : lev (emb c 0) = 1 := lev_emb0 wc wo.om.2.1
  have fixed : IsOF y → omegaFixed (emb y 0) = true →
      cmpP (.Om (emb c 0)) (emb y 0) = cmpP (.Om c) y ∧
        cmpP (emb y 0) (.Om (emb c 0)) = (cmpP (.Om c) y).swap := by
    intro hof hf
    have old : cmpP (.Om c) y = cmp c y := by
      rcases Nat.lt_trichotomy (lev c) (lev y) with h | h | h
      · rw [cmpP_of_lev_lt (by simp only [lev]; exact h)]; exact (lt_of_lev_lt' h).symm
      · exact cmpP_om_OF hof h
      · rw [cmpP_of_lev_gt (by simp only [lev]; exact h), cmp_gt_of_lt wc wy (lt_of_lev_lt' h)]
    have ly := lev_emb0 wy (by rintro rfl; rcases hy with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h)
    rw [hy.emb wy] at hf ly hcy ⊢
    obtain ⟨h1, h2⟩ := cmpP_om_fixed (c := emb c 0) hf (by rw [lc]; exact ly.symm)
    rw [old, h1, h2, hcy]
    exact ⟨rfl, rfl⟩
  rcases hy with ⟨n, a, rfl⟩ | ⟨ξ, π, a, rfl⟩
  · exact fixed (xiOF n a) (by simp [emb, omegaFixed, isInacc, pin])
  · rcases wy.shape with ⟨d, rfl, rfl⟩ | hsh
    · have wd := wy.psiOm.1
      have hd : emb (.Psi .zero (.Om d) a) 0 = .Psi .zero (.Om (emb d 0)) (sh (emb a 0)) := by
        have := ne_succK0 wy.psi.piF
        simp only [emb]
        rw [ite_eq_right this, ite_eq_right (ne_K0_one wd)]
      have ld : lev (emb d 0) = 1 := lev_emb0 wd wy.psi.piF.om.2.1
      have hcd := H.C c d dc.om dy.psi.2.1.om (by simp only [Tm.size] at hN; omega)
      have old : cmpP (.Om c) (.Psi .zero (.Om d) a) = if cmp c d = .lt then .lt else .gt := by
        rcases Nat.lt_trichotomy (lev c) (lev d) with h | h | h
        · rw [cmpP_of_lev_lt (by simp only [lev]; exact h), ite_eq_left (show cmp c d = .lt from lt_of_lev_lt' h)]
        · exact cmpP_om_psi0 h
        · rw [cmpP_of_lev_gt (by simp only [lev]; exact h),
            ite_eq_right (by rw [cmp_gt_of_lt wc wd (lt_of_lev_lt' h)]; decide)]
      rw [hd, cmpP_om_psi0 (by rw [lc, ld]), cmpP_psi0_om (by rw [lc, ld]), old, hcd]
      exact ⟨rfl, rfl⟩
    · refine fixed (IsOF.psi wy (notOm_of_shape hsh)) ?_
      rcases hsh with ⟨n, p, rfl⟩ | ⟨ζ, κ, b, rfl, hζ⟩
      · have := emb_ne_zero n wy.psi.piF.xi.2.2.1
        simp [emb, omegaFixed, isInacc, succK, this]
      · have := emb_ne_zero (lev κ) hζ
        have h' := ne_succK0 wy.psi.piF.psi.piF
        have h2 := ne_succK0 wy.psi.piF
        simp only [emb]
        rw [ite_eq_right h2, ite_eq_right h']
        simp [omegaFixed, isInacc, this]

/-- `K_m` と節点の比較 -/
theorem OK.K_node (H : OK N) {m : Nat} {y : Tm} (hm : 1 ≤ m) (hy : Node y) (dy : D y)
    (hN : y.size + 1 ≤ N) :
    cmpP (emb (.K m) 0) (emb y 0) = cmpP (.K m) y ∧
      cmpP (emb y 0) (emb (.K m) 0) = cmpP y (.K m) := by
  have Y := nodeF hy dy
  have wK := WNF.K' hm
  have e : emb (.K m) 0 = pin m := by simp only [emb]; rw [ite_eq_right (by omega)]
  have hc := H.C (tg y) (.K m) Y.dπ (D.K hm) (by have := hy.size; simp only [Tm.size]; omega)
  have hiff : Lt y (.K m) ↔ cmp (tg y) (.K m) ≠ .gt := by
    constructor
    · intro h
      have hl := (lt_K_iffY Y.wX hm).mp h
      refine ne_gt_of_le (le_transY Y.dπ.wnf (WNF.K' Y.lev1) wK Y.tg_le ?_)
      rcases Nat.lt_or_eq_of_le hl with h' | h'
      · exact Or.inr (lt_of_lev_lt' (by simp only [lev]; omega))
      · exact Or.inl (by rw [h'])
    · intro h
      exact lt_of_lt_of_leY Y.wX Y.dπ.wnf wK Y.lt_tg (le_of_ne_gtY Y.dπ.wnf wK h)
  have ly := lev_emb0 Y.wX (by rintro rfl; rcases hy with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h)
  have ps : psiLtXi (emb y 0) (pin m) = true ↔ Lt y (.K m) := by
    rw [hy.emb Y.wX, pin, psiLtXi_eq, inC_pinArg, ← pin, ← e, hc, hiff]
    simp
  have hs := cmpP_swap Y.wX wK hy.principal rfl
  have hne : cmpP y (.K m) ≠ .eq := fun h => by
    have := eq_of_cmpP_eqY Y.wX wK hy.principal rfl h
    rw [this] at hy; rcases hy with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
  rw [lt_principal_iff hy.principal rfl] at ps
  rw [e, hs]
  rw [hy.emb Y.wX] at ps ly ⊢
  unfold pin at ps ⊢
  have lz : lev (emb (tg y) 0) = 1 := ly
  rw [cmpP_xi_psi lz, cmpP_psi_xi lz]
  cases h : cmpP y (.K m)
  · rw [ite_eq_left (ps.mpr h), ite_eq_left (ps.mpr h)]; exact ⟨rfl, rfl⟩
  · exact absurd h hne
  · have : ¬ _ := fun h' => by have := ps.mp h'; rw [h] at this; cases this
    rw [ite_eq_right this, ite_eq_right this]; exact ⟨rfl, rfl⟩

/-- 主要項どうしの比較 -/
theorem OK.prin (H : OK N) {x y : Tm} (dx : D x) (dy : D y) (hx : isPrincipal x = true)
    (hy : isPrincipal y = true) (hN : x.size + y.size ≤ N) :
    cmpP (emb x 0) (emb y 0) = cmpP x y := by
  have wx := dx.wnf
  have wy := dy.wnf
  have ne0 : ∀ {t : Tm}, isPrincipal t = true → t ≠ .zero := by rintro _ h rfl; cases h
  have one' : ∀ {t : Tm}, D t → isPrincipal t = true → t ≠ .one →
      cmpP .one (emb t 0) = cmpP .one t ∧ cmpP (emb t 0) .one = cmpP t .one := by
    intro t dt ht h1
    have h2 := cmpP_one_lt h1 (lev_posY dt.wnf (ne0 ht))
    have h3 := cmpP_one_lt (y := emb t 0) (by
      intro e
      cases t with
      | one => exact h1 rfl
      | zero => cases ht
      | plus _ _ => cases ht
      | _ => simp only [emb] at e; first | cases e | (split at e <;> cases e))
      (Nat.le_of_eq (lev_emb0 dt.wnf (ne0 ht)).symm)
    rw [h2.1, h2.2, h3.1, h3.2]
    exact ⟨rfl, rfl⟩
  by_cases ex : x = .one
  · subst ex
    by_cases ey : y = .one
    · subst ey; rfl
    · exact (one' dy hy ey).1
  by_cases ey : y = .one
  · subst ey; exact (one' dx hx ex).2
  have omE : ∀ {c}, WNF (.Om c) → emb (.Om c) 0 = .Om (emb c 0) := by
    intro c w; simp only [emb]; rw [ite_eq_right (ne_K0_one w.om.1)]
  have KE : ∀ {m}, 1 ≤ m → emb (.K m) 0 = pin m := by
    intro m w; simp only [emb]; rw [ite_eq_right (by omega)]
  -- `Ω_c` と `K_m`
  have omK : ∀ c m, D (.Om c) → 1 ≤ m → (Tm.Om c).size + 1 ≤ N →
      cmpP (emb (.Om c) 0) (emb (.K m) 0) = cmpP (.Om c) (.K m) ∧
        cmpP (emb (.K m) 0) (emb (.Om c) 0) = cmpP (.K m) (.Om c) := by
    intro c m dc hm hs
    have w := dc.wnf
    have h := H.C c (.K m) dc.om (D.K hm) (by simp only [Tm.size] at hs ⊢; omega)
    have lc : lev (emb c 0) = 1 := lev_emb0 w.om.1 w.om.2.1
    rw [cmpP_swap w (WNF.K' hm) rfl rfl, omE w, KE hm, cmpP_om_K w hm]
    rw [KE hm] at h
    unfold pin at h ⊢
    rw [cmpP_om_xi lc, cmpP_xi_om lc, h]
    exact ⟨rfl, rfl⟩
  cases x with
  | zero => cases hx
  | one => exact absurd rfl ex
  | plus _ _ => cases hx
  | K m =>
    have hm := wx.k
    cases y with
    | zero => cases hy
    | one => exact absurd rfl ey
    | plus _ _ => cases hy
    | K n => rw [KE hm, KE wy.k, cmpP_pin, cmpP_K_K]
    | Om c => exact (omK c m dy hm (by simp only [Tm.size] at hN ⊢; omega)).2
    | Xi n a => exact (H.K_node hm (Or.inl ⟨_, _, rfl⟩) dy (by simp only [Tm.size] at hN ⊢; omega)).1
    | Psi a b c =>
      exact (H.K_node hm (Or.inr ⟨_, _, _, rfl⟩) dy (by simp only [Tm.size] at hN ⊢; omega)).1
  | Om c =>
    cases y with
    | zero => cases hy
    | one => exact absurd rfl ey
    | plus _ _ => cases hy
    | K n => exact (omK c n dx wy.k hN).1
    | Om d =>
      rw [omE wx, omE wy, cmpP_om_om' wx.om.1 wy.om.1, cmpP_om_om (by
        rw [lev_emb0 wx.om.1 wx.om.2.1, lev_emb0 wy.om.1 wy.om.2.1])]
      exact H.C c d dx.om dy.om (by simp only [Tm.size] at hN; omega)
    | Xi n a => exact (H.om_node dx (Or.inl ⟨_, _, rfl⟩) dy hN).1
    | Psi a b c => exact (H.om_node dx (Or.inr ⟨_, _, _, rfl⟩) dy hN).1
  | Xi n a =>
    have hX : Node (.Xi n a) := Or.inl ⟨_, _, rfl⟩
    cases y with
    | zero => cases hy
    | one => exact absurd rfl ey
    | plus _ _ => cases hy
    | K n => exact (H.K_node wy.k hX dx hN).2
    | Om d => exact (H.om_node dy hX dx (by omega)).2
    | Xi n a => exact H.node hX (Or.inl ⟨_, _, rfl⟩) dx dy hN
    | Psi a b c => exact H.node hX (Or.inr ⟨_, _, _, rfl⟩) dx dy hN
  | Psi ξ π a =>
    have hX : Node (.Psi ξ π a) := Or.inr ⟨_, _, _, rfl⟩
    cases y with
    | zero => cases hy
    | one => exact absurd rfl ey
    | plus _ _ => cases hy
    | K n => exact (H.K_node wy.k hX dx hN).2
    | Om d => exact (H.om_node dy hX dx (by omega)).2
    | Xi n a => exact H.node hX (Or.inl ⟨_, _, rfl⟩) dx dy hN
    | Psi a b c => exact H.node hX (Or.inr ⟨_, _, _, rfl⟩) dx dy hN

/-! ### 和 -/

theorem summands_emb (n : Nat) : ∀ {t : Tm}, WNF t →
    summands (emb t n) = (summands t).map (fun x => emb x n)
  | .zero, _ => rfl
  | .plus a b, w => by
    simp only [emb]
    rw [summands_plus, summands_plus, List.map_cons, summands_emb n w.plus.2.1]
  | .one, _ | .K _, _ | .Om _, _ | .Xi _ _, _ | .Psi _ _ _, _ =>
    summands_principal (emb_principal n rfl)

theorem cmpList_map {f : Tm → Tm} : ∀ l1 l2 : List Tm,
    (∀ x, x ∈ l1 → ∀ y, y ∈ l2 → cmpP (f x) (f y) = cmpP x y) →
    cmpList (l1.map f) (l2.map f) = cmpList l1 l2
  | [], [], _ => rfl
  | [], _ :: _, _ => by rw [List.map_nil, List.map_cons, cmpList_nil_cons, cmpList_nil_cons]
  | _ :: _, [], _ => by rw [List.map_nil, List.map_cons, cmpList_cons_nil, cmpList_cons_nil]
  | x :: xs, y :: ys, h => by
    have h0 := h x List.mem_cons_self y List.mem_cons_self
    rw [List.map_cons, List.map_cons]
    by_cases e : cmpP x y = .eq
    · rw [cmpList_cons_cons_eq _ _ e, cmpList_cons_cons_eq _ _ (by rw [h0]; exact e)]
      exact cmpList_map xs ys (fun x hx y hy =>
        h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
    · rw [cmpList_cons_cons_ne _ _ e, cmpList_cons_cons_ne _ _ (by rw [h0]; exact e), h0]

theorem cmp_map {n : Nat} {a b : Tm} (da : D a) (db : D b)
    (h : ∀ x, x ∈ summands a → ∀ y, y ∈ summands b → cmpP (emb x n) (emb y n) = cmpP x y) :
    cmp (emb a n) (emb b n) = cmp a b := by
  rw [cmp_eq, summands_emb n da.wnf, summands_emb n db.wnf, cmpList_map _ _ h, ← cmp_eq]

theorem summands_D {t s : Tm} (d : D t) (h : s ∈ summands t) :
    D s ∧ isPrincipal s = true ∧ s.size ≤ t.size :=
  ⟨d.of_mem_subs (mem_subs_of_mem_summands h), (summands_WNF t d.wnf s h).2,
    size_le_of_mem_summands t s h⟩

theorem OK.stepC (H : OK N) {a b : Tm} (da : D a) (db : D b) (hN : a.size + b.size ≤ N) :
    cmp (emb a 0) (emb b 0) = cmp a b :=
  cmp_map da db (fun _ hx _ hy =>
    have hx := summands_D da hx
    have hy := summands_D db hy
    H.prin hx.1 hy.1 hx.2.1 hy.2.1 (by omega))

/-! ### 値としての所属 -/

theorem OK.nodeI (H : OK N) {a g d : Tm} (ha : Node a) (da : D a) (dg : D g) (dd : D d)
    (h1 : a.size + g.size ≤ N) (h2 : a.size + d.size ≤ N) :
    inC (emb a 0) (sh (emb g 0)) (emb d 0) = inC a g d := by
  have A := nodeF ha da
  obtain ⟨s1, s2, s3⟩ := ha.size
  rw [Bool.eq_iff_iff, ha.inC, ha.emb A.wX, inC_psi_iff, ← ha.emb A.wX,
    lt_congr (H.stepC da dd h2), H.I _ _ _ A.dπ dg dd (by omega) (by omega), inC_sh,
    H.I _ _ _ A.da dg dd (by omega) (by omega), lt_congr (cmp_sh _ _),
    lt_congr (H.C _ _ A.da dg (by omega))]
  by_cases hlt : Lt a d
  · exact ⟨fun _ => Or.inl hlt, fun _ => Or.inl hlt⟩
  · have hl : lev d ≤ lev a := by
      rcases Nat.lt_or_ge (lev a) (lev d) with h | h
      · exact absurd (lt_of_lev_lt' h) hlt
      · exact h
    have key : Lt (ar a) g →
        inC (emb (ix a) (lev a)) (sh (emb g 0)) (emb d 0) = inC (ix a) g d := fun h =>
      H.IS A.lev1 A.dξ dg dd A.idx A.capξ
        (le_transY A.dξ.wnf A.da.wnf dg.wnf A.le (Or.inr h)) hl (by omega) (by omega)
    constructor
    · rintro (h | ⟨h1, h2, h3, h4⟩)
      · exact Or.inl h
      · exact Or.inr ⟨h1, by rw [← key h4]; exact h2, h3, h4⟩
    · rintro (h | ⟨h1, h2, h3, h4⟩)
      · exact Or.inl h
      · exact Or.inr ⟨h1, by rw [key h4]; exact h2, h3, h4⟩

theorem OK.stepI (H : OK N) {a g d : Tm} (da : D a) (dg : D g) (dd : D d)
    (h1 : a.size + g.size ≤ N) (h2 : a.size + d.size ≤ N) :
    inC (emb a 0) (sh (emb g 0)) (emb d 0) = inC a g d := by
  cases a with
  | zero => rw [emb, inC_zero, inC_zero]
  | one => rw [emb, inC_one, inC_one]
  | K m =>
    have := da.wnf.k
    simp only [emb]
    rw [ite_eq_right (by omega), inC_pin, inC_K]
  | plus a b =>
    simp only [Tm.size] at h1 h2
    simp only [emb]
    rw [inC_plus, inC_plus, H.I a g d da.plus.1 dg dd (by omega) (by omega),
      H.I b g d da.plus.2 dg dd (by omega) (by omega)]
  | Om c =>
    simp only [Tm.size] at h1 h2
    simp only [emb]
    rw [ite_eq_right (ne_K0_one da.wnf.om.1), inC_om, inC_om,
      H.I c g d da.om dg dd (by omega) (by omega)]
  | Xi n a => exact H.nodeI (Or.inl ⟨_, _, rfl⟩) da dg dd h1 h2
  | Psi x p a => exact H.nodeI (Or.inr ⟨_, _, _, rfl⟩) da dg dd h1 h2

/-! ### 添字どうしの比較 -/

/-- 目標 `S` と添字 `0` が共通の `Ψ` の比較は、引数の比較 -/
theorem cmpP_psiS {n : Nat} {b b' : Tm}
    (h1 : Lt b b' → inC b b' (.Psi .zero (succK n) b') = true)
    (h2 : Lt b' b → inC b' b (.Psi .zero (succK n) b) = true)
    (hs : cmp b' b = (cmp b b').swap) (he : cmp b b' = .eq → b = b') :
    cmpP (.Psi .zero (succK n) b) (.Psi .zero (succK n) b') = cmp b b' := by
  cases e : cmp b b' with
  | eq => rw [he e, cmpP_self]
  | lt =>
    have hne : b ≠ b' := Lt.ne e
    have t1 : cmp (.Psi .zero (succK n) b) (succK n) = .lt := lt_psi_om_self _ _
    have t2 : cmp (.Psi .zero (succK n) b') (succK n) = .lt := lt_psi_om_self _ _
    rw [cmpP_psi_psi rfl, cmpPsi.eq_def]
    simp [hne, t1, t2, e, h1 e, inC_zero, inC_A1]
  | gt =>
    have e' : cmp b' b = .lt := by rw [hs, e]; rfl
    have hne : b ≠ b' := (Lt.ne e').symm
    have t1 : cmp (.Psi .zero (succK n) b) (succK n) = .lt := lt_psi_om_self _ _
    have t2 : cmp (.Psi .zero (succK n) b') (succK n) = .lt := lt_psi_om_self _ _
    rw [cmpP_psi_psi rfl, cmpPsi.eq_def]
    simp [hne, t1, t2, e, e', h2 e', inC_zero, inC_A1, cmp_self]

theorem idx_summands {n : Nat} : ∀ {t : Tm}, WNF t → Idx n t → ∀ s, s ∈ summands t → Idx n s
  | .zero, _, _, s, h => by simp [summands] at h
  | .plus a b, w, hi, s, h => by
    rw [summands_plus, List.mem_cons] at h
    rcases h with rfl | h
    · exact hi.1
    · exact idx_summands w.plus.2.1 hi.2 s h
  | .one, _, hi, s, h | .K _, _, hi, s, h | .Om _, _, hi, s, h | .Xi _ _, _, hi, s, h
  | .Psi _ _ _, _, hi, s, h => by
    rw [summands_principal rfl, List.mem_singleton] at h
    rw [h]; exact hi

theorem OK.psiS (H : OK N) {n : Nat} (hn : 1 ≤ n) {b b' : Tm} (d : D (.Psi .zero (succK n) b))
    (d' : D (.Psi .zero (succK n) b')) (hi : Idx n b) (hi' : Idx n b')
    (hN : b.size + b'.size < N) :
    cmpP (.Psi .zero A1 (emb b n)) (.Psi .zero A1 (emb b' n)) =
      cmpP (.Psi .zero (succK n) b) (.Psi .zero (succK n) b') := by
  have wb := d.wnf.psi.aF
  have wb' := d'.wnf.psi.aF
  have db := d.psi.2.2
  have db' := d'.psi.2.2
  have hc := H.S n hn b b' db db' hi hi' hN
  have hc' := H.S n hn b' b db' db hi' hi (by omega)
  have hs := FWOrder.swap wb wb'
  -- 元の側の所属
  have old : ∀ {b b' : Tm}, D (.Psi .zero (succK n) b) → D (.Psi .zero (succK n) b') → Idx n b →
      Lt b b' → inC b b' (.Psi .zero (succK n) b') = true := by
    intro b b' d d' hi h
    have wK := WNF.K' hn
    have hK : Lt (.K n) (.Psi .zero (succK n) b') :=
      K_lt_node (Or.inr ⟨_, _, _, rfl⟩) d'.wnf (Nat.lt_succ_self n)
    exact inC_mono b _ _ _ _ (idx_inC hn d'.wnf.psi.aF b d.wnf.psi.aF hi (Or.inr h))
      (fun v hv hv' => lt_transY (d.wnf.psi.aF.of_mem_subs hv) wK d'.wnf hv' hK) (fun _ _ h => h)
  -- 像の側の所属
  have new : ∀ {b b' : Tm}, D b → D b' → Idx n b → Idx n b' → b.size + b'.size < N → Lt b b' →
      inC (emb b n) (emb b' n) (.Psi .zero A1 (emb b' n)) = true := by
    intro b b' d d' hi hi' hs h
    refine emb_inC_of hn (fun m _ _ => inC_xi_iff.mpr (Or.inl (lt_of_lev_lt'
        (show lev (pin m) < lev (.Psi .zero A1 (emb b' n)) from Nat.lt_succ_self 1)))) b d hi (fun v dv hv hvs hvb => (lt_congr (H.S n hn v b' dv d' hv hi' (by omega))).mpr
        (lt_transY dv.wnf d.wnf d'.wnf hvb h)) (fun w hw => ?_)
    have ww := d.wnf.of_mem_subs (fr_spec hw).1
    have hl := lev_emb0_le ww
    rw [Node.emb (fr_node hw) ww] at hl ⊢
    exact inC_psi_iff.mpr (Or.inl (lt_of_lev_lt' (Nat.lt_succ_of_le hl)))
  rw [cmpP_psiS (old d d' hi) (old d' d hi') hs (FWOrder.eq wb wb'),
    cmpP_psiS (n := 1) (fun h => new db db' hi hi' hN ((lt_congr hc).mp h))
      (fun h => new db' db hi' hi (by omega) ((lt_congr hc').mp h)) (by rw [hc, hc', hs])
      (fun h => by rw [FWOrder.eq wb wb' (by rw [← hc]; exact h)]), hc]

theorem OK.stepS (H : OK N) {n : Nat} (hn : 1 ≤ n) {a b : Tm} (da : D a) (db : D b) (ia : Idx n a)
    (ib : Idx n b) (hN : a.size + b.size ≤ N) : cmp (emb a n) (emb b n) = cmp a b := by
  refine cmp_map da db (fun x hx y hy => ?_)
  have ix := idx_summands da.wnf ia x hx
  have iy := idx_summands db.wnf ib y hy
  obtain ⟨dx, px, sx⟩ := summands_D da hx
  obtain ⟨dy, py, sy⟩ := summands_D db hy
  have eS : emb (succK n) n = A1 := by simp [emb, succK]
  have eK : emb (.K n) n = .K 1 := by simp [emb]
  have eP : ∀ b, emb (.Psi .zero (succK n) b) n = .Psi .zero A1 (emb b n) := by
    intro b; simp [emb]
  -- `K_n`・`K_n^+`・`Ψ^0_{K_n^+}(b)` の比較
  have kp : ∀ m b, cmpP (.K m) (.Psi .zero (succK m) b) = .lt ∧
      cmpP (.Psi .zero (succK m) b) (.K m) = .gt := by
    intro m b
    constructor <;> (rw [cmpP.eq_def]; simp [succK, lev])
  have sp : ∀ m b, cmpP (succK m) (.Psi .zero (succK m) b) = .gt ∧
      cmpP (.Psi .zero (succK m) b) (succK m) = .lt := by
    intro m b
    constructor
    · unfold succK
      rw [cmpP_om_psi0 rfl, cmp_self]
      simp
    · exact (lt_principal_iff rfl rfl).mp (lt_psi_om_self _ _)
  rcases idx_cases hn px ix with hl | hx'
  · rcases idx_cases hn py iy with hl' | hy'
    · rw [emb_low dx.wnf hl, emb_low dy.wnf hl']
      exact H.prin dx dy px py (by omega)
    · have := lev_emb0_le dx.wnf
      rw [emb_low dx.wnf hl, cmpP_of_lev_lt, cmpP_of_lev_lt]
      · rcases hy' with rfl | rfl | ⟨b, rfl, -⟩ <;> simp only [lev, lev_succK] <;> omega
      · rcases hy' with rfl | rfl | ⟨b, rfl, -⟩
        · rw [eK]; simp only [lev]; omega
        · rw [eS, lev_succK]; omega
        · rw [eP]; simp only [lev, lev_succK]; omega
  · rcases idx_cases hn py iy with hl' | hy'
    · have := lev_emb0_le dy.wnf
      rw [emb_low dy.wnf hl', cmpP_of_lev_gt, cmpP_of_lev_gt]
      · rcases hx' with rfl | rfl | ⟨b, rfl, -⟩ <;> simp only [lev, lev_succK] <;> omega
      · rcases hx' with rfl | rfl | ⟨b, rfl, -⟩
        · rw [eK]; simp only [lev]; omega
        · rw [eS, lev_succK]; omega
        · rw [eP]; simp only [lev, lev_succK]; omega
    · rcases hx' with rfl | rfl | ⟨b, rfl, -, ib⟩ <;>
        rcases hy' with rfl | rfl | ⟨b', rfl, -, ib'⟩
      · rw [cmpP_self, cmpP_self]
      · rw [eK, eS, (cmpP_K_succK _).1, (cmpP_K_succK _).1]
      · rw [eK, eP, (kp _ _).1, (kp _ _).1]
      · rw [eK, eS, (cmpP_K_succK _).2, (cmpP_K_succK _).2]
      · rw [cmpP_self, cmpP_self]
      · rw [eS, eP, (sp _ _).1, (sp _ _).1]
      · rw [eK, eP, (kp _ _).2, (kp _ _).2]
      · rw [eS, eP, (sp _ _).2, (sp _ _).2]
      · rw [eP, eP]
        simp only [Tm.size] at sx sy
        exact H.psiS hn dx dy ib ib' (by omega)

/-- 同時帰納法 -/
theorem ok_all : ∀ N, OK N
  | 0 => ⟨fun _ _ _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | N + 1 =>
    have H := ok_all N
    ⟨fun _ _ da db h => H.stepC da db (Nat.le_of_lt_succ h),
      fun _ _ _ da dg dd h1 h2 => H.stepI da dg dd (Nat.le_of_lt_succ h1) (Nat.le_of_lt_succ h2),
      fun _ hn _ _ da db ia ib h => H.stepS hn da db ia ib (Nat.le_of_lt_succ h)⟩

/-- `emb` は元の標準形の `cmp` を保つ -/
theorem cmp_emb {a b : Tm} (da : D a) (db : D b) : cmp (emb a 0) (emb b 0) = cmp a b :=
  (ok_all _).C a b da db (Nat.lt_succ_self _)

theorem inC_emb {a g d : Tm} (da : D a) (dg : D g) (dd : D d) :
    inC (emb a 0) (sh (emb g 0)) (emb d 0) = inC a g d :=
  (ok_all (a.size + g.size + d.size + 1)).I a g d da dg dd (by omega) (by omega)

theorem cmp_emb_idx {n : Nat} (hn : 1 ≤ n) {a b : Tm} (da : D a) (db : D b) (ia : Idx n a)
    (ib : Idx n b) : cmp (emb a n) (emb b n) = cmp a b :=
  (ok_all _).S n hn a b da db ia ib (Nat.lt_succ_self _)

end CompactOCF.W

/-- info: 'CompactOCF.W.cmp_emb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CompactOCF.W.cmp_emb
