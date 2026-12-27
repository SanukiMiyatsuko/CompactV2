import CompactV2.Strength.Step

/-! # 元の Compact より真に強いこと

* `isNF_emb`：元の標準形の像は、この体系の標準形。
* `emb_lt_top`：元の可算な標準形の像は、一つの可算な標準形
  `top = Ψ^0_{Ω_1}(K_1^+ + K_1^+ + K_1)` より小さい。
* `no_embedding_into_old`：この体系の可算な標準形から、元の体系の可算な標準形への狭義単調な写像は無い。

元の体系は `K_n` を全て使えるが、`top` は `K_1` しか使わない。どれも大基数の仮定と `Classical.choice` を使わない。 -/

namespace CompactOCF.W

open Tm

/-! ### 像は標準形 -/

theorem wnf_A1 : WNF A1 := wnf_succK (Nat.le_refl 1)

theorem wnf_ones : ∀ n, WNF (ones n)
  | 0 => WNF.one
  | n + 1 => WNF.mk_plus WNF.one (wnf_ones n) rfl (by cases n <;> (intro e; cases e)) (by
      intro h rest hs
      rw [summands_ones, List.replicate_succ, List.cons.injEq] at hs
      rw [← hs.1, cmp_self]; decide)

theorem wnf_plusA1 {t : Tm} (h : WNF t) (h0 : t ≠ .zero) (hl : lev t ≤ 1) : WNF (.plus A1 t) :=
  WNF.mk_plus wnf_A1 h rfl h0 (by
    intro x rest hs
    have : Lt x A1 := lt_of_lev_lt' (by rw [lev_head hs]; exact Nat.lt_succ_of_le hl)
    rw [this]; decide)

theorem lev_ones (n : Nat) : lev (ones n) = 1 := by cases n <;> rfl

theorem wnf_pin (n : Nat) : WNF (pin n) := by
  show isNF (pin n) = true
  have h : isNF (.plus A1 (ones n)) = true :=
    wnf_plusA1 (wnf_ones n) (by cases n <;> (intro e; cases e)) (Nat.le_of_eq (lev_ones n))
  unfold pin
  rw [isNF, h, inC_pinArg]
  rfl

theorem wnf_sh {t : Tm} (h : WNF t) (hl : lev t ≤ 1) : WNF (sh t) := by
  have h2 : WNF (.plus A1 A1) := WNF.mk_plus wnf_A1 wnf_A1 rfl (by intro e; cases e) (by
    intro x rest hs
    rw [summands_principal rfl, List.cons.injEq] at hs
    rw [← hs.1, cmp_self]; decide)
  by_cases h0 : t = .zero
  · subst h0; exact h2
  · have h1 := wnf_plusA1 h h0 hl
    have : sh t = .plus A1 (.plus A1 t) := by cases t <;> first | rfl | exact absurd rfl h0
    rw [this]
    refine WNF.mk_plus wnf_A1 h1 rfl (by intro e; cases e) ?_
    intro x rest hs
    rw [summands_plus, List.cons.injEq] at hs
    rw [← hs.1, cmp_self]; decide

theorem isSucc_emb {c : Tm} (w : WNF c) (h : isSucc c = true) : isSucc (emb c 0) = true := by
  have h' : (summands c).getLast? = some .one := by simpa [isSucc] using h
  simp [isSucc, summands_emb 0 w, List.getLast?_map, h', emb]

/-- 節点の像は標準形 -/
theorem wnf_emb_node {X : Tm} (hX : Node X) (dX : D X)
    (ihξ : WNF (emb (ix X) (lev X))) (ihπ : WNF (emb (tg X) 0)) (iha : WNF (emb (ar X) 0)) :
    WNF (emb X 0) := by
  have F := nodeF hX dX
  have wξ := F.dξ.wnf
  have wπ := F.dπ.wnf
  have hn := F.lev1
  rw [hX.emb F.wX]
  have hCa : inC (sh (emb (ar X) 0)) (sh (emb (ar X) 0)) (emb (tg X) 0) = true := by
    rw [inC_sh, inC_emb F.da F.da F.dπ]
    exact inC_mono _ _ _ _ _ F.Ca (fun v hv h => lt_transY (F.da.wnf.of_mem_subs hv) F.wX wπ h F.lt_tg)
      (fun _ _ h => h)
  have hCp : inC (emb (tg X) 0) (sh (emb (ar X) 0)) (emb (tg X) 0) = true := by
    rw [inC_emb F.dπ F.da F.dπ]
    exact inC_mono _ _ _ _ _ F.Cπ (fun v hv h => lt_transY (wπ.of_mem_subs hv) F.wX wπ h F.lt_tg)
      (fun _ _ h => h)
  have node_lt : ∀ w, D w → Node w → Lt w (tg X) → ∀ G, inC (emb w 0) G (emb (tg X) 0) = true := by
    intro w dw hw h G
    have := (lt_congr (cmp_emb dw F.dπ)).mpr h
    rw [hw.emb dw.wnf] at this ⊢
    exact inC_psi_iff.mpr (Or.inl this)
  have hCx : inC (emb (ix X) (lev X)) (emb (ix X) (lev X)) (emb (tg X) 0) = true := by
    refine emb_inC_of hn (fun m hm hmn => ?_) _ F.dξ F.idx
      (fun v dv hv _ hvx => (lt_congr (cmp_emb_idx hn dv F.dξ hv F.idx)).mpr hvx) (fun w hw => ?_)
    · have e : emb (.K m) 0 = pin m := by simp only [emb]; rw [ite_eq_right (by omega)]
      refine inC_xi_iff.mpr (Or.inl ?_)
      show Lt (pin m) _
      rw [← e]
      exact (lt_congr (cmp_emb (D.K hm) F.dπ)).mpr
        (lt_transY (WNF.K' hm) F.wX wπ (K_lt_node hX F.wX hmn) F.lt_tg)
    · have dw := F.dξ.of_mem_subs (fr_spec hw).1
      have h0 : ix X ≠ .zero := by intro e; rw [e] at hw; simp [fr] at hw
      have hwX := F.collξ h0 w dw.wnf ((idx_inC_iff hn wξ F.wX wξ F.idx (Or.inl rfl)
        (Nat.le_refl _)).mp F.Cξ w hw) (fr_spec hw).2
      exact node_lt w dw (fr_node hw) (lt_transY dw.wnf F.wX wπ hwX F.lt_tg) _
  have hw := wnf_sh iha (lev_emb0_le F.da.wnf)
  -- 目標が節点のときの Mahlo 添字
  have hnode : Node (tg X) → Lt (ix X) (ix (tg X)) → lev (tg X) = lev X → ix (tg X) ≠ .zero →
      WNF (.Psi (emb (ix X) (lev X)) (emb (tg X) 0) (sh (emb (ar X) 0))) := by
    intro hT hlt hl h0
    have T := nodeF hT F.dπ
    have hm := hT.emb T.wX
    refine WNF.mk_psi (m := emb (ix (tg X)) (lev (tg X))) ihξ ihπ hw ?_ hCa hCp hCx
      (by rw [hm]; rfl) ?_
    · rw [hm]
      have := emb_ne_zero (lev (tg X)) h0
      simpa [isRegTerm] using this
    · rw [hl]
      exact (lt_congr (cmp_emb_idx hn F.dξ T.dξ F.idx (by rw [← hl]; exact T.idx))).mpr hlt
  rcases hX with ⟨n, a, rfl⟩ | ⟨x, p, a, rfl⟩
  · have e : emb (.K n) 0 = pin n := by
      have := F.lev1
      simp only [lev] at this
      simp only [emb]; rw [ite_eq_right (by omega)]
    refine WNF.mk_psi (m := .plus A1 (ones n)) ihξ ihπ hw (by rw [tg, e]; rfl) hCa hCp hCx
      (by rw [tg, e]; rfl) ?_
    rcases F.capξ with h | h
    · have e : emb (succK n) n = A1 := by simp [emb, succK]
      rw [show ix (.Xi n a) = succK n from h, show lev (.Xi n a) = n from rfl, e]
      unfold Lt
      rw [cmp_eq, summands_plus, summands_principal (t := A1) rfl,
        cmpList_cons_cons_eq _ _ (cmpP_self _), summands_ones, List.replicate_succ, cmpList_nil_cons]
    · exact (emb_lt_A1 hn F.dξ F.idx h (summands_plus _ _)).1
  · have hP := F.wX.psi
    rcases hP.tgt with ⟨c, rfl, hs⟩ | ⟨n, q, rfl⟩ | ⟨ζ, κ, b, rfl, hζ⟩
    · have hx0 := lt_oneY hP.xiF hP.mlt
      subst hx0
      have wc := hP.piF.om.1
      have e : emb (.Om c) 0 = .Om (emb c 0) := by
        simp only [emb]; rw [ite_eq_right (ne_K0_one wc)]
      refine WNF.mk_psi (m := .one) ihξ ihπ hw ?_ hCa hCp hCx (by rw [tg, e]; rfl) (zero_lt (by decide))
      rw [tg, e]; exact isSucc_emb wc hs
    · exact hnode (Or.inl ⟨_, _, rfl⟩) hP.mlt rfl hP.piF.xi.2.2.1
    · exact hnode (Or.inr ⟨_, _, _, rfl⟩) hP.mlt rfl hζ

theorem wnf_emb : ∀ x, D x → WNF (emb x 0) ∧ ∀ n, 1 ≤ n → Idx n x → WNF (emb x n) := by
  intro x
  induction x using size_induction with
  | h x ih =>
  intro d
  have w := d.wnf
  -- 値としての像が標準形なら、`K_n` 以上の部分だけ見ればよい
  have low : WNF (emb x 0) → ∀ n, lev x ≤ n → WNF (emb x n) := fun h n hl => by
    rw [emb_low w hl]; exact h
  have node : Node x → WNF (emb x 0) := fun hX => by
    have F := nodeF hX d
    obtain ⟨s1, s2, s3⟩ := hX.size
    exact wnf_emb_node hX d ((ih _ s1 F.dξ).2 _ F.lev1 F.idx) (ih _ s2 F.dπ).1 (ih _ s3 F.da).1
  cases x with
  | zero => exact ⟨WNF.zero, fun _ _ _ => WNF.zero⟩
  | one => exact ⟨WNF.one, fun _ _ _ => WNF.one⟩
  | K m =>
    have hm := w.k
    constructor
    · simp only [emb]; rw [ite_eq_right (by omega)]; exact wnf_pin m
    · intro n _ _
      simp only [emb]
      split
      · exact WNF.K' (Nat.le_refl 1)
      · exact wnf_pin m
  | plus a b =>
    obtain ⟨wa, wb, hap, hb0⟩ := w.plus
    have iha := ih a (by size_omega) d.plus.1
    have ihb := ih b (by size_omega) d.plus.2
    have fin : ∀ n, WNF (emb a n) → WNF (emb b n) →
        (∀ h, h ∈ summands b → cmp (emb h n) (emb a n) = cmp h a) → WNF (emb (.plus a b) n) := by
      intro n ha hb hc
      simp only [emb]
      refine WNF.mk_plus ha hb (emb_principal n hap) (emb_ne_zero n hb0) ?_
      intro h rest hs
      rw [summands_emb n wb] at hs
      cases hs' : summands b with
      | nil => exact absurd hs' (summands_ne_nil hb0)
      | cons h' rest' =>
        rw [hs', List.map_cons, List.cons.injEq] at hs
        rw [← hs.1, hc h' (by rw [hs']; exact List.mem_cons_self)]
        exact w.plus_head hs'
    exact ⟨fin 0 iha.1 ihb.1 (fun h hh => cmp_emb (summands_D d.plus.2 hh).1 d.plus.1),
      fun n hn hi => fin n (iha.2 n hn hi.1) (ihb.2 n hn hi.2)
        (fun h hh => cmp_emb_idx hn (summands_D d.plus.2 hh).1 d.plus.1
          (idx_summands wb hi.2 h hh) hi.1)⟩
  | Om c =>
    have wc := w.om.1
    have ihc := (ih c (by size_omega) d.om).1
    have hc0 := w.om.2.1
    have h0 : WNF (emb (.Om c) 0) := by
      simp only [emb]
      rw [ite_eq_right (ne_K0_one wc)]
      refine WNF.om_ofY ihc (emb_ne_zero 0 hc0) ?_ ?_
      · intro m e
        have := lev_emb0 wc hc0
        rw [e] at this
        simp only [lev] at this
        have hm : m = 0 := by omega
        subst hm
        rw [e] at ihc
        exact not_wnf_K0 ihc
      · -- `c` は `Ω` の不動点でないので、像もそうでない
        have hnode : Node c → ∃ d a, c = .Psi .zero (.Om d) a := by
          rintro (⟨n, a, rfl⟩ | ⟨ξ, π, a, rfl⟩)
          · exact absurd w (fun h => not_WNF_om_OF (xiOF n a) h)
          · rcases wc.shape with ⟨d, rfl, rfl⟩ | hsh
            · exact ⟨_, a, rfl⟩
            · exact absurd w (fun h => not_WNF_om_OF (IsOF.psi wc (notOm_of_shape hsh)) h)
        rintro hof
        cases c with
        | zero => exact hc0 rfl
        | one => rcases hof with ⟨_, _, e⟩ | ⟨_, _, _, e, -⟩ <;> cases e
        | plus a b => rcases hof with ⟨_, _, e⟩ | ⟨_, _, _, e, -⟩ <;> cases e
        | K m => exact w.om_ne_k rfl
        | Om c' =>
          simp only [emb] at hof
          rw [ite_eq_right (ne_K0_one wc.om.1)] at hof
          rcases hof with ⟨_, _, e⟩ | ⟨_, _, _, e, -⟩ <;> cases e
        | Xi n a => obtain ⟨_, _, e⟩ := hnode (Or.inl ⟨_, _, rfl⟩); cases e
        | Psi ξ π a =>
          obtain ⟨d', a', e⟩ := hnode (Or.inr ⟨_, _, _, rfl⟩)
          injection e with e1 e2 e3
          subst e1; subst e2
          have h1 := ne_succK0 wc.psi.piF
          simp only [emb] at hof
          rw [ite_eq_right h1, ite_eq_right (ne_K0_one wc.psi.piF.om.1)] at hof
          rcases hof with ⟨_, _, e⟩ | ⟨_, _, _, e, -, h⟩
          · cases e
          · injection e with _ e2
            exact h _ e2.symm
    refine ⟨h0, fun n _ hi => ?_⟩
    rcases hi with rfl | hi
    · have e : emb (.Om (.plus (.K n) .one)) n = A1 := by simp [emb]
      rw [e]; exact wnf_A1
    · exact low h0 n hi
  | Xi m a => exact ⟨node (Or.inl ⟨_, _, rfl⟩), fun n _ hi => low (node (Or.inl ⟨_, _, rfl⟩)) n hi⟩
  | Psi x p b =>
    have h0 := node (Or.inr ⟨_, _, _, rfl⟩)
    refine ⟨h0, fun n hn hi => ?_⟩
    rcases hi with hi | ⟨rfl, rfl, hb, hi⟩
    · exact low h0 n hi
    · have db := d.psi.2.2
      have ihb := (ih b (by size_omega) db).2 n hn hi
      have e : emb (.Psi .zero (succK n) b) n = .Psi .zero A1 (emb b n) := by simp [emb]
      rw [e]
      refine WNF.mk_psi (m := .one) WNF.zero wnf_A1 ihb rfl ?_ (inC_A1 1 _ _) (inC_zero _ _) rfl
        (zero_lt (by decide))
      refine emb_inC_of hn (fun m _ _ => inC_xi_iff.mpr (Or.inl (lt_of_lev_lt'
        (show lev (pin m) < lev A1 from Nat.lt_succ_self 1)))) b db hi
        (fun v dv hv _ h => (lt_congr (cmp_emb_idx hn dv db hv hi)).mpr h) (fun w hw => ?_)
      have dw := db.of_mem_subs (fr_spec hw).1
      have hl := lev_emb0_le dw.wnf
      rw [Node.emb (fr_node hw) dw.wnf] at hl ⊢
      exact inC_psi_iff.mpr (Or.inl (lt_of_lev_lt' (Nat.lt_succ_of_le hl)))

/-! ### 可算な部分は一つの可算な項の下に収まる -/

/-- 像の崩壊の引数は全て `sh K_1` 未満 -/
theorem emb_inC_top (d' : Tm) : ∀ x, D x → inC (emb x 0) (sh (.K 1)) d' = true ∧
    ∀ n, 1 ≤ n → Idx n x → inC (emb x n) (sh (.K 1)) d' = true := by
  intro x
  induction x using size_induction with
  | h x ih =>
  intro d
  have low : inC (emb x 0) (sh (.K 1)) d' = true → ∀ n, lev x ≤ n →
      inC (emb x n) (sh (.K 1)) d' = true := fun h n hl => by rw [emb_low d.wnf hl]; exact h
  have node : Node x → inC (emb x 0) (sh (.K 1)) d' = true := fun hX => by
    have F := nodeF hX d
    obtain ⟨s1, s2, s3⟩ := hX.size
    rw [hX.emb F.wX]
    refine inC_psi_iff.mpr (Or.inr ⟨(ih _ s2 F.dπ).1, (ih _ s1 F.dξ).2 _ F.lev1 F.idx, ?_, ?_⟩)
    · rw [inC_sh]; exact (ih _ s3 F.da).1
    · exact (lt_congr (cmp_sh _ _)).mpr (lt_of_lev_lt' (Nat.lt_succ_of_le (lev_emb0_le F.da.wnf)))
  cases x with
  | zero => exact ⟨inC_zero _ _, fun _ _ _ => inC_zero _ _⟩
  | one => exact ⟨inC_one _ _, fun _ _ _ => inC_one _ _⟩
  | K m =>
    constructor
    · simp only [emb]; split
      · exact inC_K _ _ _
      · exact inC_pin _ _ _
    · intro n _ _
      simp only [emb]; split
      · exact inC_K _ _ _
      · exact inC_pin _ _ _
  | plus a b =>
    have iha := ih a (by size_omega) d.plus.1
    have ihb := ih b (by size_omega) d.plus.2
    simp only [emb, inC_plus, Bool.and_eq_true]
    exact ⟨⟨iha.1, ihb.1⟩, fun n hn hi => ⟨iha.2 n hn hi.1, ihb.2 n hn hi.2⟩⟩
  | Om c =>
    have h0 : inC (emb (.Om c) 0) (sh (.K 1)) d' = true := by
      simp only [emb]
      rw [ite_eq_right (ne_K0_one d.wnf.om.1), inC_om]
      exact (ih c (by size_omega) d.om).1
    refine ⟨h0, fun n _ hi => ?_⟩
    rcases hi with rfl | hi
    · simp only [emb, ↓reduceIte]; exact inC_A1 1 _ _
    · exact low h0 n hi
  | Xi m a => exact ⟨node (Or.inl ⟨_, _, rfl⟩), fun n _ hi => low (node (Or.inl ⟨_, _, rfl⟩)) n hi⟩
  | Psi x p b =>
    have h0 := node (Or.inr ⟨_, _, _, rfl⟩)
    refine ⟨h0, fun n hn hi => ?_⟩
    rcases hi with hi | ⟨rfl, rfl, hb, hi⟩
    · exact low h0 n hi
    · simp only [emb, ↓reduceIte]
      exact inC_psi_iff.mpr (Or.inr ⟨inC_A1 1 _ _, inC_zero _ _,
        (ih b (by size_omega) d.psi.2.2).2 n hn hi, (emb_lt_sh hn d.psi.2.2 hi hb _).1⟩)

end CompactOCF.W

namespace CompactOCF

open Tm W

/-- `Ψ^0_{Ω_1}(K_1^+ + K_1^+ + K_1)`。`K_1` しか使わない可算な標準形 -/
def top : Tm := .Psi .zero (.Om .one) (sh (.K 1))

theorem isNF_top : isNF top = true := by
  have w1 : WNF (.K 1) := WNF.K' (Nat.le_refl 1)
  have w2 : WNF (.plus A1 (.K 1)) := WNF.mk_plus wnf_A1 w1 rfl (by intro e; cases e) (by
    intro x rest hs
    rw [summands_principal rfl, List.cons.injEq] at hs
    rw [← hs.1, cmp_principal rfl rfl, (cmpP_K_succK 1).1]; decide)
  have w3 : WNF (sh (.K 1)) := WNF.mk_plus wnf_A1 w2 rfl (by intro e; cases e) (by
    intro x rest hs
    rw [summands_plus, List.cons.injEq] at hs
    rw [← hs.1, cmp_self]; decide)
  exact WNF.mk_psi (m := .one) WNF.zero WNF.om_one w3 rfl (by rw [inC_sh, inC_K])
    (by rw [inC_om, inC_one]) (inC_zero _ _) rfl (zero_lt (by decide))

theorem top_countable : lt top (.Om .one) = true := lt_iff_Lt.mpr (lt_psi_om_self _ _)

/-- 元の標準形の像は標準形 -/
theorem isNF_emb {t : Tm} (h : isNFOld t = true) : isNF (emb t 0) = true := (wnf_emb t h).1

/-- `emb` は元の標準形の順序を保つ -/
theorem lt_emb_iff {a b : Tm} (ha : isNFOld a = true) (hb : isNFOld b = true) :
    lt (emb a 0) (emb b 0) = lt a b := by
  unfold lt; rw [cmp_emb ha hb]

/-- 元の可算な標準形の像は `top` 未満 -/
theorem emb_lt_top {t : Tm} (h : isNFOld t = true) (hc : lt t (.Om .one) = true) :
    lt (emb t 0) top = true := by
  have h1 : D (.Om .one) := by
    show isNFOld (.Om .one) = true
    have := WNF.om_one.om.2.2
    simp [isNFOld, lt, this]
  have e : emb (.Om .one) 0 = .Om .one := by
    simp only [emb]; rw [ite_eq_right (by intro e; cases e)]
  have hlt : Lt (emb t 0) (.Om .one) := by
    rw [← e]; exact (lt_congr (cmp_emb h h1)).mpr (lt_iff_Lt.mp hc)
  exact lt_iff_Lt.mpr (coll_psiY isNF_top _ (isNF_emb h) (emb_inC_top _ t h).1 hlt)

/-- この体系の可算な標準形から元の体系の可算な標準形への狭義単調な写像は無い。元の可算な標準形は `isNF_of_old` で
    そのままこの体系に入るので、この体系は元の体系より真に強い -/
theorem no_embedding_into_old (g : Tm → Tm)
    (hg : ∀ t, isNF t = true → lt t (.Om .one) = true →
      isNFOld (g t) = true ∧ lt (g t) (.Om .one) = true)
    (hm : ∀ a b, isNF a = true → lt a (.Om .one) = true → isNF b = true → lt b (.Om .one) = true →
      lt a b = true → lt (g a) (g b) = true) : False := by
  have h1 : ∀ t, isNF t = true → lt t (.Om .one) = true →
      isNF (emb (g t) 0) = true ∧ lt (emb (g t) 0) top = true := fun t ht hc =>
    ⟨isNF_emb (hg t ht hc).1, emb_lt_top (hg t ht hc).1 (hg t ht hc).2⟩
  have h2 : ∀ t, isNF t = true → lt t (.Om .one) = true → lt (emb (g t) 0) (.Om .one) = true :=
    fun t ht hc => lt_iff_Lt.mpr (lt_transY (h1 t ht hc).1 isNF_top WNF.om_one
      (lt_iff_Lt.mp (h1 t ht hc).2) (lt_iff_Lt.mp top_countable))
  have key : ∀ t : NF, lt t.1 (.Om .one) = true → ¬ lt (emb (g t.1) 0) t.1 = true := by
    intro t
    induction t using wellFounded_NFLt.induction with
    | h t ih =>
      intro hc h
      have a1 := (h1 t.1 t.2 hc).1
      have a2 := h2 t.1 t.2 hc
      refine ih ⟨_, a1⟩ h a2 ?_
      rw [lt_emb_iff (hg _ a1 a2).1 (hg _ t.2 hc).1]
      exact hm _ _ a1 a2 t.2 hc h
  exact key ⟨top, isNF_top⟩ top_countable (h1 top isNF_top top_countable).2

end CompactOCF

/-- info: 'CompactOCF.isNF_emb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CompactOCF.isNF_emb

/-- info: 'CompactOCF.emb_lt_top' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CompactOCF.emb_lt_top

/-- info: 'CompactOCF.no_embedding_into_old' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CompactOCF.no_embedding_into_old
