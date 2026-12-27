import CompactV2.WF.Order

/-! 体系全体の整列性 `CompactOCF.wellFounded_isNF`（Rathjen の区別集合の方法）。

* 順序の性質 `FWOrder`（`instFWOrder`）と `GoodY` の補題から導く比較の道具：推移性・三分律・`Ω` と `Ω` の
  不動点・崩壊の性質・前線の証人・次の正則項。
* 区別集合と最大区別集合 `Wmax`、`Good α → α ∈ Wmax` の枠組み（Lemma 3.26、目標をたどる列）。
* `Wmax` が全ての項の構成で閉じること、標準形が全て `Wmax` に入ることと整列性。 -/

namespace CompactOCF.W

open Tm

theorem lt_transY {a b c : Tm} (ha : WNF a) (hb : WNF b) (hc : WNF c)
    (h1 : Lt a b) (h2 : Lt b c) : Lt a c :=
  FWOrder.trans ha hb hc h1 h2

theorem Lt.asymmY {a b : Tm} (ha : WNF a) (hb : WNF b) (h : Lt a b) : ¬ Lt b a := by
  unfold Lt at *
  rw [FWOrder.swap ha hb, h]
  decide

theorem lt_of_gtY {a b : Tm} (ha : WNF a) (hb : WNF b) (h : cmp a b = .gt) : Lt b a := by
  unfold Lt
  rw [FWOrder.swap ha hb, h]
  rfl

theorem triY {a b : Tm} (ha : WNF a) (hb : WNF b) : Lt a b ∨ a = b ∨ Lt b a := by
  cases e : cmp a b with
  | lt => exact Or.inl e
  | eq => exact Or.inr (Or.inl (FWOrder.eq ha hb e))
  | gt => exact Or.inr (Or.inr (lt_of_gtY ha hb e))

/-- `¬ a < b` なら `b ≤ a` -/
theorem le_of_not_ltY {a b : Tm} (ha : WNF a) (hb : WNF b) (h : ¬ Lt a b) : Le b a := by
  rcases triY ha hb with h' | h' | h'
  · exact absurd h' h
  · exact Or.inl h'.symm
  · exact Or.inr h'

/-- `cmp a b ≠ .gt` なら `a ≤ b` -/
theorem le_of_ne_gtY {a b : Tm} (ha : WNF a) (hb : WNF b) (h : cmp a b ≠ .gt) : Le a b := by
  cases e : cmp a b with
  | lt => exact Or.inr e
  | eq => exact Or.inl (FWOrder.eq ha hb e)
  | gt => exact absurd e h

theorem not_lt_of_leY {a b : Tm} (ha : WNF a) (hb : WNF b) (h : Le a b) : ¬ Lt b a := by
  rcases h with rfl | h
  · exact Lt.irrefl _
  · exact Lt.asymmY ha hb h

theorem lt_of_lt_of_leY {a b c : Tm} (ha : WNF a) (hb : WNF b) (hc : WNF c)
    (h1 : Lt a b) (h2 : Le b c) : Lt a c := by
  rcases h2 with rfl | h2
  · exact h1
  · exact lt_transY ha hb hc h1 h2

theorem lt_of_le_of_ltY {a b c : Tm} (ha : WNF a) (hb : WNF b) (hc : WNF c)
    (h1 : Le a b) (h2 : Lt b c) : Lt a c := by
  rcases h1 with rfl | h1
  · exact h2
  · exact lt_transY ha hb hc h1 h2

theorem le_transY {a b c : Tm} (ha : WNF a) (hb : WNF b) (hc : WNF c)
    (h1 : Le a b) (h2 : Le b c) : Le a c := by
  rcases h1 with rfl | h1
  · exact h2
  · exact Or.inr (lt_of_lt_of_leY ha hb hc h1 h2)

theorem le_antisymmY {a b : Tm} (ha : WNF a) (hb : WNF b) (h1 : Le a b) (h2 : Le b a) :
    a = b := by
  rcases h1 with e | h1
  · exact e
  · exact absurd h1 (not_lt_of_leY hb ha h2)

theorem eq_of_cmpP_eqY {x y : Tm} (hx : WNF x) (hy : WNF y) (hpx : isPrincipal x = true)
    (hpy : isPrincipal y = true) (h : cmpP x y = .eq) : x = y := by
  apply FWOrder.eq hx hy
  rw [cmp_principal hpx hpy, h]

theorem lt_plus_rightY {a b : Tm} (h : WNF (.plus a b)) : Lt b (.plus a b) :=
  (goodY3 h h h).lt_plus_right (mem3_a _ _ _)

/-- 主要項 `x` について `x < a + b` ⟺ `x ≤ a` -/
theorem lt_prin_plus_iffY {x a b : Tm} (hx : WNF x) (hxp : isPrincipal x = true)
    (h : WNF (.plus a b)) : Lt x (.plus a b) ↔ Le x a := by
  obtain ⟨ha, -, hap, hb0⟩ := h.plus
  have hL : Lt x (.plus a b) ↔ cmpP x a ≠ .gt := by
    unfold Lt
    rw [cmp_eq, summands_principal hxp, summands_plus]
    cases e : cmpP x a with
    | lt => rw [cmpList_cons_cons_ne _ _ (by rw [e]; decide), e]; simp
    | eq =>
      rw [cmpList_cons_cons_eq _ _ e]
      cases hs : summands b with
      | nil => exact absurd hs (summands_ne_nil hb0)
      | cons _ _ => rw [cmpList_nil_cons]; simp
    | gt => rw [cmpList_cons_cons_ne _ _ (by rw [e]; decide), e]; simp
  rw [hL]
  constructor
  · intro h'
    exact le_of_ne_gtY hx ha (by rwa [cmp_principal hxp hap])
  · intro h'
    rw [← cmp_principal hxp hap]
    exact ne_gt_of_le h'

theorem lt_plus_plus_neY {a b a' b' : Tm} (h : WNF (.plus a b)) (h' : WNF (.plus a' b'))
    (hne : a ≠ a') : Lt (.plus a b) (.plus a' b') ↔ Lt a a' := by
  obtain ⟨ha, -, hap, -⟩ := h.plus
  obtain ⟨ha', -, hap', -⟩ := h'.plus
  have e : cmpP a a' ≠ .eq := fun e => hne (eq_of_cmpP_eqY ha ha' hap hap' e)
  rw [lt_principal_iff hap hap']
  unfold Lt
  rw [cmp_eq, summands_plus, summands_plus, cmpList_cons_cons_ne _ _ e]

theorem one_leY {c : Tm} (hc : WNF c) (h0 : c ≠ .zero) : Le .one c := by
  rcases triY WNF.one hc with h | h | h
  · exact Or.inr h
  · exact Or.inl h
  · exact absurd (lt_oneY hc h) h0

/-! ### `Ω` -/

theorem lt_om_iffY {a b : Tm} (ha : WNF a) (hb : WNF b) : Lt (.Om a) (.Om b) ↔ Lt a b :=
  (goodY3 ha hb hb).lt_om_iffS (mem3_a _ _ _) (mem3_b _ _ _)

theorem le_om_of_leY {a b : Tm} (ha : WNF a) (hb : WNF b) (h : Le a b) :
    Le (.Om a) (.Om b) := by
  rcases h with rfl | h
  · exact Or.inl rfl
  · exact Or.inr ((lt_om_iffY ha hb).mpr h)

/-- `Ψ^0_{Ω_c}(β) < Ω_e` ⟺ `c ≤ e` -/
theorem lt_psi_omY {c β e : Tm} (hψ : WNF (.Psi .zero (.Om c) β)) (he : WNF e) :
    Lt (.Psi .zero (.Om c) β) (.Om e) ↔ Le c e :=
  (goodY3 hψ he he).lt_psi_omS (mem3_a _ _ _) (mem3_b _ _ _)

theorem lt_K_omY {m : Nat} {e : Tm} (hm : 1 ≤ m) (he : WNF e) :
    Lt (.K m) (.Om e) ↔ Lt (.K m) e := by
  rcases Nat.lt_trichotomy (lev e) (m + 1) with hl | hl | hl
  · constructor
    · intro h; have := lev_le_of_lt_gen h; simp only [lev] at this; exfalso; omega
    · intro h; have := lev_le_of_lt_gen h; simp only [lev] at this; exfalso; omega
  · by_cases hek : e = .K m
    · subst hek
      constructor
      · intro h
        rw [lt_principal_iff rfl rfl, cmpP.eq_def] at h
        simp only [lev, Nat.lt_irrefl, ↓reduceIte] at h
        simp at h
      · intro h; exact absurd h (Lt.irrefl _)
    · constructor
      · intro _
        rcases triY (WNF.K' hm) he with h | h | h
        · exact h
        · exact absurd h.symm hek
        · have := (lt_K_iffY he hm).mp h; exfalso; omega
      · intro _
        rw [lt_principal_iff rfl rfl, cmpP.eq_def]
        simp only [lev, hl, Nat.lt_irrefl, ↓reduceIte]
        simp [hek]
  · constructor
    · intro _; exact lt_of_lev_lt' (by simp only [lev]; omega)
    · intro _; exact lt_of_lev_lt' (by simp only [lev]; omega)

/-! ### `Ω` の不動点 -/

theorem lt_OF_omG {e X : Tm} (hX : IsOF X) (hXF : WNF X) (he : WNF e) :
    Lt X (.Om e) ↔ Lt X e :=
  (goodY3 hXF he he).lt_OF_omS hX (mem3_a _ _ _) (mem3_b _ _ _)

/-- `Ω` の不動点 `X` と `Ψ^0_{Ω_c}(β)`：`X < Ψ_c(β)` ⟺ `X < c`（KL） -/
theorem lt_OF_psiOm {X c β : Tm} (hX : IsOF X) (hXF : WNF X)
    (hψ : WNF (.Psi .zero (.Om c) β)) :
    Lt X (.Psi .zero (.Om c) β) ↔ Lt X c :=
  (goodY3 hXF hψ hψ).lt_OF_psiOmS hX (mem3_a _ _ _) (mem3_b _ _ _)

/-! ### `Ξ` どうし -/

/-! ### 崩壊の性質 -/

/-- `Ψ^ξ_π(γ)` の崩壊の性質：`z ∈ C(γ, Ψ^ξ_π(γ))` で `z < π` なら `z < Ψ^ξ_π(γ)` -/
theorem coll_psiY {ξ π γ : Tm} (ht : WNF (.Psi ξ π γ)) :
    ∀ z, WNF z → inC z γ (.Psi ξ π γ) = true → Lt z π → Lt z (.Psi ξ π γ) :=
  fun z hz => (goodY3 ht hz hz).coll_psiS (mem3_a _ _ _) z (mem3_b _ _ _)

/-! ### 前線による言い換え -/

theorem inC_frY {R g0 g d x : Tm} (hx : WNF x) (hR : WNF R) (hd : WNF d) (hg0 : WNF g0)
    (hg : WNF g) (h0 : inC x g0 R = true) (hdR : Le d R) (hgg : Le g0 g) :
    inC x g d = true ↔ ∀ w, w ∈ fr R x → inC w g d = true :=
  inC_fr x h0 (fun _ hw hn hwd => hn (lt_of_lt_of_leY (hx.of_mem_subs hw) hd hR hwd hdR))
    (fun _ hv hvg => lt_of_lt_of_leY (hx.of_mem_subs hv) hg0 hg hvg hgg)

/-- 同じ階の `Ξ_n` どうしの比較の前線による言い換え -/
theorem ff_xiY {n : Nat} {α β : Tm} (hx : WNF (.Xi n α)) (hy : WNF (.Xi n β)) (hne : α ≠ β) :
    Lt (.Xi n α) (.Xi n β) ↔
      (Lt α β ∧ ∀ w, w ∈ fr (.K n) α → Lt w (.Xi n β)) ∨
        (Lt β α ∧ ∃ w, w ∈ fr (.K n) β ∧ ¬ Lt w (.Xi n α)) := by
  obtain ⟨hn, hαF, -, hαC⟩ := hx.xi
  obtain ⟨-, hβF, -, hβC⟩ := hy.xi
  have hK := WNF.K' hn
  have hxK : Lt (.Xi n α) (.K n) := (lt_K_iffY hx hn).mpr (Nat.le_refl _)
  have hyK : Lt (.Xi n β) (.K n) := (lt_K_iffY hy hn).mpr (Nat.le_refl _)
  have collx : ∀ w, w ∈ fr (.K n) β → inC w α (.Xi n α) = true → Lt w (.Xi n α) :=
    fun w hw h => coll_xi0 hx w (hβF.of_mem_subs (fr_spec hw).1) h (fr_spec hw).2
  have colly : ∀ w, w ∈ fr (.K n) α → inC w β (.Xi n β) = true → Lt w (.Xi n β) :=
    fun w hw h => coll_xi0 hy w (hαF.of_mem_subs (fr_spec hw).1) h (fr_spec hw).2
  rw [lt_xi_xi0 hne]
  constructor
  · rintro (⟨hab, h⟩ | ⟨hba, h⟩)
    · exact Or.inl ⟨hab, (fr_inC_iff colly).mp
        ((inC_frY hαF hK hy hαF hβF hαC (Or.inr hyK) (Or.inr hab)).mp h)⟩
    · refine Or.inr ⟨hba, (fr_inC_false_iff collx).mp ?_⟩
      intro h'
      rw [(inC_frY hβF hK hx hβF hαF hβC (Or.inr hxK) (Or.inr hba)).mpr h'] at h
      cases h
  · rintro (⟨hab, h⟩ | ⟨hba, h⟩)
    · exact Or.inl ⟨hab, (inC_frY hαF hK hy hαF hβF hαC (Or.inr hyK) (Or.inr hab)).mpr
        ((fr_inC_iff colly).mpr h)⟩
    · refine Or.inr ⟨hba, ?_⟩
      cases e : inC β α (Tm.Xi n α)
      · rfl
      · exact absurd ((inC_frY hβF hK hx hβF hαF hβC (Or.inr hxK) (Or.inr hba)).mp e)
          ((fr_inC_false_iff collx).mpr h)

/-! ### 前線の証人 -/

/-- `(2)`：`a ≤ d` で `a`・`ξ`・`π` のどれかが `C(d, x)` に入らない（`x < π`）なら、`Ψ^ξ_π(a)` の引数・目標・
    Mahlo 添字の前線（`π` について）に `x` 未満でない元がある -/
theorem wit_c2 {ξ π a x d : Tm} (hy : WNF (.Psi ξ π a)) (hx : WNF x) (hd : WNF d)
    (had : Le a d) (hxπ : Lt x π)
    (hn : ¬ (inC a d x = true ∧ inC ξ d x = true ∧ inC π d x = true)) :
    ∃ w, (w ∈ fr π a ∨ w ∈ fr π π ∨ w ∈ fr π ξ) ∧ ¬ Lt w x := by
  have hP := hy.psi
  by_cases ha : ∀ w, w ∈ fr π a → Lt w x
  · by_cases hπ : ∀ w, w ∈ fr π π → Lt w x
    · by_cases hξ : ∀ w, w ∈ fr π ξ → Lt w x
      · exfalso
        apply hn
        exact ⟨(inC_frY hP.aF hP.piF hx hP.aF hd hP.Ca (Or.inr hxπ) had).mpr
            (fun w hw => inC_of_lt_node (fr_node hw) (ha w hw)),
          (inC_frY hP.xiF hP.piF hx hP.aF hd hy.xi_Ca (Or.inr hxπ) had).mpr
            (fun w hw => inC_of_lt_node (fr_node hw) (hξ w hw)),
          (inC_frY hP.piF hP.piF hx hP.aF hd hP.Cpi (Or.inr hxπ) had).mpr
            (fun w hw => inC_of_lt_node (fr_node hw) (hπ w hw))⟩
      · obtain ⟨w, hw, hw'⟩ := exists_of_not_forall_mem _ hξ
        exact ⟨w, Or.inr (Or.inr hw), hw'⟩
    · obtain ⟨w, hw, hw'⟩ := exists_of_not_forall_mem _ hπ
      exact ⟨w, Or.inr (Or.inl hw), hw'⟩
  · obtain ⟨w, hw, hw'⟩ := exists_of_not_forall_mem _ ha
    exact ⟨w, Or.inl hw, hw'⟩

/-- `(4)`：`ξ < σ` で `ξ ∉ C(σ, x)`（`x < y = Ψ^ξ_π(a)`）なら、`ξ` の前線（`y` について）に `x` 未満でない
    元がある（`ξ ∈ C(ξ, y)` を使う） -/
theorem wit_c4 {ξ π a x σ : Tm} (hy : WNF (.Psi ξ π a)) (hx : WNF x) (hσ : WNF σ)
    (hxy : Lt x (.Psi ξ π a)) (hξσ : Lt ξ σ) (hn : inC ξ σ x = false) :
    ∃ w, w ∈ fr (.Psi ξ π a) ξ ∧ ¬ Lt w x := by
  have hP := hy.psi
  by_cases h : ∀ w, w ∈ fr (.Psi ξ π a) ξ → Lt w x
  · exfalso
    rw [(inC_frY hP.xiF hy hx hP.xiF hσ (FWOrder.ms hy) (Or.inr hxy) (Or.inr hξσ)).mpr
      (fun w hw => inC_of_lt_node (fr_node hw) (h w hw))] at hn
    cases hn
  · exact exists_of_not_forall_mem _ h

/-- `x = Ψ^ξ_π(a) < Ξ_n(b) < π` なら `b < a` で、`b` の前線（`K_n` について）に `x` 未満でない元がある -/
theorem wit_psi_xi {ξ π a b : Tm} {n : Nat} (hx : WNF (.Psi ξ π a)) (hy : WNF (.Xi n b))
    (hl : lev π = n) (h : Lt (.Psi ξ π a) (.Xi n b)) (hyπ : Lt (.Xi n b) π) :
    Lt b a ∧ ∃ w, w ∈ fr (.K n) b ∧ ¬ Lt w (.Psi ξ π a) := by
  have hπF := hx.psi.piF
  have haF := hx.psi.aF
  obtain ⟨hn, hbF, -, hbC⟩ := hy.xi
  rcases (lt_psi_xiY hl).mp h with h1 | ⟨hba, hn'⟩
  · exact absurd hyπ (not_lt_of_leY hπF hy (le_of_ne_gtY hπF hy h1))
  · refine ⟨hba, ?_⟩
    have hxK : Lt (.Psi ξ π a) (.K n) := (lt_K_iffY hx hn).mpr (by simp only [lev]; omega)
    by_cases hb : ∀ w, w ∈ fr (.K n) b → Lt w (.Psi ξ π a)
    · exfalso
      rw [(inC_frY hbF (WNF.K' hn) hx hbF haF hbC (Or.inr hxK) (Or.inr hba)).mpr
        (fun w hw => inC_of_lt_node (fr_node hw) (hb w hw))] at hn'
      cases hn'
    · exact exists_of_not_forall_mem _ hb

/-- 前線の取り替え：`R' ≤ R` で `R` についての前線の元が `R'` 未満なら、`R'` についての前線の元 -/
theorem fr_sub {R R' : Tm} (hR : WNF R) (hR' : WNF R') (hle : Le R' R) {x w : Tm}
    (hx : WNF x) (hw : w ∈ fr R x) (hwR : Lt w R') : w ∈ fr R' x :=
  (goodY3 hR hR' hx).fr_sub (mem3_a _ _ _) (mem3_b _ _ _) (mem3_c _ _ _) hle hw hwR

/-- `z < c` なら `z + 1 ≤ c` -/
theorem succT_leY {z c : Tm} (hz : WNF z) (hc : WNF c) (h : Lt z c) : Le (succT z) c :=
  (goodY3 (succT_WNF hz) hc hc).succT_le (mem3_b _ _ _) (mem3_a _ _ _) h

/-- `Ω` の不動点 `X` より小さい `z` について `z + 1 < X` -/
theorem succT_lt_OF {z X : Tm} (hX : IsOF X) (hz : WNF z) (hXF : WNF X) (h : Lt z X) :
    Lt (succT z) X := by
  rcases succT_leY hz hXF h with e | h'
  · exact absurd e (succT_ne_principal z hX.principal
      (by rcases hX with ⟨n, a, rfl⟩ | ⟨ξ, π, a, rfl, -, -⟩ <;> intro e <;> cases e))
  · exact h'

/-! ### `Ω_z` の標準形 -/

/-- `0`・`K_m`・`Ω` の不動点でない標準形 `z` について `Ω_z` は標準形 -/
theorem WNF.om_ofY {z : Tm} (hz : WNF z) (h0 : z ≠ .zero) (hK : ∀ m, z ≠ .K m)
    (hX : ¬ IsOF z) : WNF (.Om z) := by
  have hlt : Lt z (.Om z) := by
    cases hs : summands z with
    | nil => exact absurd hs (summands_ne_nil h0)
    | cons h rest =>
      have hh := summands_WNF z hz h (by rw [hs]; exact List.mem_cons_self)
      have hle := head_leY hz hs
      have : Lt h (.Om z) := by
        cases h with
        | zero => simp [isPrincipal] at hh
        | plus _ _ => simp [isPrincipal] at hh
        | K m =>
          rcases hle with e | e
          · exact absurd e.symm (hK m)
          · exact (lt_K_omY hh.1.k hz).mpr e
        | Xi n a =>
          rcases hle with e | e
          · exact absurd (e ▸ Or.inl ⟨n, a, rfl⟩) hX
          · exact (lt_OF_omG (Or.inl ⟨n, a, rfl⟩) hh.1 hz).mpr e
        | one =>
          have hl : 1 ≤ lev z := lev_posY hz h0
          rcases Nat.lt_or_eq_of_le hl with hl | hl
          · rw [lt_principal_iff rfl rfl, cmpP_of_lev_lt (by simp only [lev]; exact hl)]
          · rw [lt_principal_iff rfl rfl, cmpP.eq_def]
            simp only [lev, ← hl, Nat.lt_irrefl, ↓reduceIte]
        | Om x =>
          have hx := hh.1.om
          rw [lt_om_iffY hx.1 hz]
          exact lt_of_lt_of_leY hx.1 hh.1 hz hx.2.2 hle
        | Psi s p β =>
          rcases hh.1.shape with ⟨c, rfl, rfl⟩ | hsh
          · exact (lt_psi_omY hh.1 hz).mpr
              (Or.inr (lt_of_lt_of_leY hh.1.psiOm.1 hh.1 hz (FWOrder.cx hh.1) hle))
          · rcases hle with e | e
            · exact absurd (e ▸ IsOF.psi hh.1 (notOm_of_shape hsh)) hX
            · exact (lt_OF_omG (IsOF.psi hh.1 (notOm_of_shape hsh)) hh.1 hz).mpr e
      exact lt_of_head_lt rfl hs ((lt_principal_iff hh.2 rfl).mp this)
  show isNF (.Om z) = true
  simp only [isNF, Bool.and_eq_true, bne_iff_ne, ne_eq]
  refine ⟨⟨hz, h0⟩, ?_⟩
  unfold lt
  unfold Lt at hlt
  simp [hlt]

theorem WNF.om_succT {z : Tm} (hz : WNF z) : WNF (.Om (succT z)) :=
  WNF.om_ofY (succT_WNF hz) (succT_ne_zero z) (succT_ne_K z)
    (by rintro (⟨n, a, e⟩ | ⟨ξ, π, a, e, -, -⟩) <;> cases z <;> simp [succT] at e)

theorem WNF.om_one : WNF (.Om .one) :=
  WNF.om_ofY WNF.one (by intro e; cases e) (fun _ e => by cases e)
    (by rintro (⟨n, a, e⟩ | ⟨ξ, π, a, e, -, -⟩) <;> cases e)

/-! ### 次の正則項 -/

theorem nr_specY : ∀ t : Tm, WNF t → WNF (nrY t) ∧ IsRegY (nrY t) ∧ Lt t (nrY t)
  | .zero, _ => ⟨WNF.om_one, Or.inl ⟨.one, rfl, rfl⟩, zero_lt (by intro e; cases e)⟩
  | .one, _ => ⟨WNF.om_one, Or.inl ⟨.one, rfl, rfl⟩, WNF.om_one.om.2.2⟩
  | .K _, ht => ⟨WNF.om_succT ht, Or.inl ⟨_, rfl, isSucc_succT _⟩,
      (lt_K_omY ht.k (succT_WNF ht)).mpr (lt_succT _)⟩
  | .plus a _, ht => by
    obtain ⟨ha, -, -, -⟩ := ht.plus
    obtain ⟨h1, h2, h3⟩ := nr_specY a ha
    refine ⟨h1, h2, (lt_plus_prin_iffY ht ?_).mpr h3⟩
    show isPrincipal (nrY a) = true
    rcases h2 with ⟨c, e, -⟩ | ⟨n, e⟩ | ⟨n, p, e⟩ | ⟨ζ, κ, b, e, -⟩ <;> rw [e] <;> rfl
  | .Om a, ht => ⟨WNF.om_succT ht.om.1, Or.inl ⟨_, rfl, isSucc_succT _⟩,
      (lt_om_iffY ht.om.1 (succT_WNF ht.om.1)).mpr (lt_succT _)⟩
  | .Xi n a, ht => ⟨WNF.om_succT ht, Or.inl ⟨_, rfl, isSucc_succT _⟩,
      (lt_OF_omG (Or.inl ⟨n, a, rfl⟩) ht (succT_WNF ht)).mpr (lt_succT _)⟩
  | .Psi ξ p a, ht => by
    rcases ht.shape with ⟨c, rfl, rfl⟩ | hsh
    · exact ⟨ht.psi.piF, Or.inl ⟨c, rfl, ht.psiOm.2.2.1⟩, lt_psi_om_self c a⟩
    · rw [nrY_psi (notOm_of_shape hsh)]
      exact ⟨WNF.om_succT ht, Or.inl ⟨_, rfl, isSucc_succT _⟩,
        (lt_OF_omG (IsOF.psi ht (notOm_of_shape hsh)) ht (succT_WNF ht)).mpr (lt_succT _)⟩

theorem nr_lt_KY {t : Tm} {m : Nat} (ht : WNF t) (hm : 1 ≤ m) (h : Lt t (.K m)) :
    Lt (nrY t) (.K m) := by
  rw [lt_K_iffY (nr_specY t ht).1 hm]
  by_cases h0 : t = .zero
  · subst h0
    show 1 ≤ m
    exact hm
  · rw [lev_nrY ht h0]
    exact (lt_K_iffY ht hm).mp h

theorem nr_le_omY : ∀ t : Tm, WNF t → ∀ c : Tm, WNF (.Om c) → Lt t (.Om c) →
    Le (nrY t) (.Om c)
  | .zero, _, _, hc, _ | .one, _, _, hc, _ =>
    le_om_of_leY WNF.one hc.om.1 (one_leY hc.om.1 hc.om.2.1)
  | .K _, ht, _, hc, h =>
    le_om_of_leY (succT_WNF ht) hc.om.1 (succT_leY ht hc.om.1 ((lt_K_omY ht.k hc.om.1).mp h))
  | .plus a _, ht, c, hc, h => by
    obtain ⟨ha, -, -, -⟩ := ht.plus
    exact nr_le_omY a ha c hc (lt_transY ha ht hc (lt_plus_leftY ht) h)
  | .Om _, ht, _, hc, h =>
    le_om_of_leY (succT_WNF ht.om.1) hc.om.1
      (succT_leY ht.om.1 hc.om.1 ((lt_om_iffY ht.om.1 hc.om.1).mp h))
  | .Xi n a, ht, _, hc, h =>
    le_om_of_leY (succT_WNF ht) hc.om.1
      (succT_leY ht hc.om.1 ((lt_OF_omG (Or.inl ⟨n, a, rfl⟩) ht hc.om.1).mp h))
  | .Psi ξ p a, ht, _, hc, h => by
    rcases ht.shape with ⟨c', rfl, rfl⟩ | hsh
    · exact le_om_of_leY ht.psiOm.1 hc.om.1 ((lt_psi_omY ht hc.om.1).mp h)
    · rw [nrY_psi (notOm_of_shape hsh)]
      exact le_om_of_leY (succT_WNF ht) hc.om.1
          (succT_leY ht hc.om.1 ((lt_OF_omG (IsOF.psi ht (notOm_of_shape hsh)) ht hc.om.1).mp h))

theorem nr_lt_OFY : ∀ t : Tm, WNF t → ∀ {X : Tm}, IsOF X → WNF X → Lt t X → Lt (nrY t) X
  | .zero, _, X, hO, hX, _ | .one, _, X, hO, hX, _ => by
    have h1 : Lt .one X := by
      rcases one_leY hX (by rintro rfl; rcases hO with ⟨n, a, e⟩ | ⟨ξ, π, a, e, -, -⟩ <;> cases e)
        with e | h
      · rw [← e] at hO; rcases hO with ⟨n, a, e⟩ | ⟨ξ, π, a, e, -, -⟩ <;> cases e
      · exact h
    exact (lt_om_OFG hO).mpr h1
  | .K n, ht, X, hO, hX, h => (lt_om_OFG hO).mpr (succT_lt_OF hO ht hX h)
  | .plus a _, ht, _, hO, hX, h => by
    obtain ⟨ha, -, -, -⟩ := ht.plus
    exact nr_lt_OFY a ha hO hX (lt_transY ha ht hX (lt_plus_leftY ht) h)
  | .Om a, ht, X, hO, hX, h =>
    (lt_om_OFG hO).mpr (succT_lt_OF hO ht.om.1 hX ((lt_om_OFG hO).mp h))
  | .Xi n a, ht, X, hO, hX, h => (lt_om_OFG hO).mpr (succT_lt_OF hO ht hX h)
  | .Psi ξ p a, ht, X, hO, hX, h => by
    rcases ht.shape with ⟨c, rfl, rfl⟩ | hsh
    · -- `Ψ_c(a) < X` なら `c < X`
      have hs := ht.psiOm.2.2.1
      have hcF := ht.psiOm.1
      have hc : Lt c X := by
        rcases triY hcF hX with h' | e | h'
        · exact h'
        · subst e
          rcases hO with ⟨n, a, rfl⟩ | ⟨ξ, π, a, rfl, -, -⟩ <;> simp [isSucc, summands] at hs
        · exact absurd ((lt_OF_psiOm hO hX ht).mpr h') (Lt.asymmY ht hX h)
      exact (lt_om_OFG hO).mpr hc
    · rw [nrY_psi (notOm_of_shape hsh)]
      exact (lt_om_OFG hO).mpr (succT_lt_OF hO ht hX h)

/-- 次の正則項は `t` より大きい正則項の中で最小 -/
theorem nr_leastY (t : Tm) (ht : WNF t) (σ : Tm) (hσ : WNF σ) (hR : IsRegY σ) (h : Lt t σ) :
    Le (nrY t) σ := by
  rcases hR with ⟨c, rfl, -⟩ | ⟨m, rfl⟩ | ⟨m, q, rfl⟩ | ⟨ζ, κ, b, rfl, hζ⟩
  · exact nr_le_omY t ht c hσ h
  · exact Or.inr (nr_lt_KY ht hσ.k h)
  · exact Or.inr (nr_lt_OFY t ht (Or.inl ⟨m, q, rfl⟩) hσ h)
  · refine Or.inr (nr_lt_OFY t ht (IsOF.psi hσ ?_) hσ h)
    rcases hσ.shape with ⟨c, rfl, rfl⟩ | hsh
    · exact absurd rfl hζ
    · exact notOm_of_shape hsh

/-! ### 前線の元は項以下 -/

theorem fr_leY {R : Tm} (hR : WNF R) : ∀ {x w : Tm}, WNF x → w ∈ fr R x → Le w x
  | .zero, _, _, h | .one, _, _, h | .K _, _, _, h => by simp [fr] at h
  | .plus a b, w, hx, h => by
    obtain ⟨ha, hb, -, -⟩ := hx.plus
    have hw : WNF w := hx.of_mem_subs (fr_spec h).1
    rw [fr, List.mem_append] at h
    rcases h with h | h
    · exact Or.inr (lt_of_le_of_ltY hw ha hx (fr_leY hR ha h) (lt_plus_leftY hx))
    · exact Or.inr (lt_of_le_of_ltY hw hb hx (fr_leY hR hb h) (lt_plus_rightY hx))
  | .Om a, w, hx, h => by
    have hw : WNF w := hx.of_mem_subs (fr_spec h).1
    rw [fr] at h
    exact Or.inr (lt_of_le_of_ltY hw hx.om.1 hx (fr_leY hR hx.om.1 h) hx.om.2.2)
  | .Xi m a, w, hx, h => by
    have hw : WNF w := hx.of_mem_subs (fr_spec h).1
    have hwR := (fr_spec h).2
    rw [fr] at h
    by_cases hl : Lt (.Xi m a) R
    · simp only [hl, ↓reduceIte, List.mem_singleton] at h
      exact Or.inl h
    · exact Or.inr (lt_of_lt_of_leY hw hR hx hwR (le_of_not_ltY hx hR hl))
  | .Psi s p a, w, hx, h => by
    have hw : WNF w := hx.of_mem_subs (fr_spec h).1
    have hwR := (fr_spec h).2
    rw [fr] at h
    by_cases hl : Lt (.Psi s p a) R
    · simp only [hl, ↓reduceIte, List.mem_singleton] at h
      exact Or.inl h
    · exact Or.inr (lt_of_lt_of_leY hw hR hx hwR (le_of_not_ltY hx hR hl))
