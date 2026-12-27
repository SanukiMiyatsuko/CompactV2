import CompactV2.WF.Basic

/-! ## 区別集合

* `Hull I α X` は `C^α(X)`：`{0, 1} ∪ {K_n : I n} ∪ (X ∩ α)` を `+`、`Ω`、`Ξ_n`（`I n`、`α < K_n`）、`Ψ^ξ_π`（`α < π`）で
  閉じたもの。
* `WPart Y` は `Y` の整礎部分。
* 引数に上限が無いので、`K_n` を最大区別集合に入れるには、`K_n` より上の項（`Ξ_n` の引数になる項）の整礎性を先に知る必要が
  ある。そこで区別集合を土台つきで考える（`Ctx`）。土台 `B` は `θ`（`0` か `K_m`）未満の項の整礎な集まりで、番号は `I` に
  入るものだけを使う。
* `C.Dist X`：`X` は区別集合（`θ` 未満では `B` と一致し、`X` のある元以下の `α ≥ θ` について、`α` の次の正則項 `nrY α`
  未満では、`X` は `Hull I α X` の整礎部分と一致する）。
* `C.W` は区別集合全ての合併、`C.Good α` は `α ∈ C^α(W)` かつ `C^α(W) ∩ α ⊆ W` かつ `θ ≤ α`。

主な結果 `wmax_of_good_hyp`：`Good α` と拡張の仮定 `Hyp α` から `α ∈ W`。 -/

namespace CompactOCF.W.WFY

open Tm

inductive Hull (I : Nat → Prop) (α : Tm) (X : Tm → Prop) : Tm → Prop where
  | zero : Hull I α X .zero
  | one : Hull I α X .one
  | K {n : Nat} (hn : 1 ≤ n) (hI : I n) : Hull I α X (.K n)
  | mem {β : Tm} (hX : X β) (hw : WNF β) (hβ : Lt β α) : Hull I α X β
  | plus {a b : Tm} (hw : WNF (.plus a b)) (ha : Hull I α X a) (hb : Hull I α X b) :
      Hull I α X (.plus a b)
  | om {a : Tm} (hw : WNF (.Om a)) (ha : Hull I α X a) : Hull I α X (.Om a)
  | xi {n : Nat} {a : Tm} (hw : WNF (.Xi n a)) (hI : I n) (hα : Lt α (.K n))
      (ha : Hull I α X a) : Hull I α X (.Xi n a)
  | psi {ξ π a : Tm} (hw : WNF (.Psi ξ π a)) (hα : Lt α π) (hξ : Hull I α X ξ)
      (hσ : Hull I α X π) (ha : Hull I α X a) : Hull I α X (.Psi ξ π a)

def Rel (Y : Tm → Prop) (x y : Tm) : Prop := Y x ∧ Lt x y

def WPart (Y : Tm → Prop) (β : Tm) : Prop := Y β ∧ Acc (Rel Y) β

/-- 区別集合の土台 -/
structure Ctx where
  I : Nat → Prop
  θ : Tm
  B : Tm → Prop
  /-- 番号の集まりは下に閉じている -/
  down : ∀ i j, i ≤ j → I j → I i
  dec : ∀ n, I n ∨ ¬ I n
  hθ : θ = .zero ∨ ∃ m, 1 ≤ m ∧ I m ∧ θ = .K m
  wf : ∀ x, B x → WNF x
  lt : ∀ x, B x → Lt x θ
  acc : ∀ x, B x → Acc (Rel B) x
  good : ∀ x, Hull I θ B x → Lt x θ → B x
  frB : ∀ {R}, WNF R → ∀ x, B x → ∀ w, w ∈ fr R x → B w
  omB : ∀ c, B (.Om c) → B c

/-- 土台 `C` の上の区別集合 -/
def Ctx.Dist (C : Ctx) (X : Tm → Prop) : Prop :=
  (∀ β, X β → WNF β) ∧ (∀ β, Lt β C.θ → (X β ↔ C.B β)) ∧
    ∀ α, WNF α → Le C.θ α → (∃ δ, X δ ∧ Le α δ) →
      ∀ β, (WPart (Hull C.I α X) β ∧ Lt β (nrY α)) ↔ (X β ∧ Lt β (nrY α))

/-- 土台 `C` の上の最大区別集合 -/
def Ctx.W (C : Ctx) (β : Tm) : Prop := ∃ X, C.Dist X ∧ X β

def Ctx.Good (C : Ctx) (α : Tm) : Prop :=
  Hull C.I α C.W α ∧ (∀ β, Hull C.I α C.W β → Lt β α → C.W β) ∧ Le C.θ α

variable {C : Ctx} {I : Nat → Prop}

theorem Ctx.wθ (C : Ctx) : WNF C.θ := by
  rcases C.hθ with e | ⟨m, hm, -, e⟩
  · rw [e]; exact WNF.zero
  · rw [e]; exact WNF.K' hm

/-! ### 生成集合 -/

theorem Hull.wf_of {α : Tm} {X : Tm → Prop} {β : Tm} (h : Hull I α X β) : WNF β := by
  cases h with
  | zero => exact WNF.zero
  | one => exact WNF.one
  | K hn _ => exact WNF.K' hn
  | mem _ hw _ => exact hw
  | plus hw _ _ => exact hw
  | om hw _ => exact hw
  | xi hw _ _ _ => exact hw
  | psi hw _ _ _ _ => exact hw

/-- 生成集合の元を構成子ごとに写す（番号の条件・元・添字の条件を与えて） -/
theorem Hull.mapI {I J : Nat → Prop} {α β : Tm} {X Y : Tm → Prop} (hI : ∀ n, I n → J n)
    (hmem : ∀ γ, X γ → WNF γ → Lt γ α → Hull J β Y γ)
    (hreg : ∀ σ, WNF σ → IsRegY σ → Lt α σ → Lt β σ) {γ : Tm}
    (h : Hull I α X γ) : Hull J β Y γ := by
  induction h with
  | zero => exact Hull.zero
  | one => exact Hull.one
  | K hn hi => exact Hull.K hn (hI _ hi)
  | mem hX hw hlt => exact hmem _ hX hw hlt
  | plus hw _ _ iha ihb => exact Hull.plus hw iha ihb
  | om hw _ iha => exact Hull.om hw iha
  | xi hw hi hα _ iha =>
    exact Hull.xi hw (hI _ hi) (hreg _ (WNF.K' hw.xi.1) (IsRegY.K _) hα) iha
  | psi hw hα _ _ _ ihξ ihσ iha =>
    exact Hull.psi hw (hreg _ hw.psi.piF (IsRegY.tgt hw) hα) ihξ ihσ iha

theorem Hull.map {α β : Tm} {X Y : Tm → Prop}
    (hmem : ∀ γ, X γ → WNF γ → Lt γ α → Hull I β Y γ)
    (hreg : ∀ σ, WNF σ → IsRegY σ → Lt α σ → Lt β σ) {γ : Tm}
    (h : Hull I α X γ) : Hull I β Y γ := h.mapI (fun _ h => h) hmem hreg

theorem Hull.mono {α : Tm} {X Y : Tm → Prop}
    (h : ∀ γ, X γ → WNF γ → Lt γ α → Y γ) {β : Tm} (hb : Hull I α X β) :
    Hull I α Y β :=
  hb.map (fun γ hX hw hlt => Hull.mem (h γ hX hw hlt) hw hlt) (fun _ _ _ h => h)

theorem Hull.congr {α : Tm} {X Y : Tm → Prop}
    (h : ∀ γ, WNF γ → Lt γ α → (X γ ↔ Y γ)) (β : Tm) :
    Hull I α X β ↔ Hull I α Y β :=
  ⟨Hull.mono (fun γ hX hw hlt => (h γ hw hlt).mp hX),
    Hull.mono (fun γ hY hw hlt => (h γ hw hlt).mpr hY)⟩

/-- `α` より大きい正則項は `nrY α` 未満の全ての項より大きい -/
theorem lt_of_lt_nr {α β σ : Tm} (wα : WNF α) (wβ : WNF β) (wσ : WNF σ)
    (hσR : IsRegY σ) (h1 : Lt α σ) (h2 : Lt β (nrY α)) : Lt β σ :=
  lt_of_lt_of_leY wβ (nr_specY α wα).1 wσ h2 (nr_leastY α wα σ wσ hσR h1)

/-- 次の正則項までの範囲でパラメタを上げる -/
theorem Hull.raise {α β : Tm} {X : Tm → Prop} (wα : WNF α) (wβ : WNF β)
    (h1 : Lt α β) (h2 : Lt β (nrY α)) {γ : Tm} (hγ : Hull I α X γ) :
    Hull I β X γ :=
  hγ.map (fun _ hX hw hlt => Hull.mem hX hw (lt_transY hw wα wβ hlt h1))
    (fun _ wσ hσR hσ => lt_of_lt_nr wα wβ wσ hσR hσ h2)

theorem Hull.lower_aux {X : Tm → Prop} {α : Tm} (HX : ∀ γ, X γ → Le α γ → Hull I γ X γ)
    (wα : WNF α) : ∀ γ β : Tm, WNF β → Le α β → Hull I β X γ →
      Hull I α X γ ∨ (X γ ∧ Lt γ β) := by
  intro γ
  induction γ using size_induction with
  | h γ ih =>
    intro β wβ hαβ h
    have conv : ∀ c : Tm, c.size < γ.size → Hull I β X c → Hull I α X c := by
      intro c hc hcβ
      have wc := hcβ.wf_of
      refine (ih c hc β wβ hαβ hcβ).elim id (fun ⟨hXc, _⟩ => ?_)
      by_cases hca : Lt c α
      · exact Hull.mem hXc wc hca
      · have hαc := le_of_not_ltY wc wα hca
        exact (ih c hc c wc hαc (HX c hXc hαc)).resolve_right (fun ⟨_, h⟩ => Lt.irrefl _ h)
    cases h with
    | zero => exact Or.inl Hull.zero
    | one => exact Or.inl Hull.one
    | K hn hi => exact Or.inl (Hull.K hn hi)
    | mem hX _ hlt => exact Or.inr ⟨hX, hlt⟩
    | plus hw ha hb =>
      exact Or.inl (Hull.plus hw (conv _ (by size_omega) ha) (conv _ (by size_omega) hb))
    | om hw ha => exact Or.inl (Hull.om hw (conv _ (by size_omega) ha))
    | xi hw hi hβK ha =>
      exact Or.inl (Hull.xi hw hi (lt_of_le_of_ltY wα wβ (WNF.K' hw.xi.1) hαβ hβK)
        (conv _ (by size_omega) ha))
    | psi hw hβσ hξ hσ ha =>
      exact Or.inl (Hull.psi hw (lt_of_le_of_ltY wα wβ hw.psi.piF hαβ hβσ) (conv _ (by size_omega) hξ)
        (conv _ (by size_omega) hσ) (conv _ (by size_omega) ha))

/-- `α ≤ β` なら `C^β(X) ⊆ C^α(X)`（`α` 以上の `X` の各元が自分の生成集合に入るとき） -/
theorem Hull.lower {X : Tm → Prop} {α β : Tm} (HX : ∀ γ, X γ → Le α γ → Hull I γ X γ)
    (wα : WNF α) (wβ : WNF β) (hαβ : Le α β) {γ : Tm} (h : Hull I β X γ) :
    Hull I α X γ := by
  have wγ := h.wf_of
  refine (Hull.lower_aux HX wα γ β wβ hαβ h).elim id (fun ⟨hX, _⟩ => ?_)
  by_cases hγα : Lt γ α
  · exact Hull.mem hX wγ hγα
  · have hαγ := le_of_not_ltY wγ wα hγα
    exact (Hull.lower_aux HX wα γ γ wγ hαγ (HX γ hX hαγ)).resolve_right
      (fun ⟨_, h⟩ => Lt.irrefl _ h)

theorem Hull.sub_of_lt_nr {X : Tm → Prop} {β γ : Tm} (HX : ∀ δ, X δ → Le γ δ → Hull I δ X δ)
    (wβ : WNF β) (wγ : WNF γ) (h : Lt γ (nrY β)) {x : Tm}
    (hx : Hull I β X x) : Hull I γ X x := by
  rcases triY wγ wβ with h' | rfl | h'
  · exact Hull.lower HX wγ wβ (Or.inr h') hx
  · exact hx
  · exact Hull.raise wβ wγ h' h hx

/-! ### 整礎部分 -/

theorem acc_of_below {Y Z : Tm → Prop} (hY : ∀ x, Y x → WNF x) :
    ∀ β : Tm, Acc (Rel Z) β → WNF β → (∀ x, Y x → Lt x β → Z x) →
      Acc (Rel Y) β := by
  intro β hacc
  induction hacc with
  | intro β _ ih =>
    intro wβ hb
    refine Acc.intro β ?_
    intro x hx
    exact ih x ⟨hb x hx.1 hx.2, hx.2⟩ (hY x hx.1)
      (fun x' hx' hx'x => hb x' hx' (lt_transY (hY x' hx') (hY x hx.1) wβ hx'x hx.2))

theorem acc_sub {Y Z : Tm → Prop} (h : ∀ x, Y x → Z x) :
    ∀ β : Tm, Acc (Rel Z) β → Acc (Rel Y) β := by
  intro β hacc
  induction hacc with
  | intro β _ ih =>
    exact Acc.intro β (fun x hx => ih x ⟨h x hx.1, hx.2⟩)

theorem WPart.congr {Y Z : Tm → Prop} (h : ∀ x, Y x ↔ Z x) (β : Tm) :
    WPart Y β ↔ WPart Z β :=
  Iff.intro (fun hb => ⟨(h β).mp hb.1, acc_sub (fun x hx => (h x).mpr hx) β hb.2⟩)
    (fun hb => ⟨(h β).mpr hb.1, acc_sub (fun x hx => (h x).mp hx) β hb.2⟩)

theorem WPart.down {Y : Tm → Prop} {β γ : Tm} (hβ : WPart Y β) (hγ : Y γ)
    (h : Lt γ β) : WPart Y γ :=
  ⟨hγ, hβ.2.inv ⟨hγ, h⟩⟩

/-! ### 区別集合 -/

theorem Ctx.Dist.mem_wf {X : Tm → Prop} (hX : C.Dist X) {β : Tm} (h : X β) : WNF β :=
  hX.1 β h

theorem Ctx.Dist.self {X : Tm → Prop} (hX : C.Dist X) {γ : Tm} (hθ : Le C.θ γ) (hγ : X γ) :
    WPart (Hull C.I γ X) γ := by
  have wγ := hX.mem_wf hγ
  exact ((hX.2.2 γ wγ hθ ⟨γ, hγ, Or.inl rfl⟩ γ).mpr ⟨hγ, (nr_specY γ wγ).2.2⟩).1

theorem Ctx.Dist.self_hull {X : Tm → Prop} (hX : C.Dist X) {γ : Tm} (hθ : Le C.θ γ) (hγ : X γ) :
    Hull C.I γ X γ :=
  (hX.self hθ hγ).1

theorem Ctx.Dist.acc {X : Tm → Prop} (hX : C.Dist X) {δ : Tm} (hδ : X δ) : Acc (Rel X) δ := by
  have wδ := hX.mem_wf hδ
  by_cases h : Lt δ C.θ
  · exact acc_of_below hX.1 δ (C.acc δ ((hX.2.1 δ h).mp hδ)) wδ
      (fun x hx hxδ => (hX.2.1 x (lt_transY (hX.mem_wf hx) wδ C.wθ hxδ h)).mp hx)
  · exact acc_of_below hX.1 δ (hX.self (le_of_not_ltY wδ C.wθ h) hδ).2 wδ
      (fun x hx hxδ => Hull.mem hx (hX.mem_wf hx) hxδ)

/-- 区別集合どうしの比較（`X` と `Y` に沿った二重の帰納法） -/
theorem dist_claim {X Y : Tm → Prop} (hX : C.Dist X) (hY : C.Dist Y) :
    ∀ δ, X δ → (∃ ε, Y ε ∧ Le δ ε) → Y δ ∧ (∀ ε, Y ε → Lt ε δ → X ε) := by
  intro δ hδ
  induction hX.acc hδ with
  | intro δ _ ihX =>
    intro hδY
    obtain ⟨ε₀, hε₀, hδε₀⟩ := hδY
    have wδ := hX.mem_wf hδ
    have wε₀ := hY.mem_wf hε₀
    have s1 : ∀ x, X x → Lt x δ → Y x := fun x hx hxδ =>
      (ihX x ⟨hx, hxδ⟩ hx
        ⟨ε₀, hε₀, Or.inr (lt_of_lt_of_leY (hX.mem_wf hx) wδ wε₀ hxδ hδε₀)⟩).1
    have key2 : ∀ ε, Acc (Rel Y) ε → Y ε → Lt ε δ → X ε := by
      intro ε hacc'
      induction hacc' with
      | intro ε _ ihY =>
        intro hε hεδ
        have wε := hY.mem_wf hε
        by_cases hεθ : Lt ε C.θ
        · exact (hX.2.1 ε hεθ).mpr ((hY.2.1 ε hεθ).mp hε)
        have hθε := le_of_not_ltY wε C.wθ hεθ
        have agree : ∀ γ, WNF γ → Lt γ ε → (X γ ↔ Y γ) := fun γ wγ hγε =>
          Iff.intro (fun hγ => s1 γ hγ (lt_transY wγ wε wδ hγε hεδ))
            (fun hγ => ihY γ ⟨hγ, hγε⟩ hγ (lt_transY wγ wε wδ hγε hεδ))
        have hxε : WPart (Hull C.I ε X) ε :=
          (WPart.congr (Hull.congr agree) ε).mpr (hY.self hθε hε)
        exact ((hX.2.2 ε wε hθε ⟨δ, hδ, Or.inr hεδ⟩ ε).mp ⟨hxε, (nr_specY ε wε).2.2⟩).1
    have s2 : ∀ ε, Y ε → Lt ε δ → X ε := fun ε hε => key2 ε (hY.acc hε) hε
    refine ⟨?_, s2⟩
    by_cases hδθ : Lt δ C.θ
    · exact (hY.2.1 δ hδθ).mpr ((hX.2.1 δ hδθ).mp hδ)
    have hθδ := le_of_not_ltY wδ C.wθ hδθ
    have agree : ∀ γ, WNF γ → Lt γ δ → (X γ ↔ Y γ) := fun γ _ hγδ =>
      Iff.intro (fun hγ => s1 γ hγ hγδ) (fun hγ => s2 γ hγ hγδ)
    have hyδ : WPart (Hull C.I δ Y) δ := (WPart.congr (Hull.congr agree) δ).mp (hX.self hθδ hδ)
    exact ((hY.2.2 δ wδ hθδ ⟨ε₀, hε₀, hδε₀⟩ δ).mp ⟨hyδ, (nr_specY δ wδ).2.2⟩).1

theorem dist_agree {X Y : Tm → Prop} (hX : C.Dist X) (hY : C.Dist Y) {α : Tm}
    (wα : WNF α) (hθ : Le C.θ α) (hαX : ∃ δ, X δ ∧ Le α δ) (hαY : ∃ ε, Y ε ∧ Le α ε) :
    ∀ β, Lt β (nrY α) → (X β ↔ Y β) := by
  obtain ⟨δ, hδ, hαδ⟩ := hαX
  obtain ⟨ε, hε, hαε⟩ := hαY
  have agree : ∀ γ, WNF γ → Lt γ α → (X γ ↔ Y γ) := fun γ wγ hγα =>
    Iff.intro
      (fun hγ => (dist_claim hX hY γ hγ
        ⟨ε, hε, Or.inr (lt_of_lt_of_leY wγ wα (hY.mem_wf hε) hγα hαε)⟩).1)
      (fun hγ => (dist_claim hY hX γ hγ
        ⟨δ, hδ, Or.inr (lt_of_lt_of_leY wγ wα (hX.mem_wf hδ) hγα hαδ)⟩).1)
  have hc := Hull.congr (I := C.I) agree
  intro β hβ
  exact Iff.intro
    (fun hb => ((hY.2.2 α wα hθ ⟨ε, hε, hαε⟩ β).mp
      ⟨(WPart.congr hc β).mp ((hX.2.2 α wα hθ ⟨δ, hδ, hαδ⟩ β).mpr ⟨hb, hβ⟩).1, hβ⟩).1)
    (fun hb => ((hX.2.2 α wα hθ ⟨δ, hδ, hαδ⟩ β).mp
      ⟨(WPart.congr hc β).mpr ((hY.2.2 α wα hθ ⟨ε, hε, hαε⟩ β).mpr ⟨hb, hβ⟩).1, hβ⟩).1)

/-! ### 最大区別集合 -/

/-- 土台そのものは区別集合 -/
theorem Ctx.distB (C : Ctx) : C.Dist C.B :=
  ⟨C.wf, fun _ _ => Iff.rfl, fun _ wα hθ ⟨δ, hδ, hαδ⟩ => absurd (C.lt δ hδ)
    (not_lt_of_leY C.wθ (C.wf δ hδ) (le_transY C.wθ wα (C.wf δ hδ) hθ hαδ))⟩

theorem wmax_iff {β : Tm} (h : Lt β C.θ) : C.W β ↔ C.B β :=
  ⟨fun ⟨_, hX, hβ⟩ => (hX.2.1 β h).mp hβ, fun hβ => ⟨C.B, C.distB, hβ⟩⟩

theorem wmax_dist : C.Dist C.W := by
  refine ⟨fun β hβ => hβ.elim (fun X h => h.1.mem_wf h.2), fun β h => wmax_iff h, ?_⟩
  intro α wα hθ hα β
  obtain ⟨δ, ⟨X₀, hX₀, hδ⟩, hαδ⟩ := hα
  have hnα := nr_specY α wα
  have agreeW : ∀ γ, Lt γ (nrY α) → (C.W γ ↔ X₀ γ) := by
    intro γ hγ
    refine Iff.intro ?_ (fun h => ⟨X₀, hX₀, h⟩)
    intro hW
    obtain ⟨Y, hY, hγY⟩ := hW
    have wγ := hY.mem_wf hγY
    by_cases hγθ : Lt γ C.θ
    · exact (hX₀.2.1 γ hγθ).mpr ((hY.2.1 γ hγθ).mp hγY)
    have hθγ := le_of_not_ltY wγ C.wθ hγθ
    by_cases hγα : Lt γ α
    · exact (dist_agree hX₀ hY wγ hθγ
        ⟨δ, hδ, Or.inr (lt_of_lt_of_leY wγ wα (hX₀.mem_wf hδ) hγα hαδ)⟩
        ⟨γ, hγY, Or.inl rfl⟩ γ (nr_specY γ wγ).2.2).mpr hγY
    · exact (dist_agree hX₀ hY wα hθ ⟨δ, hδ, hαδ⟩ ⟨γ, hγY, le_of_not_ltY wγ wα hγα⟩ γ hγ).mpr hγY
  have hc : ∀ x, Hull C.I α C.W x ↔ Hull C.I α X₀ x :=
    Hull.congr (fun γ wγ hγα => agreeW γ (lt_transY wγ wα hnα.1 hγα hnα.2.2))
  rw [WPart.congr hc β, hX₀.2.2 α wα hθ ⟨δ, hδ, hαδ⟩ β]
  exact Iff.intro (fun h => ⟨(agreeW β h.2).mpr h.1, h.2⟩)
    (fun h => ⟨(agreeW β h.2).mp h.1, h.2⟩)

theorem wmax_wf {β : Tm} (h : C.W β) : WNF β := wmax_dist.mem_wf h

theorem wmax_acc {δ : Tm} (h : C.W δ) : Acc (Rel C.W) δ := wmax_dist.acc h

theorem HW {α : Tm} (wα : WNF α) (hθ : Le C.θ α) :
    ∀ γ, C.W γ → Le α γ → Hull C.I γ C.W γ := fun _ h hαγ =>
  wmax_dist.self_hull (le_transY C.wθ wα (wmax_wf h) hθ hαγ) h

theorem wmax_hull {γ : Tm} (h : C.W γ) {β : Tm} (wβ : WNF β) (hθ : Le C.θ β) :
    Hull C.I β C.W γ := by
  have wγ := wmax_wf h
  by_cases h' : Lt γ β
  · exact Hull.mem h wγ h'
  · have hβγ := le_of_not_ltY wγ wβ h'
    exact Hull.lower (HW wβ hθ) wβ wγ hβγ (HW wβ hθ γ h hβγ)

/-- `C^α(W)`（`θ ≤ α`）の元で `θ` 未満のものは `W` に入る -/
theorem wmax_low {α β : Tm} (wα : WNF α) (hθ : Le C.θ α) (h : Hull C.I α C.W β)
    (hβ : Lt β C.θ) : C.W β :=
  (wmax_iff hβ).mpr (C.good β
    ((Hull.lower (HW C.wθ (Or.inl rfl)) C.wθ wα hθ h).mono (fun _ hX _ hlt => (wmax_iff hlt).mp hX))
    hβ)

/-- `C^β(W)` の元で、`β⁺` 未満の `W` の元以下のものは `W` に入る -/
theorem wmax_bounded {α β δ : Tm} (wβ : WNF β) (hθ : Le C.θ β) (hα : Hull C.I β C.W α)
    (hδ : C.W δ) (hαδ : Le α δ) (hδβ : Lt δ (nrY β)) : C.W α := by
  have wδ := wmax_wf hδ
  have wα := hα.wf_of
  by_cases hαθ : Lt α C.θ
  · exact wmax_low wβ hθ hα hαθ
  have hθδ := le_transY C.wθ wα wδ (le_of_not_ltY wα C.wθ hαθ) hαδ
  have hα' : Hull C.I δ C.W α := Hull.sub_of_lt_nr (HW wδ hθδ) wβ wδ hδβ hα
  rcases hαδ with e | hlt
  · rw [e]
    exact hδ
  · have hw := WPart.down (wmax_dist.self hθδ hδ) hα' hlt
    exact ((wmax_dist.2.2 δ wδ hθδ ⟨δ, hδ, Or.inl rfl⟩ α).mp
      ⟨hw, lt_transY wα wδ (nr_specY δ wδ).1 hlt (nr_specY δ wδ).2.2⟩).1

theorem wmax_good {γ : Tm} (h : C.W γ) (hθ : Le C.θ γ) : C.Good γ :=
  ⟨wmax_dist.self_hull hθ h, fun _ hβ hlt =>
    wmax_bounded (wmax_wf h) hθ hβ h (Or.inr hlt) (nr_specY _ (wmax_wf h)).2.2, hθ⟩

theorem acc_hull_of_wmax {μ δ : Tm} (hδ : C.W δ)
    (h : ∀ x, Hull C.I μ C.W x → Lt x δ → C.W x) : Acc (Rel (Hull C.I μ C.W)) δ :=
  acc_of_below (fun _ hx => hx.wf_of) δ (wmax_acc hδ) (wmax_wf hδ) h

/-! ### `W` の拡張 -/

/-- 拡張の仮定：`γ⁺ ≤ α`（`θ ≤ γ`）の `C^γ(W)` の整礎部分（`γ⁺` 未満）は `W` に入る -/
def Hyp (C : Ctx) (α : Tm) : Prop := ∀ γ, WNF γ → Le C.θ γ → Le (nrY γ) α → ∀ β,
  WPart (Hull C.I γ C.W) β → Lt β (nrY γ) → C.W β

def Ext (C : Ctx) (α β : Tm) : Prop := WPart (Hull C.I α C.W) β ∧ Lt β (nrY α)

theorem wmax_of_good_hyp {α : Tm} (hG : C.Good α) (hH : Hyp C α) : C.W α := by
  have wα := hG.1.wf_of
  have hθα := hG.2.2
  have hnα := nr_specY α wα
  have accα : ∀ x, C.W x → Lt x α → Acc (Rel (Hull C.I α C.W)) x := fun x hx hxα =>
    acc_hull_of_wmax hx (fun x' hx' hx'x =>
      hG.2.1 x' hx' (lt_transY hx'.wf_of (wmax_wf hx) wα hx'x hxα))
  have agree : ∀ β, Lt β α → (Ext C α β ↔ C.W β) := fun β hβα =>
    ⟨fun hb => hG.2.1 β hb.1.1 hβα, fun hb => ⟨⟨Hull.mem hb (wmax_wf hb) hβα, accα β hb hβα⟩,
      lt_transY (wmax_wf hb) wα hnα.1 hβα hnα.2.2⟩⟩
  have hYwf : ∀ β, Ext C α β → WNF β := fun β hb => hb.1.1.wf_of
  refine ⟨Ext C α, ⟨hYwf, fun β hβ => ?_, ?_⟩,
    ⟨⟨hG.1, Acc.intro α (fun x hx => accα x (hG.2.1 x hx.1 hx.2) hx.2)⟩, hnα.2.2⟩⟩
  · constructor
    · intro h
      exact (wmax_iff hβ).mp ((agree β (lt_of_lt_of_leY (hYwf β h) C.wθ wα hβ hθα)).mp h)
    · intro h
      exact (agree β (lt_of_lt_of_leY (C.wf β h) C.wθ wα hβ hθα)).mpr ((wmax_iff hβ).mpr h)
  intro γ wγ hθγ ⟨ε, hε, hγε⟩ β
  have hnγ := nr_specY γ wγ
  have hnγnα := nr_leastY γ wγ (nrY α) hnα.1 hnα.2.1
    (lt_of_le_of_ltY wγ (hYwf ε hε) hnα.1 hγε hε.2)
  have split : Le (nrY γ) α ∨ Lt α (nrY γ) :=
    (triY hnγ.1 wα).elim (fun h => Or.inl (Or.inr h))
      (fun h => h.elim (fun e => Or.inl (Or.inl e)) Or.inr)
  rcases split with hle | hgt
  · have hγα : Lt γ α := lt_of_lt_of_leY wγ hnγ.1 wα hnγ.2.2 hle
    rw [WPart.congr (Hull.congr (fun x wx hxγ => agree x (lt_transY wx wγ wα hxγ hγα))) β]
    constructor
    · intro hb
      exact ⟨(agree β (lt_of_lt_of_leY hb.1.1.wf_of hnγ.1 wα hb.2 hle)).mpr
        (hH γ wγ hθγ hle β hb.1 hb.2), hb.2⟩
    · intro hb
      have wb := hYwf β hb.1
      have hbW := (agree β (lt_of_lt_of_leY wb hnγ.1 wα hb.2 hle)).mp hb.1
      refine ⟨?_, hb.2⟩
      by_cases hβγ : Lt β γ
      · exact ⟨Hull.mem hbW wb hβγ, acc_hull_of_wmax hbW (fun x hx hxβ =>
          wmax_bounded wγ hθγ hx hbW (Or.inr hxβ) hb.2)⟩
      · exact ((wmax_dist.2.2 γ wγ hθγ ⟨β, hbW, le_of_not_ltY wb wγ hβγ⟩ β).mpr ⟨hbW, hb.2⟩).1
  · have heqn : nrY γ = nrY α :=
      le_antisymmY hnγ.1 hnα.1 hnγnα (nr_leastY α wα (nrY γ) hnγ.1 hnγ.2.1 hgt)
    have hc : ∀ x, Hull C.I γ (Ext C α) x ↔ Hull C.I α C.W x := by
      rcases triY wγ wα with hγα | rfl | hαγ
      · intro x
        rw [Hull.congr (fun x wx hxγ => agree x (lt_transY wx wγ wα hxγ hγα)) x]
        exact ⟨Hull.raise wγ wα hγα hgt, Hull.lower (HW wγ hθγ) wγ wα (Or.inr hγα)⟩
      · exact Hull.congr (fun x _ hxγ => agree x hxγ)
      · intro x
        exact ⟨Hull.map (fun _ hY _ _ => hY.1.1) (fun _ wσ _ h => lt_transY wα wγ wσ hαγ h),
          Hull.map (fun _ hW hw hlt => Hull.mem ((agree _ hlt).mpr hW) hw
            (lt_transY hw wα wγ hlt hαγ))
            (fun _ wσ hσR h => lt_of_lt_nr wα wγ wσ hσR h (by rw [← heqn]; exact hnγ.2.2))⟩
    rw [WPart.congr hc β, heqn]
    exact ⟨fun hb => ⟨⟨hb.1, hb.2⟩, hb.2⟩, fun hb => ⟨hb.1.1, hb.2⟩⟩

/-! ## `Good α → α ∈ W` の枠組み

* 生成集合 `C^θ(C.W)` の移し替え（`ν ≤ R` に一般化）・係数についての帰納法・前線は Mahlo 添字も含めて扱う。
* `(18)` の証明の場合 2（`case_two`）：`α = Ψ^ξ_π(a) < γ = Ψ^σ_κ(b)`（`γ < π ≤ β < κ`）の比較を
  Prop. 4.20 の (1)〜(4) で分ける。
* `Ψ^ξ`（`ξ > 0`）も崩壊の目標になるので、目標をたどる列 `Ch` は任意の長さになる。段階 3
  （`step_three`）は列をたどり（`chain_walk`、Arai の Lemma 6.38 の段階 3）、目標が `η` より大きい元に
  着けばそれを `C^η(C.W)` に移して `C.W` に入れ、列の行き着く先が `η` の崩壊になる場合だけを仮定
  `H15 C η` に任せる。`H15` は次の節で `η` の形ごとに示す。 -/

theorem fr_mem_psi_s {R s p a w : Tm} (hn : ¬ Lt (.Psi s p a) R) (h : w ∈ fr R s) :
    w ∈ fr R (.Psi s p a) := by
  rw [fr]; simp only [hn, ↓reduceIte, List.mem_append]; exact Or.inl (Or.inl h)

/-! ### 生成集合の間の移し替えと係数についての帰納法 -/

/-- 前線（`R` について）が `θ` 未満の `C^θ(C.W)` の元は、`ν ≤ R` なら `C^ν(C.W)` に入る -/
theorem hull_transfer {θ ν R : Tm} (wν : WNF ν) (hθν : Le C.θ ν) (wR : WNF R) (hνR : Le ν R) (S : Nat)
    (good : ∀ x, Hull C.I θ C.W x → Lt x θ → x.size < S → C.W x) :
    ∀ x, Hull C.I θ C.W x → x.size < S → (∀ w, w ∈ fr R x → Lt w θ) → Hull C.I ν C.W x := by
  intro x
  induction x using size_induction with
  | h x ih =>
    intro hx hs hfr
    by_cases hxθ : Lt x θ
    · exact wmax_hull (good x hx hxθ hs) wν hθν
    · cases hx with
      | zero => exact Hull.zero
      | one => exact Hull.one
      | K hn hi => exact Hull.K hn hi
      | mem _ _ hlt => exact absurd hlt hxθ
      | plus hw ha hb =>
        exact Hull.plus hw
          (ih _ (by size_omega) ha (by size_omega) (fun w h => hfr w (fr_mem_plus_l h)))
          (ih _ (by size_omega) hb (by size_omega) (fun w h => hfr w (fr_mem_plus_r h)))
      | om hw ha =>
        exact Hull.om hw
          (ih _ (by size_omega) ha (by size_omega) (fun w h => hfr w (fr_mem_om h)))
      | @xi n a hw hi _ ha =>
        have hnR : ¬ Lt (.Xi n a) R := fun hl => hxθ (hfr _ (fr_mem_xi_self hl))
        have wK := WNF.K' hw.xi.1
        have hνK : Lt ν (.K n) := lt_of_le_of_ltY wν wR wK hνR
          (lt_of_le_of_ltY wR hw wK (le_of_not_ltY hw wR hnR)
            ((lt_K_iffY hw hw.xi.1).mpr (Nat.le_refl _)))
        exact Hull.xi hw hi hνK (ih _ (by size_omega) ha (by size_omega)
          (fun w h => hfr w (fr_mem_xi hnR h)))
      | @psi ξ π a hw _ hξ hσ ha =>
        have hnR : ¬ Lt (.Psi ξ π a) R := fun hl => hxθ (hfr _ (fr_mem_psi_self hl))
        have wπ := hw.psi.piF
        have hνσ : Lt ν π := lt_of_le_of_ltY wν wR wπ hνR
          (lt_of_le_of_ltY wR hw wπ (le_of_not_ltY hw wR hnR) (lt_psi_targetY hw))
        exact Hull.psi hw hνσ
          (ih _ (by size_omega) hξ (by size_omega) (fun w h => hfr w (fr_mem_psi_s hnR h)))
          (ih _ (by size_omega) hσ (by size_omega) (fun w h => hfr w (fr_mem_psi_p hnR h)))
          (ih _ (by size_omega) ha (by size_omega) (fun w h => hfr w (fr_mem_psi_a hnR h)))

/-- `C^θ(C.W)` の元で、前線（`R` について）が `θ` 未満、`R` 以上の節点の引数が `g` 未満のものに
    ついての帰納法 -/
theorem coeff_induction {θ R g : Tm} (P : Tm → Prop) (S : Nat)
    (good : ∀ x, Hull C.I θ C.W x → Lt x θ → x.size < S → P x)
    (hzero : P .zero) (hone : P .one) (hK : ∀ {n : Nat}, 1 ≤ n → C.I n → P (.K n))
    (hplus : ∀ {a b : Tm}, WNF (.plus a b) → P a → P b → P (.plus a b))
    (hom : ∀ {a : Tm}, WNF (.Om a) → P a → P (.Om a))
    (hxi : ∀ {n : Nat} {a : Tm}, WNF (.Xi n a) → C.I n → Lt θ (.K n) → Lt a g → P a → P (.Xi n a))
    (hpsi : ∀ {ξ π a : Tm}, WNF (.Psi ξ π a) → Lt θ π → Lt a g → P ξ → P π → P a →
      P (.Psi ξ π a)) :
    ∀ x, Hull C.I θ C.W x → x.size < S → (∀ w, w ∈ fr R x → Lt w θ) → inC x g R = true →
      P x := by
  intro x
  induction x using size_induction with
  | h x ih =>
    intro hx hs hfr hC
    by_cases hxθ : Lt x θ
    · exact good x hx hxθ hs
    · cases hx with
      | zero => exact hzero
      | one => exact hone
      | K hn hi => exact hK hn hi
      | mem _ _ hlt => exact absurd hlt hxθ
      | plus hw ha hb =>
        rw [inC_plus, Bool.and_eq_true] at hC
        exact hplus hw
          (ih _ (by size_omega) ha (by size_omega) (fun w h => hfr w (fr_mem_plus_l h)) hC.1)
          (ih _ (by size_omega) hb (by size_omega) (fun w h => hfr w (fr_mem_plus_r h)) hC.2)
      | om hw ha =>
        rw [inC_om] at hC
        exact hom hw
          (ih _ (by size_omega) ha (by size_omega) (fun w h => hfr w (fr_mem_om h)) hC)
      | @xi n a hw hi hθn ha =>
        have hnR : ¬ Lt (.Xi n a) R := fun hl => hxθ (hfr _ (fr_mem_xi_self hl))
        have hC' := (inC_xi_iff.mp hC).resolve_left hnR
        exact hxi hw hi hθn hC'.2 (ih _ (by size_omega) ha (by size_omega)
          (fun w h => hfr w (fr_mem_xi hnR h)) hC'.1)
      | @psi ξ π a hw hθπ hξ hσ ha =>
        have hnR : ¬ Lt (.Psi ξ π a) R := fun hl => hxθ (hfr _ (fr_mem_psi_self hl))
        have hC' := (inC_psi_iff.mp hC).resolve_left hnR
        exact hpsi hw hθπ hC'.2.2.2
          (ih _ (by size_omega) hξ (by size_omega) (fun w h => hfr w (fr_mem_psi_s hnR h))
            hC'.2.1)
          (ih _ (by size_omega) hσ (by size_omega) (fun w h => hfr w (fr_mem_psi_p hnR h))
            hC'.1)
          (ih _ (by size_omega) ha (by size_omega) (fun w h => hfr w (fr_mem_psi_a hnR h))
            hC'.2.2.1)

/-! ### `C.W` の元の部分 -/

theorem wmax_om_arg {c : Tm} (h : C.W (.Om c)) : C.W c := by
  have hw := wmax_wf h
  by_cases hl : Lt (.Om c) C.θ
  · exact (wmax_iff (lt_transY hw.om.1 hw C.wθ hw.om.2.2 hl)).mpr (C.omB c ((wmax_iff hl).mp h))
  have hG := wmax_good h (le_of_not_ltY hw C.wθ hl)
  cases hG.1 with
  | mem _ _ hlt => exact absurd hlt (Lt.irrefl _)
  | om hw hc => exact hG.2.1 c hc hw.om.2.2

theorem fr_hull_wmax {θ R : Tm}
    (IH : ∀ m, C.W m → Lt m θ → ∀ w, w ∈ fr R m → C.W w) :
    ∀ y, Hull C.I θ C.W y → ∀ w, w ∈ fr R y → C.W w ∨ Hull C.I θ C.W w := by
  intro y hy
  induction hy with
  | zero => intro w h; simp [fr] at h
  | one => intro w h; simp [fr] at h
  | K _ _ => intro w h; simp [fr] at h
  | mem hX _ hlt => intro w h; exact Or.inl (IH _ hX hlt w h)
  | plus _ _ _ iha ihb =>
    intro w h
    rw [fr, List.mem_append] at h
    rcases h with h | h
    · exact iha w h
    · exact ihb w h
  | om _ _ iha => intro w h; rw [fr] at h; exact iha w h
  | @xi n a hw hi hα ha iha =>
    intro w h
    rw [fr] at h
    by_cases hl : Lt (.Xi n a) R
    · simp only [hl, ↓reduceIte, List.mem_singleton] at h
      subst h
      exact Or.inr (Hull.xi hw hi hα ha)
    · simp only [hl, ↓reduceIte] at h
      exact iha w h
  | @psi ξ π a hw hα hξ hσ ha ihξ ihσ iha =>
    intro w h
    rw [fr] at h
    by_cases hl : Lt (.Psi ξ π a) R
    · simp only [hl, ↓reduceIte, List.mem_singleton] at h
      subst h
      exact Or.inr (Hull.psi hw hα hξ hσ ha)
    · simp only [hl, ↓reduceIte, List.mem_append] at h
      rcases h with (h | h) | h
      · exact ihξ w h
      · exact ihσ w h
      · exact iha w h

/-- `C.W` の元の前線の元は `C.W` に入る -/
theorem fr_wmax {R : Tm} (wR : WNF R) : ∀ x, C.W x → ∀ w, w ∈ fr R x → C.W w := by
  intro x hx
  induction wmax_acc hx with
  | intro x _ ih =>
    intro w hw
    have wx := wmax_wf hx
    by_cases hl : Lt x C.θ
    · have hwB := C.frB wR x ((wmax_iff hl).mp hx) w hw
      exact (wmax_iff (C.lt w hwB)).mpr hwB
    have hG := wmax_good hx (le_of_not_ltY wx C.wθ hl)
    rcases fr_hull_wmax (fun m hm hmx => ih m ⟨hm, hmx⟩ hm) x hG.1 w hw with h | h
    · exact h
    · rcases fr_leY wR (wmax_wf hx) hw with e | hlt
      · rw [e]; exact hx
      · exact hG.2.1 w h hlt

/-- `C^β(C.W)` の元の前線の元で `γ` 未満のものは、`γ` 未満の `C^β(C.W)` の元が `C.W` に入るなら
    `C.W` に入る -/
theorem fr_hull_below {β γ R y : Tm} (wR : WNF R) (hy : Hull C.I β C.W y)
    (MIH : ∀ ζ, Hull C.I β C.W ζ → Lt ζ γ → C.W ζ) {w : Tm} (hw : w ∈ fr R y) (hwγ : Lt w γ) :
    C.W w := by
  rcases fr_hull_wmax (fun m hm _ => fr_wmax wR m hm) y hy w hw with h | h
  · exact h
  · exact MIH w h hwγ

/-! ### Lemma 3.26 -/

/-- `(18)` の証明の場合 2（Arai の Claim 6.39 の場合 2）：添字 `π ≤ β` の崩壊 `α < γ`（`γ < π`）は、
    `γ` の作り方で場合を分けて、`C.W` の元で上から押さえる -/
theorem case_two {β γ α : Tm} (wβ : WNF β) (hθγ : Le C.θ γ) (hγH : Hull C.I β C.W γ)
    (MIH : ∀ ζ, Hull C.I β C.W ζ → Lt ζ γ → C.W ζ)
    (hshape : (∃ n a, α = .Xi n a ∧ Lt γ (.K n) ∧ Le (.K n) β) ∨
      (∃ ξ π a, α = .Psi ξ π a ∧ Lt γ π ∧ Le π β))
    (hα : Hull C.I γ C.W α) (hαγ : Lt α γ) : C.W α := by
  have wγ := hγH.wf_of
  have wα := hα.wf_of
  have hnγ := nr_specY γ wγ
  have hαp : isPrincipal α = true := by
    rcases hshape with ⟨n, a, rfl, -⟩ | ⟨ξ, π, a, rfl, -⟩ <;> rfl
  -- `γ` 未満の `C.W` の元 `w ≥ α` で押さえる
  have bound : ∀ w, C.W w → Lt w γ → ¬ Lt w α → C.W α := fun w hW hwγ hn =>
    wmax_bounded wγ hθγ hα hW (le_of_not_ltY (wmax_wf hW) wα hn)
      (lt_transY (wmax_wf hW) wγ hnγ.1 hwγ hnγ.2.2)
  cases hγH with
  | zero => exact absurd hαγ (not_lt_zero _)
  | one =>
    have := lt_oneY wα hαγ
    subst this
    simp [isPrincipal] at hαp
  | K hj _ =>
    exfalso
    rcases hshape with ⟨n, a, rfl, hγK, -⟩ | ⟨ξ, π, a, rfl, hγσ, -⟩
    · have h1 := (lt_K_iffY wα hj).mp hαγ
      have h2 := (lt_K_iffY (WNF.K' hj) wα.xi.1).mp hγK
      simp only [lev] at h1 h2
      omega
    · have h1 := (lt_K_iffY wα hj).mp hαγ
      have h2 := lev_le_of_lt_gen hγσ
      simp only [lev] at h1 h2
      omega
  | mem hX _ _ => exact (wmax_good hX hθγ).2.1 _ hα hαγ
  | @plus g₁ g₂ hw hg₁ _ =>
    exact wmax_bounded wγ hθγ hα (MIH g₁ hg₁ (lt_plus_leftY hw))
      ((lt_prin_plus_iffY wα hαp hw).mp hαγ)
      (lt_transY hw.plus.1 hw hnγ.1 (lt_plus_leftY hw) hnγ.2.2)
  | @om e hw he =>
    have heW := MIH e he hw.om.2.2
    have hb : Lt e (nrY (.Om e)) := lt_transY hw.om.1 hw hnγ.1 hw.om.2.2 hnγ.2.2
    rcases hshape with ⟨n, a, rfl, -, -⟩ | ⟨ξ, π, a, rfl, hγσ, -⟩
    · exact wmax_bounded wγ hθγ hα heW
        (Or.inr ((lt_OF_omG (Or.inl ⟨n, a, rfl⟩) wα hw.om.1).mp hαγ)) hb
    · rcases wα.shape with ⟨c, rfl, rfl⟩ | hsh
      · exfalso
        have h1 := (lt_psi_omY wα hw.om.1).mp hαγ
        exact not_lt_of_leY wα.psiOm.2.1 hw (le_om_of_leY wα.psiOm.1 hw.om.1 h1) hγσ
      · exact wmax_bounded wγ hθγ hα heW
          (Or.inr ((lt_OF_omG (IsOF.psi wα (notOm_of_shape hsh)) wα hw.om.1).mp hαγ)) hb
  | @xi j b hw _ hβK hb =>
    rcases hshape with ⟨n, a, rfl, hγK, hKβ⟩ | ⟨ξ, π, a, rfl, hγσ, hσβ⟩
    · exfalso
      have h1 := (lt_K_iffY hw wα.xi.1).mp hγK
      have h2 := (lt_K_iffY (WNF.K' wα.xi.1) hw.xi.1).mp
        (lt_of_le_of_ltY (WNF.K' wα.xi.1) wβ (WNF.K' hw.xi.1) hKβ hβK)
      simp only [lev] at h1 h2
      omega
    · have wπ := wα.psi.piF
      rcases wα.shape with ⟨c, rfl, rfl⟩ | -
      · exfalso
        exact Lt.asymmY wα hw hαγ ((lt_OF_psiOm (Or.inl ⟨j, b, rfl⟩) hw wα).mpr
          ((lt_OF_omG (Or.inl ⟨j, b, rfl⟩) hw wα.psiOm.1).mp hγσ))
      · have hmj : lev π = j := by
          have h1 := lev_le_of_lt_gen hγσ
          have h2 := (lt_K_iffY wπ hw.xi.1).mp (lt_of_le_of_ltY wπ wβ (WNF.K' hw.xi.1) hσβ hβK)
          simp only [lev] at h1 h2
          omega
        obtain ⟨-, w, hwfr, hwn⟩ := wit_psi_xi wα hw hmj hαγ hγσ
        have hwγ := FWOrder.k2x hw w hwfr
        exact bound w (fr_hull_below (WNF.K' hw.xi.1) hb MIH hwfr hwγ) hwγ hwn
  | @psi σ κ b hw hβκ hσH hκ hb =>
    have wκ := hw.psi.piF
    rcases hshape with ⟨n, a, rfl, hγK, hKβ⟩ | ⟨ξ, π, a, rfl, hγσ, hσβ⟩
    · exfalso
      have h1 := (lt_K_iffY hw wα.xi.1).mp hγK
      have h2 := lev_le_of_lt_gen (lt_of_le_of_ltY (WNF.K' wα.xi.1) wβ wκ hKβ hβκ)
      simp only [lev] at h1 h2
      omega
    · have wπ := wα.psi.piF
      have hπκ : Lt π κ := lt_of_le_of_ltY wπ wβ wκ hσβ hβκ
      have hl : lev π = lev κ := by
        have h1 := lev_le_of_lt_gen hπκ
        have h2 := lev_le_of_lt_gen hγσ
        simp only [lev] at h2
        omega
      rcases (lt_psi_psiY hl hαγ.ne).mp hαγ with
        h1 | ⟨-, hακ, (⟨-, -, -, hπC⟩ | ⟨hba, hn⟩ | ⟨-, e, -⟩ | ⟨hσξ, hn⟩)⟩
      · exact absurd hγσ h1
      · exact absurd (coll_psiY hw π wπ hπC hπκ) (Lt.asymmY hw wπ hγσ)
      · obtain ⟨w, hwfr, hwn⟩ := wit_c2 hw wα wα.psi.aF (le_of_ne_gtY hw.psi.aF wα.psi.aF hba)
          hακ hn
        rcases hwfr with hwfr | hwfr | hwfr
        · have hwγ := FWOrder.k2 hw w hwfr
          exact bound w (fr_hull_below wκ hb MIH hwfr hwγ) hwγ hwn
        · have hwγ := FWOrder.k2t hw w hwfr
          exact bound w (fr_hull_below wκ hκ MIH hwfr hwγ) hwγ hwn
        · have hwγ := FWOrder.k2s hw w hwfr
          exact bound w (fr_hull_below wκ hσH MIH hwfr hwγ) hwγ hwn
      · subst e
        exact absurd hπκ (Lt.irrefl _)
      · obtain ⟨w, hwfr, hwn⟩ := wit_c4 hw wα wα.psi.xiF hαγ hσξ hn
        have hwγ := (fr_spec hwfr).2
        exact bound w (fr_hull_below hw hσH MIH hwfr hwγ) hwγ hwn

/-! ### 目標をたどる列 -/

/-- `γ` は `η` を添字とする崩壊（`η = K_n` の `Ξ_n(b)`、または `η` を目標とする `Ψ^ξ_η(b)`） -/
def IsColl (η γ : Tm) : Prop := (∃ n b, η = .K n ∧ γ = .Xi n b) ∨ ∃ ξ b, γ = .Psi ξ η b

/-- `Ch γ τ`：`τ` は `γ` から目標を 0 回以上たどって得られる（`Ψ^ξ_ρ(b)` の次は `ρ`） -/
inductive Ch : Tm → Tm → Prop
  | refl (x : Tm) : Ch x x
  | step {x ξ ρ b : Tm} : Ch x (.Psi ξ ρ b) → Ch x ρ

theorem Ch.wnf {x y : Tm} (h : Ch x y) (hx : WNF x) : WNF y := by
  induction h with
  | refl => exact hx
  | step _ ih => exact ih.psi.piF

theorem Ch.le {x y : Tm} (h : Ch x y) (hx : WNF x) : Le x y := by
  induction h with
  | refl => exact Or.inl rfl
  | step h' ih =>
    have w := h'.wnf hx
    exact le_transY hx w w.psi.piF ih (Or.inr (lt_psi_targetY w))

/-- 目標でない項に至る列は長さ 0 -/
theorem Ch.eq_of_not_tgt {x y : Tm} (h : Ch x y) (hx : WNF x) (hy : ¬ IsTgt y) : x = y := by
  cases h with
  | refl => rfl
  | step h' => exact absurd (h'.wnf hx).psi.tgt hy

theorem not_tgt_psi0 {c a : Tm} : ¬ IsTgt (.Psi .zero (.Om c) a) := by
  rintro (⟨c', e', -⟩ | ⟨n, p, e'⟩ | ⟨ζ, κ, b', e', hζ⟩) <;> cases e'
  exact hζ rfl

/-- 列の行き着く先が `η` の崩壊になるときの仮定（Arai の Lemma 6.38 の (44)） -/
def H15 (C : Ctx) (η : Tm) : Prop := ∀ γ τ, C.Good γ → Lt γ η → (∀ δ, C.W δ → Le γ δ → C.W γ) →
  IsColl η τ → Ch γ τ → Hull C.I γ C.W τ → (∀ w, w ∈ fr τ τ → Lt w γ) → C.W γ

/-- `η` 未満の `Good` な崩壊 `γ` から目標をたどる：たどった先 `τ` の目標が `η` より大きければ `τ` を
    `C^η(C.W)` に移して `τ ∈ C.W`、`η` なら `H15`、`η` より小さければさらにたどる -/
theorem chain_walk {η γ : Tm} (hG : C.Good η) (h15 : H15 C η) (hγ : C.Good γ) (hγη : Lt γ η)
    (Obs : ∀ δ, C.W δ → Le γ δ → C.W γ) :
    ∀ τ, Ch γ τ → Hull C.I γ C.W τ → Lt τ η → (∀ w, w ∈ fr τ τ → Lt w γ) →
      (τ = γ ∨ IsTgt τ) → ((∃ n b, τ = .Xi n b) ∨ ∃ s ρ a, τ = .Psi s ρ a) → C.W γ := by
  have wη := hG.1.wf_of
  have wγ := hγ.1.wf_of
  intro τ
  induction τ using size_induction with
  | h τ ih =>
  intro hch hτH hτη hfr hτt hsh
  have wτ := hch.wnf wγ
  have hγτ := hch.le wγ
  have fin : Hull C.I η C.W τ → C.W γ := fun h => Obs τ (hG.2.1 τ h hτη) hγτ
  rcases hsh with ⟨n, b, rfl⟩ | ⟨s, ρ, a, rfl⟩
  · cases hτH with
    | mem hX _ _ => exact Obs _ hX hγτ
    | xi hw hi hγK hb =>
      have wK := WNF.K' hw.xi.1
      have hτK : Lt (.Xi n b) (.K n) := (lt_K_iffY hw hw.xi.1).mpr (Nat.le_refl _)
      rcases triY wK wη with hKη | e | hηK
      · exact Obs _ (hG.2.1 _ (Hull.K hw.xi.1 hi) hKη) (le_transY wγ hw wK hγτ (Or.inr hτK))
      · exact h15 γ _ hγ hγη Obs (Or.inl ⟨n, b, e.symm, rfl⟩) hch (Hull.xi hw hi hγK hb) hfr
      · apply fin
        refine Hull.xi hw hi hηK (hull_transfer wη hG.2.2 wK (Or.inr hηK) (b.size + 1)
          (fun x hx hxγ _ => hγ.2.1 x hx hxγ) b hb (Nat.lt_succ_self _) ?_)
        intro w hw'
        apply hfr w
        rw [fr]
        simp only [Lt.irrefl, ↓reduceIte]
        exact fr_sub wK hw (Or.inr hτK) hw.xi.2.1 hw' (FWOrder.k2x hw w hw')
  · cases hτH with
    | mem hX _ _ => exact Obs _ hX hγτ
    | psi hw hγρ hs hρ ha =>
      have wρ := hw.psi.piF
      have hττ : ¬ Lt (.Psi s ρ a) (.Psi s ρ a) := Lt.irrefl _
      have hτρ : Le (.Psi s ρ a) ρ := Or.inr (lt_psi_targetY hw)
      have frs : ∀ w, w ∈ fr ρ s → Lt w γ := fun w h =>
        hfr w (fr_mem_psi_s hττ (fr_sub wρ hw hτρ hw.psi.xiF h (FWOrder.k2s hw w h)))
      have frp : ∀ w, w ∈ fr ρ ρ → Lt w γ := fun w h =>
        hfr w (fr_mem_psi_p hττ (fr_sub wρ hw hτρ wρ h (FWOrder.k2t hw w h)))
      have fra : ∀ w, w ∈ fr ρ a → Lt w γ := fun w h =>
        hfr w (fr_mem_psi_a hττ (fr_sub wρ hw hτρ hw.psi.aF h (FWOrder.k2 hw w h)))
      rcases triY wρ wη with hρη | e | hηρ
      · rcases hw.shape with ⟨c, rfl, rfl⟩ | ⟨n, p, rfl⟩ | ⟨ζ, κ, b, rfl, hζ⟩
        · -- `Ω_c`：`τ = γ`
          have hτγ : Tm.Psi .zero (.Om c) a = γ := by
            rcases hτt with e | ht
            · exact e
            · exact absurd ht not_tgt_psi0
          have hc : C.W c := by
            cases hρ with
            | mem hX _ _ => exact wmax_om_arg hX
            | om _ hc => exact hγ.2.1 c hc (by rw [← hτγ]; exact FWOrder.cx hw)
          exact Obs _ (hG.2.1 _ (Hull.om wρ (wmax_hull hc wη hG.2.2)) hρη) (le_transY wγ hw wρ hγτ hτρ)
        · exact ih _ (by size_omega) (Ch.step hch) hρ hρη frp
            (Or.inr (Or.inr (Or.inl ⟨n, p, rfl⟩))) (Or.inl ⟨n, p, rfl⟩)
        · exact ih _ (by size_omega) (Ch.step hch) hρ hρη frp
            (Or.inr (Or.inr (Or.inr ⟨ζ, κ, b, rfl, hζ⟩))) (Or.inr ⟨ζ, κ, b, rfl⟩)
      · exact h15 γ _ hγ hγη Obs (Or.inr ⟨s, a, by rw [e]⟩) hch (Hull.psi hw hγρ hs hρ ha) hfr
      · exact fin (Hull.psi hw hηρ
          (hull_transfer wη hG.2.2 wρ (Or.inr hηρ) (s.size + 1) (fun x hx hxγ _ => hγ.2.1 x hx hxγ)
            s hs (Nat.lt_succ_self _) frs)
          (hull_transfer wη hG.2.2 wρ (Or.inr hηρ) (ρ.size + 1) (fun x hx hxγ _ => hγ.2.1 x hx hxγ)
            ρ hρ (Nat.lt_succ_self _) frp)
          (hull_transfer wη hG.2.2 wρ (Or.inr hηρ) (a.size + 1) (fun x hx hxγ _ => hγ.2.1 x hx hxγ)
            a ha (Nat.lt_succ_self _) fra))

/-- Lemma 3.26 の証明の段階 3：`η` 未満の `Good` な項は `C.W` に入る -/
theorem step_three {η γ : Tm} (hG : C.Good η) (h15 : H15 C η)
    (hγ : C.Good γ) (hγη : Lt γ η) (Obs : ∀ δ, C.W δ → Le γ δ → C.W γ) : C.W γ := by
  have wη := hG.1.wf_of
  have wγ := hγ.1.wf_of
  have frγ : ∀ w, w ∈ fr γ γ → Lt w γ := fun w h => (fr_spec h).2
  cases γ with
  | zero => exact hG.2.1 _ Hull.zero hγη
  | one => exact hG.2.1 _ Hull.one hγη
  | K n =>
    cases hγ.1 with
    | mem _ _ hlt => exact absurd hlt (Lt.irrefl _)
    | K hn hi => exact hG.2.1 _ (Hull.K hn hi) hγη
  | plus g₁ g₂ =>
    cases hγ.1 with
    | mem _ _ hlt => exact absurd hlt (Lt.irrefl _)
    | plus hw hg₁ hg₂ =>
      exact hG.2.1 _ (Hull.plus hw (wmax_hull (hγ.2.1 _ hg₁ (lt_plus_leftY hw)) wη hG.2.2)
        (wmax_hull (hγ.2.1 _ hg₂ (lt_plus_rightY hw)) wη hG.2.2)) hγη
  | Om e =>
    cases hγ.1 with
    | mem _ _ hlt => exact absurd hlt (Lt.irrefl _)
    | om hw he => exact hG.2.1 _ (Hull.om hw (wmax_hull (hγ.2.1 e he hw.om.2.2) wη hG.2.2)) hγη
  | Xi n b =>
    exact chain_walk hG h15 hγ hγη Obs _ (Ch.refl _) hγ.1 hγη frγ (Or.inl rfl)
      (Or.inl ⟨n, b, rfl⟩)
  | Psi s ρ a =>
    exact chain_walk hG h15 hγ hγη Obs _ (Ch.refl _) hγ.1 hγη frγ (Or.inl rfl)
      (Or.inr ⟨s, ρ, a, rfl⟩)

/-- Arai の Lemma 3.26：列の行き着く先が `η` の崩壊になる場合の仮定 `H15 C η` の下で、`C.Good η` から拡張の
    仮定が成り立つ -/
theorem hyp_of_good {η : Tm} (hG : C.Good η) (h15 : H15 C η) :
    Hyp C η := by
  have wη := hG.1.wf_of
  intro β wβ hθβ hle γ hW hγ
  have hnβ := nr_specY β wβ
  have key : ∀ γ, Acc (Rel (Hull C.I β C.W)) γ → Hull C.I β C.W γ → Lt γ (nrY β) → C.W γ := by
    intro γ hacc
    induction hacc with
    | intro γ hacc' MIH0 =>
      intro hγH hγ
      have wγ := hγH.wf_of
      by_cases hγθ : Lt γ C.θ
      · exact wmax_low wβ hθβ hγH hγθ
      have hθγ := le_of_not_ltY wγ C.wθ hγθ
      have MIH : ∀ ζ, Hull C.I β C.W ζ → Lt ζ γ → C.W ζ := fun ζ hζ hζγ =>
        MIH0 ζ ⟨hζ, hζγ⟩ hζ (lt_transY hζ.wf_of wγ hnβ.1 hζγ hγ)
      have Obs : ∀ δ, C.W δ → Le γ δ → C.W γ := by
        intro δ hδ hγδ
        have wδ := wmax_wf hδ
        by_cases hδβ : Lt δ β
        · exact wmax_bounded wβ hθβ hγH hδ hγδ (lt_transY wδ wβ hnβ.1 hδβ hnβ.2.2)
        · exact ((wmax_dist.2.2 β wβ hθβ ⟨δ, hδ, le_of_not_ltY wδ wβ hδβ⟩ γ).mp
            ⟨⟨hγH, Acc.intro γ hacc'⟩, hγ⟩).1
      have G2 : ∀ α, Hull C.I γ C.W α → Lt α γ → C.W α := by
        intro α
        induction α using size_induction with
        | h α ihα =>
          intro hα hαγ
          by_cases hβnγ : Lt β (nrY γ)
          · exact MIH α (Hull.sub_of_lt_nr (HW wβ hθβ) wγ wβ hβnγ hα) hαγ
          · have below : ∀ x, WNF x → Lt x α → Lt x γ :=
              fun x wx h => lt_transY wx hα.wf_of wγ h hαγ
            cases hα with
            | zero => exact MIH _ Hull.zero hαγ
            | one => exact MIH _ Hull.one hαγ
            | K hn hi => exact MIH _ (Hull.K hn hi) hαγ
            | mem hX _ _ => exact hX
            | plus hw ha hb =>
              exact MIH _ (Hull.plus hw
                (wmax_hull (ihα _ (by size_omega) ha (below _ hw.plus.1 (lt_plus_leftY hw))) wβ hθβ)
                (wmax_hull (ihα _ (by size_omega) hb
                  (below _ hw.plus.2.1 (lt_plus_rightY hw))) wβ hθβ)) hαγ
            | om hw ha =>
              exact MIH _ (Hull.om hw (wmax_hull (ihα _ (by size_omega) ha
                (below _ hw.om.1 hw.om.2.2)) wβ hθβ)) hαγ
            | @xi n a hw hi hγK ha =>
              have wK := WNF.K' hw.xi.1
              by_cases hβK : Lt β (.K n)
              · exact MIH _ (Hull.xi hw hi hβK (hull_transfer wβ hθβ wK (Or.inr hβK) _
                  (fun x hx hxγ hs => ihα x hs hx hxγ) a ha (by size_omega)
                  (fun w hw' => lt_transY (hw.of_mem_subs (subs_xi (fr_spec hw').1)) hw wγ
                    (FWOrder.k2x hw w hw') hαγ))) hαγ
              · exact case_two wβ hθγ hγH MIH (Or.inl ⟨n, a, rfl, hγK, le_of_not_ltY wβ wK hβK⟩)
                  (Hull.xi hw hi hγK ha) hαγ
            | @psi ξ π a hw hγσ hξ hσ ha =>
              have wπ := hw.psi.piF
              by_cases hβσ : Lt β π
              · have hξ' := hull_transfer wβ hθβ wπ (Or.inr hβσ) _ (fun x hx hxγ hs => ihα x hs hx hxγ)
                  ξ hξ (by size_omega)
                  (fun w hw' => lt_transY (hw.of_mem_subs (subs_psi_s (fr_spec hw').1)) hw wγ
                    (FWOrder.k2s hw w hw') hαγ)
                have hσ' := hull_transfer wβ hθβ wπ (Or.inr hβσ) _ (fun x hx hxγ hs => ihα x hs hx hxγ)
                  π hσ (by size_omega)
                  (fun w hw' => lt_transY (wπ.of_mem_subs (fr_spec hw').1) hw wγ
                    (FWOrder.k2t hw w hw') hαγ)
                exact MIH _ (Hull.psi hw hβσ hξ' hσ' (hull_transfer wβ hθβ wπ (Or.inr hβσ) _
                  (fun x hx hxγ hs => ihα x hs hx hxγ) a ha (by size_omega)
                  (fun w hw' => lt_transY (hw.of_mem_subs (subs_psi_a (fr_spec hw').1)) hw wγ
                    (FWOrder.k2 hw w hw') hαγ))) hαγ
              · exact case_two wβ hθγ hγH MIH (Or.inr ⟨ξ, π, a, rfl, hγσ, le_of_not_ltY wβ wπ hβσ⟩)
                  (Hull.psi hw hγσ hξ hσ ha) hαγ
      exact step_three hG h15 ⟨Hull.sub_of_lt_nr (HW wγ hθγ) wβ wγ hγ hγH, G2, hθγ⟩
        (lt_of_lt_of_leY wγ hnβ.1 wη hγ hle) Obs
  exact key γ hW.2 hW.1 hγ

theorem h15_nt {η : Tm} (hT : ¬ IsTgt η) (hK : ∀ n, η ≠ .K n) : H15 C η := by
  intro γ τ hγ _ _ hc hch _ _
  have wτ := hch.wnf hγ.1.wf_of
  rcases hc with ⟨n, b, e, -⟩ | ⟨ξ, b, rfl⟩
  · exact absurd e (hK n)
  · exact absurd wτ.psi.tgt hT

/-- 目標にも `K_n` にもならない `Good` な項は `C.W` に入る -/
theorem wmax_of_good_nt {η : Tm} (hG : C.Good η) (hT : ¬ IsTgt η) (hK : ∀ n, η ≠ .K n) :
    C.W η :=
  wmax_of_good_hyp hG (hyp_of_good hG (h15_nt hT hK))

theorem h15_om (c : Tm) : H15 C (.Om c) := by
  intro γ τ hγ _ _ hc hch _ _
  have wγ := hγ.1.wf_of
  have wτ := hch.wnf wγ
  rcases hc with ⟨n, b, e, -⟩ | ⟨ξ, b, rfl⟩
  · cases e
  · have hξ := wτ.psiOm.2.2.2.2.2
    subst hξ
    have e := hch.eq_of_not_tgt wγ not_tgt_psi0
    subst e
    exact wmax_of_good_nt hγ not_tgt_psi0 (fun n e => by cases e)

end CompactOCF.W.WFY
