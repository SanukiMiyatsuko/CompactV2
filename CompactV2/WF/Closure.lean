import CompactV2.WF.Wmax

/-! ## 最大区別集合の閉包と整列性

土台 `C` の上の最大区別集合 `C.W` が、`C^θ(W)` の元をすべて含むことを示す（`hull_sub_W`）。

* `Ξ_n(b)` の引数 `b` は `K_n` 以上になりうる。引数に上限が無いので、`b` は `K_{n+1}` や、それを使う崩壊も含む。そこで
  番号を `N` 以下に限った `C^{K_n}(W)`（`Z C n N`）の整礎性（`hwf`）を仮定し、`b ∈ Z` についての帰納法で、`b` を引数とする
  階 `n` の崩壊が `W` に入ることを示す（`coll_wk`）。
* `hwf` は、`W ∩ K_n` を土台にした区別集合（`C.up`）について同じ定理を使って得る。土台の番号が一つ以上上がるので、
  番号の上限 `N` との差についての帰納法になる（`hull_sub_W_bdd`）。
* 列の行き着く先が `Ξ_n(a)` か `Ψ^ξ_π(a)` のとき、列の上の `Good` な `γ` の Mahlo 添字は `a` 未満の引数の崩壊から作られ、
  `Z` に入る。Mahlo 添字は列の上で真に減るので、Mahlo 添字についての帰納法で `γ ∈ W`（`mahlo_step`）。 -/

namespace CompactOCF.W.WFY

open Tm

variable {C : Ctx}

/-! ### 基本の項 -/

theorem not_tgt_of_shape {t : Tm} (h0 : ∀ c, t ≠ .Om c) (h1 : ∀ n p, t ≠ .Xi n p)
    (h2 : ∀ ζ κ b, t ≠ .Psi ζ κ b) : ¬ IsTgt t := by
  rintro (⟨c, e, -⟩ | ⟨n, p, e⟩ | ⟨ζ, κ, b, e, -⟩)
  · exact h0 c e
  · exact h1 n p e
  · exact h2 ζ κ b e

/-- `C^θ(W)` の元は、`θ` 以上のときだけ `W` に入ることを示せばよい -/
theorem wmax_or {x : Tm} (hx : Hull C.I C.θ C.W x) (h : Le C.θ x → C.W x) : C.W x := by
  by_cases hl : Lt x C.θ
  · exact wmax_low C.wθ (Or.inl rfl) hx hl
  · exact h (le_of_not_ltY hx.wf_of C.wθ hl)

theorem wmax_zero : C.W .zero := wmax_or Hull.zero fun hθ =>
  wmax_of_good_nt ⟨Hull.zero, fun _ _ h => absurd h (not_lt_zero _), hθ⟩
    (not_tgt_of_shape (fun _ e => by cases e) (fun _ _ e => by cases e) (fun _ _ _ e => by cases e))
    (fun _ e => by cases e)

theorem wmax_one : C.W .one := wmax_or Hull.one fun hθ =>
  wmax_of_good_nt ⟨Hull.one, fun _ hβ h => by
    have := lt_oneY hβ.wf_of h
    subst this
    exact wmax_zero, hθ⟩
    (not_tgt_of_shape (fun _ e => by cases e) (fun _ _ e => by cases e) (fun _ _ _ e => by cases e))
    (fun _ e => by cases e)

theorem wmax_add {a b : Tm} (hw : WNF (.plus a b)) (ha : C.W a) (hb : C.W b) :
    C.W (.plus a b) := by
  induction wmax_acc hb with
  | intro b _ ih =>
    refine wmax_or (Hull.plus hw (wmax_hull ha C.wθ (Or.inl rfl)) (wmax_hull hb C.wθ (Or.inl rfl)))
      fun hθ => ?_
    have hn := nr_specY _ hw
    have hap := hw.plus.2.2.1
    have ha_lt := lt_transY (wmax_wf ha) hw hn.1 (lt_plus_leftY hw) hn.2.2
    refine wmax_of_good_nt ⟨Hull.plus hw (wmax_hull ha hw hθ) (wmax_hull hb hw hθ), ?_, hθ⟩
      (not_tgt_of_shape (fun _ e => by cases e) (fun _ _ e => by cases e)
        (fun _ _ _ e => by cases e)) (fun _ e => by cases e)
    intro γ hγ hγlt
    have wγ := hγ.wf_of
    cases γ with
    | zero => exact wmax_zero
    | plus γ₁ γ₂ =>
      by_cases e : γ₁ = a
      · subst e
        have hγlt' := lt_plus_plus_same.mp hγlt
        cases hγ with
        | mem hX _ _ => exact hX
        | plus hw' _ hγ₂ =>
          have hγ₂W := wmax_bounded hw hθ hγ₂ hb (Or.inr hγlt')
            (lt_transY (wmax_wf hb) hw hn.1 (lt_plus_rightY hw) hn.2.2)
          exact ih γ₂ ⟨hγ₂W, hγlt'⟩ hw' hγ₂W
      · exact wmax_bounded hw hθ hγ ha
          (Or.inr ((lt_plus_prin_iffY wγ hap).mpr ((lt_plus_plus_neY wγ hw e).mp hγlt))) ha_lt
    | _ => exact wmax_bounded hw hθ hγ ha ((lt_prin_plus_iffY wγ rfl hw).mp hγlt) ha_lt

theorem wmax_om : ∀ c, C.W c → WNF (.Om c) → C.W (.Om c) := by
  intro c hc
  induction wmax_acc hc with
  | intro c _ ihc =>
    intro hw
    refine wmax_or (Hull.om hw (wmax_hull hc C.wθ (Or.inl rfl))) fun hθ => ?_
    have hn := nr_specY _ hw
    have wc := wmax_wf hc
    have hc_lt := lt_transY wc hw hn.1 hw.om.2.2 hn.2.2
    have hG : C.Good (.Om c) := by
      refine ⟨Hull.om hw (wmax_hull hc hw hθ), ?_, hθ⟩
      intro β
      induction β using size_induction with
      | h β ihβ =>
        intro hβ hβlt
        have below : ∀ x, WNF x → Lt x β → Lt x (.Om c) :=
          fun x wx h => lt_transY wx hβ.wf_of hw h hβlt
        cases hβ with
        | zero => exact wmax_zero
        | one => exact wmax_one
        | K hn' hi =>
          exact wmax_bounded hw hθ (Hull.K hn' hi) hc (Or.inr ((lt_K_omY hn' wc).mp hβlt)) hc_lt
        | mem hX _ _ => exact hX
        | plus hw' hb₁ hb₂ =>
          exact wmax_add hw'
            (ihβ _ (by size_omega) hb₁ (below _ hw'.plus.1 (lt_plus_leftY hw')))
            (ihβ _ (by size_omega) hb₂ (below _ hw'.plus.2.1 (lt_plus_rightY hw')))
        | om hw' hd =>
          have hdW := ihβ _ (by size_omega) hd (below _ hw'.om.1 hw'.om.2.2)
          exact ihc _ ⟨hdW, (lt_om_iffY hw'.om.1 wc).mp hβlt⟩ hdW hw'
        | @xi n d hw' hi hK hd =>
          exact wmax_bounded hw hθ (Hull.xi hw' hi hK hd) hc
            (Or.inr ((lt_OF_omG (Or.inl ⟨n, d, rfl⟩) hw' wc).mp hβlt)) hc_lt
        | @psi s π d hw' hσ hs hπ hd =>
          rcases hw'.shape with ⟨c', rfl, rfl⟩ | hsh
          · exact absurd ((lt_om_iffY wc hw'.psiOm.1).mp hσ)
              (not_lt_of_leY hw'.psiOm.1 wc ((lt_psi_omY hw' wc).mp hβlt))
          · exact wmax_bounded hw hθ (Hull.psi hw' hσ hs hπ hd) hc
              (Or.inr ((lt_OF_omG (IsOF.psi hw' (notOm_of_shape hsh)) hw' wc).mp hβlt)) hc_lt
    exact wmax_of_good_hyp hG (hyp_of_good hG (h15_om c))

/-- 土台の端 `θ` は `W` に入る -/
theorem wmax_θ : C.W C.θ := by
  refine wmax_of_good_hyp ⟨?_, fun β hβ hlt => wmax_low C.wθ (Or.inl rfl) hβ hlt, Or.inl rfl⟩ ?_
  · rcases C.hθ with e | ⟨m, hm, hi, e⟩
    · rw [e]; exact Hull.zero
    · rw [e]; exact Hull.K hm hi
  · intro γ wγ hθ hle
    exact absurd (lt_of_lt_of_leY wγ (nr_specY γ wγ).1 C.wθ (nr_specY γ wγ).2.2 hle)
      (not_lt_of_leY C.wθ wγ hθ)

/-- `K_n` 未満の `C^{K_n}(W)` の元は `W` に入る -/
def GK (C : Ctx) (n : Nat) : Prop := ∀ β, Hull C.I (.K n) C.W β → Lt β (.K n) → C.W β

theorem goodK {n : Nat} (hn : 1 ≤ n) (ihK : ∀ j, 1 ≤ j → C.I j → j < n → C.W (.K j)) :
    GK C n := by
  have hw := WNF.K' hn
  intro β
  induction β using size_induction with
  | h β ihβ =>
    intro hβ hβlt
    have below : ∀ x, WNF x → Lt x β → Lt x (.K n) :=
      fun x wx h => lt_transY wx hβ.wf_of hw h hβlt
    cases hβ with
    | zero => exact wmax_zero
    | one => exact wmax_one
    | @K j hj hi =>
      have h1 := (lt_K_iffY (WNF.K' hj) hn).mp hβlt
      simp only [lev] at h1
      exact ihK j hj hi (by omega)
    | mem hX _ _ => exact hX
    | plus hw' hb₁ hb₂ =>
      exact wmax_add hw'
        (ihβ _ (by size_omega) hb₁ (below _ hw'.plus.1 (lt_plus_leftY hw')))
        (ihβ _ (by size_omega) hb₂ (below _ hw'.plus.2.1 (lt_plus_rightY hw')))
    | om hw' hd =>
      exact wmax_om _ (ihβ _ (by size_omega) hd (below _ hw'.om.1 hw'.om.2.2)) hw'
    | xi hw' _ hK _ =>
      exfalso
      have h1 := (lt_K_iffY hw' hn).mp hβlt
      have h2 := (lt_K_iffY hw hw'.xi.1).mp hK
      simp only [lev] at h1 h2
      omega
    | psi hw' hσ _ _ _ =>
      exfalso
      have h1 := (lt_K_iffY hw' hn).mp hβlt
      have h2 := lev_le_of_lt_gen hσ
      simp only [lev] at h1 h2
      omega

/-! ### 番号を限った生成集合 -/

/-- 番号を `N` 以下に限った `C^{K_n}(W)` -/
def Z (C : Ctx) (n N : Nat) : Tm → Prop := Hull (fun i => C.I i ∧ i ≤ N) (.K n) C.W

theorem Z.hull {n N : Nat} {x : Tm} (h : Z C n N x) : Hull C.I (.K n) C.W x :=
  h.mapI (fun _ h => h.1) (fun _ hX hw hlt => Hull.mem hX hw hlt) (fun _ _ _ h => h)

theorem Z.wf {n N : Nat} {x : Tm} (h : Z C n N x) : WNF x := h.wf_of

/-- 生成集合の元が使う番号には上限がある -/
theorem hull_bdd {I : Nat → Prop} {α : Tm} {X : Tm → Prop} {x : Tm} (h : Hull I α X x) :
    ∃ N, ∀ N', N ≤ N' → Hull (fun i => I i ∧ i ≤ N') α X x := by
  induction h with
  | zero => exact ⟨0, fun _ _ => Hull.zero⟩
  | one => exact ⟨0, fun _ _ => Hull.one⟩
  | @K n hn hi => exact ⟨n, fun _ h => Hull.K hn ⟨hi, h⟩⟩
  | mem hX hw hlt => exact ⟨0, fun _ _ => Hull.mem hX hw hlt⟩
  | plus hw _ _ iha ihb =>
    obtain ⟨N₁, h₁⟩ := iha
    obtain ⟨N₂, h₂⟩ := ihb
    exact ⟨N₁ + N₂, fun N' h => Hull.plus hw (h₁ N' (by omega)) (h₂ N' (by omega))⟩
  | om hw _ iha =>
    obtain ⟨N₁, h₁⟩ := iha
    exact ⟨N₁, fun N' h => Hull.om hw (h₁ N' h)⟩
  | @xi n a hw hi hα _ iha =>
    obtain ⟨N₁, h₁⟩ := iha
    exact ⟨N₁ + n, fun N' h => Hull.xi hw ⟨hi, by omega⟩ hα (h₁ N' (by omega))⟩
  | psi hw hα _ _ _ ihξ ihσ iha =>
    obtain ⟨N₁, h₁⟩ := ihξ
    obtain ⟨N₂, h₂⟩ := ihσ
    obtain ⟨N₃, h₃⟩ := iha
    exact ⟨N₁ + N₂ + N₃, fun N' h => Hull.psi hw hα (h₁ N' (by omega)) (h₂ N' (by omega))
      (h₃ N' (by omega))⟩

/-! ### 崩壊の閉包のための補題 -/

theorem WNF.mi {π : Tm} (h : WNF π) : WNF (mi π) := by
  cases π with
  | Om _ => exact WNF.one
  | Xi _ _ => exact h.xi.2.1
  | Psi _ _ _ => exact h.psi.xiF
  | _ => exact WNF.zero

/-- 階 `n` 以上の項は、`θ < K_n` なら `θ` 以上 -/
theorem θ_le {n : Nat} (hn : 1 ≤ n) (hθ : Lt C.θ (.K n)) {x : Tm} (wx : WNF x) (hl : n ≤ lev x) :
    Le C.θ x := by
  rcases C.hθ with e | ⟨m, hm, -, e⟩
  · rw [e]
    by_cases h0 : x = .zero
    · exact Or.inl h0.symm
    · exact Or.inr (zero_lt h0)
  · rw [e] at hθ ⊢
    refine le_of_not_ltY wx (WNF.K' hm) (fun h => ?_)
    have h1 := (lt_K_iffY wx hm).mp h
    have h2 := (lt_K_iffY (WNF.K' hm) hn).mp hθ
    simp only [lev] at h2
    omega

/-- 列の上で階は変わらない -/
theorem Ch.lev_eq {x y : Tm} (h : Ch x y) : lev x = lev y := by
  induction h with
  | refl => rfl
  | step _ ih => rw [ih]; rfl

/-- 列の上で Mahlo 添字は減る：`x` から `Ψ^ζ_ρ(b)` に至る列なら `x = Ψ^{ζ'}_{ρ'}(b')` で `m(ρ') ≤ m(ρ)` -/
theorem Ch.mahlo {x y : Tm} (h : Ch x y) (hx : WNF x) :
    ∀ ζ ρ b, y = .Psi ζ ρ b → ∃ ζ' ρ' b', x = .Psi ζ' ρ' b' ∧ Le (mi ρ') (mi ρ) := by
  induction h with
  | refl => intro ζ ρ b e; exact ⟨ζ, ρ, b, e, Or.inl rfl⟩
  | step h' ih =>
    intro ζ ρ b e
    obtain ⟨ζ', ρ', b', hx', hle⟩ := ih _ _ _ rfl
    subst e
    have w0 := h'.wnf hx
    have wρ0 := w0.psi.piF
    have wx' : WNF (.Psi ζ' ρ' b') := hx' ▸ hx
    exact ⟨ζ', ρ', b', hx', Or.inr (lt_of_le_of_ltY (WNF.mi wx'.psi.piF) wρ0.psi.xiF (WNF.mi wρ0.psi.piF)
      hle wρ0.psi.mlt)⟩

/-- `Ξ_j(d) < π`（`π` は `Ω_c` 以外の目標、階 `j`）、`π ∈ C(a, π)`、`a ≤ d` なら、`π` の前線（`π` について）に
    `Ξ_j(d)` 未満でない元がある -/
theorem wit_xi_tgt (π : Tm) (wπ : WNF π)
    (hsh : (∃ n p, π = .Xi n p) ∨ ∃ ζ κ b, π = .Psi ζ κ b ∧ ζ ≠ .zero) {j : Nat} {d a : Tm}
    (wx : WNF (.Xi j d)) (wa : WNF a) (hlt : Lt (.Xi j d) π) (hl : lev π = j)
    (hC : inC π a π = true) (had : Le a d) : ∃ w, w ∈ fr π π ∧ ¬ Lt w (.Xi j d) := by
  have hT : IsTgt π := hsh.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h))
  have hOF : IsOF π := by
    rcases hT.cases wπ with ⟨c, rfl⟩ | h
    · rcases hsh with ⟨_, _, e⟩ | ⟨_, _, _, e, _⟩ <;> cases e
    · exact h
  exact (goodY3 wπ wx wa).wit_xi_tgtS π (mem3_a _ _ _) hOF hT (mem3_b _ _ _) (mem3_c _ _ _) hlt hl
    hC had

/-- `b` を引数とする階 `n` の崩壊が `W` に入る（Mahlo 添字は `Z`） -/
def CollOK (C : Ctx) (n N : Nat) (b : Tm) : Prop :=
  (C.I n → WNF (.Xi n b) → C.W (.Xi n b)) ∧
    ∀ ξ π, Z C n N ξ → C.W π → lev π = n → WNF (.Psi ξ π b) → C.W (.Psi ξ π b)

/-- 係数についての帰納法で使う性質 -/
def PK (C : Ctx) (n N : Nat) (x : Tm) : Prop :=
  Hull C.I (.K n) C.W x ∧ (Le x (.K N) → Z C n N x)

/-- 階 `n` を固定したときの仮定 -/
structure Lv (C : Ctx) (n N : Nat) : Prop where
  hn : 1 ≤ n
  hN : 1 ≤ N
  hθ : Lt C.θ (.K n)
  hG : GK C n

namespace Lv

variable {n N : Nat} (L : Lv C n N)
include L

theorem wK : WNF (.K n) := WNF.K' L.hn

theorem wN : WNF (.K N) := WNF.K' L.hN

/-- `C^{K_n}(W)` の元の前線（`K_n` 以下の `R` について）は `W` に入る -/
theorem fr_hullK {x R : Tm} (hx : Hull C.I (.K n) C.W x) (wR : WNF R) (hR : Le R (.K n)) :
    ∀ w, w ∈ fr R x → C.W w := by
  intro w hw
  rcases fr_hull_wmax (fun m hm _ => fr_wmax wR m hm) x hx w hw with h | h
  · exact h
  · exact L.hG w h (lt_of_lt_of_leY (hx.wf_of.of_mem_subs (fr_spec hw).1) wR L.wK
      (fr_spec hw).2 hR)

theorem ltK {x : Tm} (hw : WNF x) (hl : lev x = n) : Lt x (.K n) :=
  (lt_K_iffY hw L.hn).mpr (by omega)

theorem pk_of_wmax {x : Tm} (h : C.W x) (hl : Lt x (.K n)) : PK C n N x :=
  ⟨wmax_hull h L.wK (Or.inr L.hθ), fun _ => Hull.mem h (wmax_wf h) hl⟩

/-- 係数についての帰納法（引数 `a` 未満の引数の崩壊が `W` に入るとき） -/
theorem coeffK {a : Tm} (wa : WNF a) (haN : Le a (.K N))
    (MIH : ∀ b, Z C n N b → Lt b a → CollOK C n N b) {γ R g : Tm} (wγ : WNF γ) (hγn : lev γ = n)
    (wg : WNF g) (hga : Le g a) (S : Nat)
    (good : ∀ x, Hull C.I γ C.W x → Lt x γ → x.size < S → C.W x) :
    ∀ x, Hull C.I γ C.W x → x.size < S → (∀ w, w ∈ fr R x → Lt w γ) → inC x g R = true →
      PK C n N x := by
  have wK := L.wK
  have wN := L.wN
  have hgN : ∀ {d}, WNF d → Lt d g → Le d (.K N) := fun wd h =>
    Or.inr (lt_of_lt_of_leY wd wg wN h (le_transY wg wa wN hga haN))
  refine coeff_induction (PK C n N) S
    (fun x hx hxθ hs => L.pk_of_wmax (good x hx hxθ hs) (lt_transY hx.wf_of wγ wK hxθ (L.ltK wγ hγn)))
    ⟨Hull.zero, fun _ => Hull.zero⟩ ⟨Hull.one, fun _ => Hull.one⟩
    (fun {j} hj hi => ⟨Hull.K hj hi, fun hle => Hull.K hj ⟨hi, by
      rcases hle with e | h
      · injection e with e; omega
      · have := (lt_K_iffY (WNF.K' hj) L.hN).mp h
        simp only [lev] at this; omega⟩⟩) ?_ ?_ ?_ ?_
  · intro a' b' hw h1 h2
    exact ⟨Hull.plus hw h1.1 h2.1, fun hle => Hull.plus hw
      (h1.2 (Or.inr (lt_of_lt_of_leY hw.plus.1 hw wN (lt_plus_leftY hw) hle)))
      (h2.2 (Or.inr (lt_of_lt_of_leY hw.plus.2.1 hw wN (lt_plus_rightY hw) hle)))⟩
  · intro a' hw h1
    exact ⟨Hull.om hw h1.1, fun hle => Hull.om hw
      (h1.2 (Or.inr (lt_of_lt_of_leY hw.om.1 hw wN hw.om.2.2 hle)))⟩
  · intro j d hw hi hγj hdg hd
    have wd := hw.xi.2.1
    have hj := hw.xi.1
    have hdN := hgN wd hdg
    have hnj : n ≤ j := by have := (lt_K_iffY wγ hj).mp hγj; omega
    rcases Nat.lt_or_eq_of_le hnj with hlt | rfl
    · have hKj : Lt (.K n) (.K j) := lt_of_lev_lt' (by simp only [lev]; omega)
      refine ⟨Hull.xi hw hi hKj hd.1, fun hle => Hull.xi hw ⟨hi, ?_⟩ hKj (hd.2 hdN)⟩
      rcases hle with e | h
      · cases e
      · have := (lt_K_iffY hw L.hN).mp h
        simpa only [lev] using this
    · exact L.pk_of_wmax ((MIH d (hd.2 hdN) (lt_of_lt_of_leY wd wg wa hdg hga)).1 hi hw)
        (L.ltK hw rfl)
  · intro σ κ d hw hγκ hdg hσ hκ hd
    have hP := hw.psi
    have wd := hP.aF
    have hdN := hgN wd hdg
    have hσN := le_transY hP.xiF wd wN hw.xi_le hdN
    have hnκ : n ≤ lev κ := by have := lev_le_of_lt_gen hγκ; omega
    rcases Nat.lt_or_eq_of_le hnκ with hlt | he
    · have hKκ : Lt (.K n) κ := by
        rcases triY wK hP.piF with h | e | h
        · exact h
        · subst e
          exact absurd hP.tgt (not_tgt_of_shape (fun _ e => by cases e) (fun _ _ e => by cases e)
            (fun _ _ _ e => by cases e))
        · have := (lt_K_iffY hP.piF L.hn).mp h
          omega
      refine ⟨Hull.psi hw hKκ hσ.1 hκ.1 hd.1, fun hle => Hull.psi hw hKκ (hσ.2 hσN)
        (hκ.2 (Or.inr ?_)) (hd.2 hdN)⟩
      rcases hle with e | h
      · cases e
      · exact (lt_K_iffY hP.piF L.hN).mpr ((lt_K_iffY hw L.hN).mp h)
    · exact L.pk_of_wmax ((MIH d (hd.2 hdN) (lt_of_lt_of_leY wd wg wa hdg hga)).2 σ κ (hσ.2 hσN)
        (L.hG κ hκ.1 (L.ltK hP.piF he.symm)) he.symm hw) (L.ltK hw he.symm)

/-- 列の上の `Good` な崩壊の Mahlo 添字は `Z` に入る -/
theorem mahlo_wk {a : Tm} (wa : WNF a) (haN : Le a (.K N))
    (MIH : ∀ b, Z C n N b → Lt b a → CollOK C n N b) {ζ ρ b : Tm} (hγ : C.Good (.Psi ζ ρ b))
    (hl : lev ρ = n) (hζa : Le ζ a) : Z C n N ζ := by
  have wγ := hγ.1.wf_of
  have hP := wγ.psi
  have hζH : Hull C.I (.Psi ζ ρ b) C.W ζ := by
    cases hγ.1 with
    | mem _ _ hlt => exact absurd hlt (Lt.irrefl _)
    | psi _ _ hs _ _ => exact hs
  exact (L.coeffK wa haN MIH wγ hl hP.xiF hζa (ζ.size + 1)
    (fun x hx hxθ _ => hγ.2.1 x hx hxθ) ζ hζH (Nat.lt_succ_self _) (FWOrder.k2s wγ) hP.Cs).2
    (le_transY hP.xiF wa L.wN hζa haN)

/-- Mahlo 添字についての帰納法：引数 `a` 未満の引数の崩壊が `W` に入るとき、Mahlo 添字が `a` 以下で `Z` に入る
    階 `n` の `Good` な `Ψ^ζ_ρ(b)` は `W` に入る -/
theorem mahlo_step {a : Tm} (wa : WNF a) (haN : Le a (.K N))
    (MIH : ∀ b, Z C n N b → Lt b a → CollOK C n N b) :
    ∀ ζ, Acc (Rel (Z C n N)) ζ → Z C n N ζ → Le ζ a → ∀ ρ b, WNF (.Psi ζ ρ b) →
      lev ρ = n → C.Good (.Psi ζ ρ b) → C.W (.Psi ζ ρ b) := by
  intro ζ hacc
  induction hacc with
  | intro ζ _ IH =>
  intro hζ hζa ρ b hw hK hGγ
  refine wmax_of_good_hyp hGγ (hyp_of_good hGγ ?_)
  intro γ' τ' hγ' hγ'γ _ hc hch _ _
  have wγ' := hγ'.1.wf_of
  rcases hc with ⟨m, b', e, -⟩ | ⟨ζ', b', rfl⟩
  · cases e
  obtain ⟨ζ'', ρ'', b'', rfl, hle⟩ := hch.mahlo wγ' _ _ _ rfl
  have hP := wγ'.psi
  have hle' : Le (mi ρ'') ζ := hle
  have hζ''ζ : Lt ζ'' ζ := lt_of_lt_of_leY hP.xiF (WNF.mi hP.piF) hζ.wf hP.mlt hle'
  have hK' : lev ρ'' = n := (Ch.lev_eq hch).trans hK
  have hζ''a : Le ζ'' a := Or.inr (lt_of_lt_of_leY hP.xiF hζ.wf wa hζ''ζ hζa)
  have hW := L.mahlo_wk wa haN MIH hγ' hK' hζ''a
  exact IH ζ'' ⟨hW, hζ''ζ⟩ hW hζ''a ρ'' b'' wγ' hK' hγ'

/-! ### 階 `n` の崩壊の閉包 -/

/-- `Z` の元を引数とする階 `n` の崩壊は `W` に入る（引数 `a ∈ Z` についての帰納法。
    `Ψ^ξ_π(a)` はさらに Mahlo 添字 `ξ ∈ Z` についての帰納法） -/
theorem coll_wk (hwf : ∀ x, Z C n N x → Acc (Rel (Z C n N)) x) :
    ∀ a, Z C n N a → Le a (.K N) → CollOK C n N a := by
  have wK := L.wK
  have wN := L.wN
  intro a ha
  induction hwf a ha with
  | intro a _ MIH0 =>
    intro haN
    have wa := ha.wf
    have MIH : ∀ b, Z C n N b → Lt b a → CollOK C n N b := fun b hb hba =>
      MIH0 b ⟨hb, hba⟩ hb (Or.inr (lt_of_lt_of_leY hb.wf wa wN hba haN))
    refine ⟨fun hI hw => ?_, fun ξ0 π hξ0 hπ hπn hw0 => ?_⟩
    · -- `Ξ_n(a)`
      have hXK : Lt (.Xi n a) (.K n) := L.ltK hw rfl
      have hθX : Le C.θ (.Xi n a) := θ_le L.hn L.hθ hw (Nat.le_refl _)
      have hnα := nr_specY _ hw
      have bound : ∀ x w, Hull C.I (.Xi n a) C.W x → C.W w → Lt w (.Xi n a) → ¬ Lt w x →
          C.W x := fun x w hx hW hwlt hn =>
        wmax_bounded hw hθX hx hW (le_of_not_ltY (wmax_wf hW) hx.wf_of hn)
          (lt_transY (wmax_wf hW) hw hnα.1 hwlt hnα.2.2)
      have hGx : C.Good (.Xi n a) := by
        refine ⟨Hull.xi hw hI hXK (Hull.lower (HW hw hθX) hw wK (Or.inr hXK) ha.hull), ?_, hθX⟩
        intro β1
        induction β1 using size_induction with
        | h β1 LIH =>
          intro hβ hβlt
          have below : ∀ x, WNF x → Lt x β1 → Lt x (.Xi n a) :=
            fun x wx h => lt_transY wx hβ.wf_of hw h hβlt
          cases hβ with
          | zero => exact wmax_zero
          | one => exact wmax_one
          | K hj' hi => exact L.hG _ (Hull.K hj' hi) (lt_transY (WNF.K' hj') hw wK hβlt hXK)
          | mem hX _ _ => exact hX
          | plus hw₁ hb₁ hb₂ =>
            exact wmax_add hw₁
              (LIH _ (by size_omega) hb₁ (below _ hw₁.plus.1 (lt_plus_leftY hw₁)))
              (LIH _ (by size_omega) hb₂ (below _ hw₁.plus.2.1 (lt_plus_rightY hw₁)))
          | om hw₁ hd =>
            exact wmax_om _ (LIH _ (by size_omega) hd (below _ hw₁.om.1 hw₁.om.2.2)) hw₁
          | @xi j' d hw₁ hi hXKj hd =>
            have hjj : j' = n := by
              have h1 := (lt_K_iffY hw hw₁.xi.1).mp hXKj
              have h2 := lev_le_of_lt_gen hβlt
              simp only [lev] at h1 h2
              omega
            subst hjj
            by_cases hda : d = a
            · subst hda
              exact absurd hβlt (Lt.irrefl _)
            rcases (ff_xiY hw₁ hw hda).mp hβlt with ⟨hdlt, hfr⟩ | ⟨-, w, hwfr, hwn⟩
            · have wd := hw₁.xi.2.1
              have hPd := L.coeffK wa haN MIH hw rfl wd (Or.inr hdlt) _
                (fun x hx hxθ hs => LIH x hs hx hxθ) d hd (by size_omega) hfr hw₁.xi.2.2.2
              exact (MIH d (hPd.2 (Or.inr (lt_of_lt_of_leY wd wa wN hdlt haN))) hdlt).1 hi hw₁
            · exact bound _ w (Hull.xi hw₁ hi hXKj hd)
                (L.fr_hullK ha.hull wK (Or.inl rfl) w hwfr) (FWOrder.k2x hw w hwfr) hwn
          | @psi s κ d hw₁ hσ hs hκ hd =>
            rcases hw₁.shape with ⟨c', rfl, rfl⟩ | -
            · exact absurd hβlt (Lt.asymmY hw hw₁ ((lt_OF_psiOm (Or.inl ⟨n, a, rfl⟩) hw hw₁).mpr
                ((lt_OF_omG (Or.inl ⟨n, a, rfl⟩) hw hw₁.psiOm.1).mp hσ)))
            · have hl : lev κ = n := by
                have h1 := lev_le_of_lt_gen hσ
                have h2 := lev_le_of_lt_gen hβlt
                simp only [lev] at h1 h2
                omega
              obtain ⟨-, w, hwfr, hwn⟩ := wit_psi_xi hw₁ hw hl hβlt hσ
              exact bound _ w (Hull.psi hw₁ hσ hs hκ hd)
                (L.fr_hullK ha.hull wK (Or.inl rfl) w hwfr) (FWOrder.k2x hw w hwfr) hwn
      have h15xi : H15 C (.Xi n a) := by
        intro γ' τ' hγ' hγ'γ _ hc hch _ _
        have wγ' := hγ'.1.wf_of
        rcases hc with ⟨m, b', e, -⟩ | ⟨ζ', b', rfl⟩
        · cases e
        obtain ⟨ζ'', ρ'', b'', rfl, hle⟩ := hch.mahlo wγ' _ _ _ rfl
        have hP := wγ'.psi
        have hle' : Le (mi ρ'') a := hle
        have hK' : lev ρ'' = n := Ch.lev_eq hch
        have hζa : Le ζ'' a := Or.inr (lt_of_lt_of_leY hP.xiF (WNF.mi hP.piF) wa hP.mlt hle')
        have hW := L.mahlo_wk wa haN MIH hγ' hK' hζa
        exact L.mahlo_step wa haN MIH ζ'' (hwf ζ'' hW) hW hζa ρ'' b'' wγ' hK' hγ'
      exact wmax_of_good_hyp hGx (hyp_of_good hGx h15xi)
    · -- `Ψ^ξ_π(a)`：Mahlo 添字 `ξ` についての帰納法
      have wπ := wmax_wf hπ
      have hπK := L.ltK wπ hπn
      have keyξ : ∀ ξ, Acc (Rel (Z C n N)) ξ → Z C n N ξ → WNF (.Psi ξ π a) →
          C.W (.Psi ξ π a) := by
        intro ξ haccξ
        induction haccξ with
        | intro ξ _ XIH0 =>
          intro hξ hw
          have XIH : ∀ σ, Z C n N σ → Lt σ ξ → WNF (.Psi σ π a) → C.W (.Psi σ π a) :=
            fun σ hσ hσξ => XIH0 σ ⟨hσ, hσξ⟩ hσ
          have wξ := hw.psi.xiF
          have hnα := nr_specY _ hw
          have hγπ := lt_psi_targetY hw
          have hηK : Lt (.Psi ξ π a) (.K n) := L.ltK hw hπn
          have hθX : Le C.θ (.Psi ξ π a) := θ_le L.hn L.hθ hw (Nat.le_of_eq hπn.symm)
          have hullK : ∀ {x}, Hull C.I (.K n) C.W x → Hull C.I (.Psi ξ π a) C.W x :=
            fun hx => Hull.lower (HW hw hθX) hw wK (Or.inr hηK) hx
          have bound : ∀ x w, Hull C.I (.Psi ξ π a) C.W x → C.W w → Lt w (.Psi ξ π a) →
              ¬ Lt w x → C.W x := fun x w hx hW hwlt hn =>
            wmax_bounded hw hθX hx hW (le_of_not_ltY (wmax_wf hW) hx.wf_of hn)
              (lt_transY (wmax_wf hW) hw hnα.1 hwlt hnα.2.2)
          have hπK' : Le π (.K n) := Or.inr hπK
          have hGη : C.Good (.Psi ξ π a) := by
            refine ⟨Hull.psi hw hγπ (hullK hξ.hull) (wmax_hull hπ hw hθX) (hullK ha.hull), ?_, hθX⟩
            intro β1
            induction β1 using size_induction with
            | h β1 LIH =>
              intro hβ hβlt
              have good : ∀ x, Hull C.I (.Psi ξ π a) C.W x → Lt x (.Psi ξ π a) →
                  x.size < β1.size → C.W x := fun x hx hxθ hs => LIH x hs hx hxθ
              have below : ∀ x, WNF x → Lt x β1 → Lt x (.Psi ξ π a) :=
                fun x wx h => lt_transY wx hβ.wf_of hw h hβlt
              have coeffA : ∀ x, Hull C.I (.Psi ξ π a) C.W x → x.size < β1.size →
                  inC x a (.Psi ξ π a) = true → PK C n N x := fun x hx hs hC =>
                L.coeffK wa haN MIH hw hπn wa (Or.inl rfl) _ good x hx hs
                  (fun w hw' => (fr_spec hw').2) hC
              cases hβ with
              | zero => exact wmax_zero
              | one => exact wmax_one
              | K hj' hi => exact L.hG _ (Hull.K hj' hi) (lt_transY (WNF.K' hj') hw wK hβlt hηK)
              | mem hX _ _ => exact hX
              | plus hw₁ hb₁ hb₂ =>
                exact wmax_add hw₁
                  (LIH _ (by size_omega) hb₁ (below _ hw₁.plus.1 (lt_plus_leftY hw₁)))
                  (LIH _ (by size_omega) hb₂ (below _ hw₁.plus.2.1 (lt_plus_rightY hw₁)))
              | om hw₁ hd =>
                exact wmax_om _ (LIH _ (by size_omega) hd (below _ hw₁.om.1 hw₁.om.2.2)) hw₁
              | @xi j d hw₁ hi hK hd =>
                rcases hw.shape with ⟨c, rfl, rfl⟩ | hsh
                · exact wmax_bounded hw hθX (Hull.xi hw₁ hi hK hd) (wmax_om_arg hπ)
                    (Or.inr ((lt_OF_psiOm (Or.inl ⟨j, d, rfl⟩) hw₁ hw).mp hβlt))
                    (lt_transY hw.psiOm.1 hw hnα.1 (FWOrder.cx hw) hnα.2.2)
                · have hl : lev π = j := by
                    have h1 := lev_le_of_lt_gen hβlt
                    have h2 := (lt_K_iffY hw hw₁.xi.1).mp hK
                    simp only [lev] at h1 h2
                    omega
                  have hjn : j = n := hl.symm.trans hπn
                  have wd := hw₁.xi.2.1
                  have hn' := (lt_xi_psiY hl).mp hβlt
                  rw [lt_psi_xiY hl] at hn'
                  by_cases hda : Lt d a
                  · have hC : inC d a (.Psi ξ π a) = true := by
                      cases e : inC d a (Tm.Psi ξ π a)
                      · exact absurd (Or.inr ⟨hda, e⟩) hn'
                      · rfl
                    have hPd := coeffA d hd (by size_omega) hC
                    subst hjn
                    exact (MIH d (hPd.2 (Or.inr (lt_of_lt_of_leY wd wa wN hda haN))) hda).1 hi hw₁
                  · have hxπ : Lt (.Xi j d) π := by
                      cases e : cmp π (.Xi j d) with
                      | gt => exact lt_of_gtY wπ hw₁ e
                      | _ => exact absurd (Or.inl (by rw [e]; decide)) hn'
                    obtain ⟨w, hwfr, hwn⟩ := wit_xi_tgt π wπ hsh hw₁ wa hxπ hl hw.psi.Cpi
                      (le_of_not_ltY wd wa hda)
                    exact bound _ w (Hull.xi hw₁ hi hK hd) (fr_wmax wπ π hπ w hwfr)
                      (FWOrder.k2t hw w hwfr) hwn
              | @psi σ κ d hw₁ hσ hσH hκ hd =>
                have wσ := hw₁.psi.xiF
                have wd := hw₁.psi.aF
                have hl : lev κ = lev π := by
                  have h1 := lev_le_of_lt_gen hσ
                  have h2 := lev_le_of_lt_gen hβlt
                  simp only [lev] at h1 h2
                  omega
                rcases (lt_psi_psiY hl hβlt.ne).mp hβlt with
                  h1 | ⟨-, hβπ, (⟨hda, hdC, hσC, hκC⟩ | ⟨had, hnC⟩ | ⟨hda, e, hσξ, hσC⟩ |
                    ⟨hξσ, hnC⟩)⟩
                · exact absurd hσ h1
                · -- (1)
                  have hdN : Le d (.K N) := Or.inr (lt_of_lt_of_leY wd wa wN hda haN)
                  exact (MIH d ((coeffA d hd (by size_omega) hdC).2 hdN) hda).2 σ κ
                    ((coeffA σ hσH (by size_omega) hσC).2 (le_transY wσ wd wN hw₁.xi_le hdN))
                    (L.hG κ (coeffA κ hκ (by size_omega) hκC).1
                      (L.ltK hw₁.psi.piF (hl.trans hπn))) (hl.trans hπn) hw₁
                · -- (2)
                  obtain ⟨w, hwfr, hwn⟩ := wit_c2 hw hw₁ wd (le_of_ne_gtY wa wd had) hβπ hnC
                  rcases hwfr with hwfr | hwfr | hwfr
                  · exact bound _ w (Hull.psi hw₁ hσ hσH hκ hd)
                      (L.fr_hullK ha.hull wπ hπK' w hwfr) (FWOrder.k2 hw w hwfr) hwn
                  · exact bound _ w (Hull.psi hw₁ hσ hσH hκ hd) (fr_wmax wπ π hπ w hwfr)
                      (FWOrder.k2t hw w hwfr) hwn
                  · exact bound _ w (Hull.psi hw₁ hσ hσH hκ hd)
                      (L.fr_hullK hξ.hull wπ hπK' w hwfr) (FWOrder.k2s hw w hwfr) hwn
                · -- (3)
                  have e' := FWOrder.eq wd wa hda
                  subst e' e
                  exact XIH σ ((coeffA σ hσH (by size_omega) hσC).2
                    (le_transY wσ wd wN hw₁.xi_le haN)) hσξ hw₁
                · -- (4)
                  obtain ⟨w, hwfr, hwn⟩ := wit_c4 hw hw₁ wσ hβlt hξσ hnC
                  exact bound _ w (Hull.psi hw₁ hσ hσH hκ hd)
                    (L.fr_hullK hξ.hull hw (Or.inr hηK) w hwfr) (fr_spec hwfr).2 hwn
          exact L.mahlo_step wa haN MIH ξ (hwf ξ hξ) hξ hw.xi_le π a hw hπn hGη
      exact keyξ ξ0 (hwf ξ0 hξ0) hξ0 hw0

/-- `K_n` は `W` に入る -/
theorem wmax_K (hI : C.I n)
    (hwf : ∀ M, n ≤ M → ∀ x, Z C n M x → Acc (Rel (Z C n M)) x) : C.W (.K n) := by
  have wK := L.wK
  have hG : C.Good (.K n) := ⟨Hull.K L.hn hI, L.hG, Or.inr L.hθ⟩
  refine wmax_of_good_hyp hG (hyp_of_good hG ?_)
  intro γ τ hγ _ Obs hc hch hτH hfr
  have wγ := hγ.1.wf_of
  rcases hc with ⟨m, b, e, rfl⟩ | ⟨ξ, b, rfl⟩
  · injection e with e
    subst e
    have hγτ := hch.le wγ
    cases hτH with
    | mem hX _ _ => exact Obs _ hX hγτ
    | xi hw _ _ hb =>
      have hτK : Lt (.Xi n b) (.K n) := L.ltK hw rfl
      have wb := hw.xi.2.1
      have hbK : Hull C.I (.K n) C.W b :=
        hull_transfer wK (Or.inr L.hθ) wK (Or.inl rfl) (b.size + 1)
          (fun x hx hxγ _ => hγ.2.1 x hx hxγ) b hb (Nat.lt_succ_self _) (fun w hw' => hfr w (by
            rw [fr]
            simp only [Lt.irrefl, ↓reduceIte]
            exact fr_sub wK hw (Or.inr hτK) wb hw' (FWOrder.k2x hw w hw')))
      obtain ⟨M, hM⟩ := hull_bdd hbK
      have L' : Lv C n (M + n + lev b) :=
        ⟨L.hn, by have := L.hn; omega, L.hθ, L.hG⟩
      exact Obs _ ((L'.coll_wk (hwf _ (by omega)) b (hM _ (by omega))
        (Or.inr ((lt_K_iffY wb L'.hN).mpr (by omega)))).1 hI hw) hγτ
  · exfalso
    exact not_tgt_of_shape (fun _ e => by cases e) (fun _ _ e => by cases e)
      (fun _ _ _ e => by cases e) (hch.wnf wγ).psi.tgt

end Lv

/-! ### 土台を上げる -/

/-- 使う番号が全て `n` 未満なら、`C^{K_n}(X)` の元は `K_n` 未満 -/
theorem hull_lt_K {I : Nat → Prop} {X : Tm → Prop} {n : Nat} (hn : 1 ≤ n) (hI : ∀ i, I i → i < n)
    {x : Tm} (h : Hull I (.K n) X x) : Lt x (.K n) := by
  have wK := WNF.K' hn
  induction h with
  | zero => exact zero_lt (by intro e; cases e)
  | one => exact (lt_K_iffY WNF.one hn).mpr hn
  | K hm hi => exact lt_of_lev_lt' (by have := hI _ hi; simp only [lev]; omega)
  | mem _ _ hlt => exact hlt
  | plus hw _ _ iha _ => exact (lt_plus_prin_iffY hw rfl).mpr iha
  | om hw _ iha =>
    exact (lt_K_iffY hw hn).mpr ((lt_K_iffY hw.om.1 hn).mp iha)
  | xi hw hi hα _ _ =>
    exfalso
    have h1 := (lt_K_iffY wK hw.xi.1).mp hα
    have := hI _ hi
    simp only [lev] at h1
    omega
  | psi hw hα _ _ _ _ ihσ _ => exact absurd hα (Lt.asymmY hw.psi.piF wK ihσ)

/-- `W ∩ K_n` を土台にし、番号を `N` 以下に限る -/
def Ctx.up (C : Ctx) {n N : Nat} (L : Lv C n N) (hI : C.I n) (hnN : n ≤ N) : Ctx where
  I i := C.I i ∧ i ≤ N
  θ := .K n
  B x := C.W x ∧ Lt x (.K n)
  down i j h hj := ⟨C.down i j h hj.1, Nat.le_trans h hj.2⟩
  dec i := (C.dec i).elim
    (fun h => (Nat.decLe i N).em.elim (fun h' => Or.inl ⟨h, h'⟩) (fun h' => Or.inr (fun h => h' h.2)))
    (fun h => Or.inr (fun h' => h h'.1))
  hθ := Or.inr ⟨n, L.hn, ⟨hI, hnN⟩, rfl⟩
  wf _ h := wmax_wf h.1
  lt _ h := h.2
  acc x h := acc_sub (fun _ h => h.1) x (wmax_acc h.1)
  good x h hlt := ⟨L.hG x (h.mapI (fun _ h => h.1) (fun _ hX hw hlt => Hull.mem hX.1 hw hlt)
    (fun _ _ _ h => h)) hlt, hlt⟩
  frB hR x h w hw := by
    have wx := wmax_wf h.1
    have hW := fr_wmax hR x h.1 w hw
    exact ⟨hW, lt_of_le_of_ltY (wmax_wf hW) wx L.wK (fr_leY hR wx hw) h.2⟩
  omB c h := by
    have hw := wmax_wf h.1
    exact ⟨wmax_om_arg h.1, lt_transY hw.om.1 hw L.wK hw.om.2.2 h.2⟩

/-- 土台を上げた区別集合が生成集合を含めば、`Z` は整礎 -/
theorem acc_Z {n N : Nat} (L : Lv C n N) (hI : C.I n) (hnN : n ≤ N)
    (h : ∀ x, Hull (C.up L hI hnN).I (.K n) (C.up L hI hnN).W x → (C.up L hI hnN).W x) :
    ∀ x, Z C n N x → Acc (Rel (Z C n N)) x := by
  have e : ∀ x, Z C n N x → (C.up L hI hnN).W x := fun x hx => h x
    (hx.mono (fun y hy _ hlt => (wmax_iff (C := C.up L hI hnN) hlt).mpr ⟨hy, hlt⟩))
  exact fun x hx => acc_sub e x (wmax_acc (e x hx))

/-- 番号の無い階では `Z` の元は全て `W` に入る -/
theorem acc_Z_top {n N : Nat} (L : Lv C n N) (hI : ¬ C.I n) :
    ∀ x, Z C n N x → Acc (Rel (Z C n N)) x := by
  have e : ∀ x, Z C n N x → C.W x := fun x hx => L.hG x hx.hull
    (hull_lt_K L.hn (fun i hi => Nat.lt_of_not_le (fun h => hI (C.down n i h hi))) hx.hull)
  exact fun x hx => acc_sub e x (wmax_acc (e x hx))

/-- `Z` の整礎性の仮定の下で、`C^θ(W)` の元は全て `W` に入る -/
theorem hull_sub_W (hwf : ∀ n N, Lv C n N → C.I n → n ≤ N →
    ∀ x, Z C n N x → Acc (Rel (Z C n N)) x) : ∀ x, Hull C.I C.θ C.W x → C.W x := by
  have hK : ∀ n, 1 ≤ n → C.I n → C.W (.K n) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ihn =>
      intro hn hi
      have wK := WNF.K' hn
      rcases triY C.wθ wK with h | h | h
      · have L : Lv C n n := ⟨hn, hn, h, goodK hn (fun j hj hi hjn => ihn j hjn hj hi)⟩
        exact L.wmax_K hi (fun M hM => hwf n M ⟨hn, by omega, h, L.hG⟩ hi hM)
      · rw [← h]; exact wmax_θ
      · exact wmax_low C.wθ (Or.inl rfl) (Hull.K hn hi) h
  intro x hx
  induction hx with
  | zero => exact wmax_zero
  | one => exact wmax_one
  | K hn hi => exact hK _ hn hi
  | mem hX _ _ => exact hX
  | plus hw _ _ iha ihb => exact wmax_add hw iha ihb
  | om hw _ iha => exact wmax_om _ iha hw
  | @xi n a hw hi hα _ iha =>
    have hn := hw.xi.1
    have wa := hw.xi.2.1
    have hG := goodK (C := C) hn (fun j hj hi _ => hK j hj hi)
    obtain ⟨M, hM⟩ := hull_bdd (wmax_hull iha (WNF.K' hn) (Or.inr hα))
    have L : Lv C n (M + n + lev a) := ⟨hn, by omega, hα, hG⟩
    exact (L.coll_wk (hwf _ _ L hi (by omega)) a (hM _ (by omega))
      (Or.inr ((lt_K_iffY wa L.hN).mpr (by omega)))).1 hi hw
  | @psi ξ π a hw hα _ _ _ ihξ ihσ iha =>
    have wa := hw.psi.aF
    have wπ := hw.psi.piF
    have hn : 1 ≤ lev π := lev_posY wπ (by
      intro e; rw [e] at hα; exact not_lt_zero _ hα)
    have hθ : Lt C.θ (.K (lev π)) :=
      lt_transY C.wθ wπ (WNF.K' hn) hα ((lt_K_iffY wπ hn).mpr (Nat.le_refl _))
    have hG := goodK (C := C) hn (fun j hj hi _ => hK j hj hi)
    obtain ⟨M₁, h₁⟩ := hull_bdd (wmax_hull iha (WNF.K' hn) (Or.inr hθ))
    obtain ⟨M₂, h₂⟩ := hull_bdd (wmax_hull ihξ (WNF.K' hn) (Or.inr hθ))
    have L : Lv C (lev π) (M₁ + M₂ + lev π + lev a) := ⟨hn, by omega, hθ, hG⟩
    have hacc := (C.dec (lev π)).elim (fun hi => hwf _ _ L hi (by omega)) (fun hi => acc_Z_top L hi)
    exact (L.coll_wk hacc a (h₁ _ (by omega))
      (Or.inr ((lt_K_iffY wa L.hN).mpr (by omega)))).2 ξ π (h₂ _ (by omega)) ihσ rfl hw

/-- 番号に上限 `N` があるとき（土台の番号と `N` の差についての帰納法） -/
theorem hull_sub_W_bdd (N : Nat) : ∀ k m, N ≤ m + k → ∀ C : Ctx, (∀ i, C.I i → i ≤ N) →
    (∀ n, 1 ≤ n → Lt C.θ (.K n) → m < n) → ∀ x, Hull C.I C.θ C.W x → C.W x := by
  intro k
  induction k with
  | zero =>
    intro m hm C hI hθ
    refine hull_sub_W (fun n M L hi _ => ?_)
    exact absurd (hθ n L.hn L.hθ) (by have := hI n hi; omega)
  | succ k ih =>
    intro m hm C hI hθ
    refine hull_sub_W (fun n M L hi hnM => acc_Z L hi hnM (ih n ?_ (C.up L hi hnM)
      (fun i h => hI i h.1) (fun j hj h => ?_)))
    · have := hθ n L.hn L.hθ
      omega
    · have := (lt_K_iffY (WNF.K' L.hn) hj).mp h
      simp only [lev] at this; omega

/-! ### 主定理 -/

/-- 土台が空で、番号に制限の無い場合 -/
def Ctx.base : Ctx where
  I _ := True
  θ := .zero
  B _ := False
  down _ _ _ _ := trivial
  dec _ := Or.inl trivial
  hθ := Or.inl rfl
  wf _ h := h.elim
  lt _ h := h.elim
  acc _ h := h.elim
  good _ _ h := not_lt_zero _ h
  frB _ _ h := h.elim
  omB _ h := h

/-- 標準形は全て最大区別集合に入る -/
theorem wmax_of_WNF {t : Tm} (h : WNF t) : Ctx.base.W t := by
  have key : ∀ x, Hull Ctx.base.I Ctx.base.θ Ctx.base.W x → Ctx.base.W x :=
    hull_sub_W (fun n M L hi hnM => acc_Z L hi hnM (hull_sub_W_bdd M M n (by omega) _
      (fun i h => h.2) (fun j hj h => by
        have := (lt_K_iffY (WNF.K' L.hn) hj).mp h
        simp only [lev] at this; omega)))
  have hpos : ∀ {σ : Tm}, σ ≠ .zero → Lt Ctx.base.θ σ := fun h => zero_lt h
  refine key t ?_
  induction t with
  | zero => exact Hull.zero
  | one => exact Hull.one
  | K n => exact Hull.K h.k trivial
  | plus a b iha ihb => exact Hull.plus h (iha h.plus.1) (ihb h.plus.2.1)
  | Om a iha => exact Hull.om h (iha h.om.1)
  | Xi n a iha => exact Hull.xi h trivial (hpos (by intro e; cases e)) (iha h.xi.2.1)
  | Psi ξ π a ihξ ihπ iha =>
    exact Hull.psi h (hpos h.psi.tgt.ne_zero) (ihξ h.psi.xiF) (ihπ h.psi.piF) (iha h.psi.aF)

/-- 体系全体の整列性：標準形（`isNF t = true`）全体の上の `<` は整礎。`Classical.choice` も大基数の仮定も
    使わない（公理は `propext`・`Quot.sound` だけ。下の `#guard_msgs` で検査） -/
theorem _root_.CompactOCF.wellFounded_isNF :
    WellFounded (fun a b : {t : Tm // isNF t = true} => Lt a.1 b.1) := by
  refine ⟨fun ⟨t, ht⟩ => ?_⟩
  induction wmax_acc (wmax_of_WNF ht) with
  | intro t _ ih => exact ⟨_, fun ⟨u, hu⟩ hlt => ih u ⟨wmax_of_WNF hu, hlt⟩ hu⟩

end CompactOCF.W.WFY

/-- info: 'CompactOCF.wellFounded_isNF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CompactOCF.wellFounded_isNF
