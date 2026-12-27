import CompactV2.Mahlo.Val

/-! # 逆向きの写像の値についての補題

重み `k` 未満で `rho` が標準形と順序を保つ（`IH k`）と仮定して、重み `k` 以下の節点について示す。

* `m1`：`l < z < etg l` なら `bv l < cv z`。`bc`：`w ∈ C(ar v, v)`、`v ≤ w` なら `bv w < cv v`。
* `posR`・`posP`：値が標準形になるための所属の条件。`neg`：所属の条件は値から元の項へ戻せる。 -/

namespace CompactOCF.Bk

open Tm W
open FS (par mx_mem le_mx wnf_fr isNd isNd_iff)

local notation "Mt" => MahloOCF.Tm
local notation "Mw" => MahloOCF.WNF
local notation a " <ₘ " b => MahloOCF.Lt a b
local notation a " ≤ₘ " b => MahloOCF.Le a b
open MahloOCF.V (ba F tau wnf_ba lt_ba ba_lt le_ba ba_ne)

variable {a b c d f g h l r t u v w x y z : Tm} {i j k n : Nat}

theorem bv_zero : bv .zero = .zero := by rw [bv]; intros; contradiction

theorem up_cases (hf : D f) : up z f = .zero ∨ (D (up z f) ∧ P (up z f)) := (up_spec hf).imp id fun h => ⟨h.1, h.2.1⟩

/-- `up w (par w)` の性質 -/
theorem uz_spec (hw : D w) (hn : Node w) : up w (par w) = .zero ∨
    (D (up w (par w)) ∧ P (up w (par w)) ∧ Lt (up w (par w)) w ∧ Lt w (etg (up w (par w))) ∧ (up w (par w)).size < w.size) := by
  refine (up_spec (z := w) hw.par).imp id fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, ?_, h4, size_uz hn⟩
  have h0 : par w ≠ .zero := fun e => by
    refine h2.node.ne_zero ?_
    rw [e, up]; rfl
  exact lt_of_le_of_ltY h1.w hw.par.w hw.w h3 (par_lt h0).2

namespace IH

theorem mono (H : IH k) (h : j ≤ k) : IH j :=
  ⟨fun ht h1 => H.w ht (Nat.lt_of_lt_of_le h1 h), fun ha hb h1 h2 => H.o ha hb (Nat.lt_of_lt_of_le h1 h) (Nat.lt_of_lt_of_le h2 h)⟩

variable (H : IH k)
include H

theorem wF (ht : D t) (h : wt t < k) : Mw (F (rho t)) := MahloOCF.V.wnf_F (H.w ht h)

theorem oF (ha : D a) (hb : D b) (h1 : wt a < k) (h2 : wt b < k) (h : Lt a b) : F (rho a) <ₘ F (rho b) :=
  MahloOCF.V.F_lt (H.w ha h1) (H.w hb h2) (H.o ha hb h1 h2 h)

/-- 値の大小は元の大小から来る -/
theorem o' (ha : D a) (hb : D b) (h1 : wt a < k) (h2 : wt b < k) (h : rho a <ₘ rho b) : Lt a b := by
  rcases triY ha.w hb.w with e | e | e
  · exact e
  · rw [e] at h; exact absurd h (MahloOCF.Lt.irrefl _)
  · exact absurd h (MahloOCF.Lt.asymmY (H.w hb h2) (H.w ha h1) (H.o hb ha h2 h1 e))

omit H in
theorem ar_lt (hn : Node w) (h : wt w ≤ k) : wt (ar w) < k := Nat.lt_of_lt_of_le (wt_lt hn.size.2.2) h

/-- `bv` の値は標準形 -/
theorem wB : ∀ {v}, D v → (v = .zero ∨ P v) → wt v ≤ k → Mw (bv v) := by
  intro v
  induction v using size_induction with
  | h v ih =>
  rintro hv (rfl | hP) hk
  · rw [bv_zero]; exact .zero
  · rw [bv_eq hP]
    refine MahloOCF.succT_WNF (wnf_ba rfl (H.wF (hv.ar hP.node) (ar_lt hP.node hk)) ?_)
    obtain e | ⟨h1, h2, _, _, h5⟩ := uz_spec hv hP.node
    · rw [e, bv_zero]; exact .zero
    · exact ih _ h5 h1 (.inr h2) (by have := wt_lt h5; omega)

theorem wU (hw : D w) (hn : Node w) (hk : wt w ≤ k) : Mw (bv (up w (par w))) := by
  obtain e | ⟨h1, h2, _, _, h5⟩ := uz_spec hw hn
  · rw [e, bv_zero]; exact .zero
  · exact H.wB h1 (.inr h2) (by have := wt_lt h5; omega)

theorem wcv (hw : D w) (hn : Node w) (hk : wt w ≤ k) : Mw (cv w) := wnf_ba rfl (H.wF (hw.ar hn) (ar_lt hn hk)) (H.wU hw hn hk)

omit H in
theorem cv_lt (hP : P w) : cv w <ₘ bv w := by rw [bv_eq hP]; exact MahloOCF.lt_succT _

theorem m1 : ∀ n {l z}, l.size + z.size ≤ n → D l → P l → D z → P z → wt l ≤ k → wt z ≤ k → Lt l z → Lt z (etg l) → bv l <ₘ cv z := by
  intro n
  induction n with
  | zero => intro l z hs; have := l.size_pos; omega
  | succ n ih =>
  intro l z hs hl Pl hz Pz kl kz h1 h2
  have T := et hl Pl
  have aux : ∀ {f}, D f → Node f → f.size < z.size → Le l f → Lt f z → bv l ≤ₘ bv (up z f) := by
    intro f
    induction f using size_induction with
    | h f ihf =>
    intro hf nf hs' h3 h4
    have kf := wt_lt hs'
    rw [up, dite_eq_left (isNd_iff.2 nf)]
    split <;> rename_i h5
    · obtain rfl | h3 := h3
      · exact .inl rfl
      · exact .inr (MahloOCF.transY (H.wB hl (.inr Pl) kl) (H.wcv hf nf (by omega)) (H.wB hf (.inr h5.1) (by omega))
          (ih (by omega) hl Pl hf h5.1 kl (by omega) h3 (lt_transY hf.w hz.w T.d.w h4 h2)) (cv_lt h5.1))
    · obtain rfl | h3 := h3
      · exact (h5 ⟨Pl, h2⟩).elim
      · obtain h6 | ⟨w, h6, h7⟩ | ⟨h6, h7, _⟩ := FL' hl Pl hf nf h3
        · exact (not_lt_of_leY T.d.w hf.w h6 (lt_transY hf.w hz.w T.d.w h4 h2)).elim
        · have hw := hf.leaf h6
          have h8 : Le w (par f) := le_mx (fun _ h => wnf_fr hf.w h) h6
          have h9 : Le l (par f) := le_transY hl.w hw.w hf.par.w (le_of_not_ltY hw.w hl.w h7) h8
          have h0 : par f ≠ .zero := fun e => by
            rw [e] at h9
            rcases h9 with h9 | h9
            · exact Pl.node.ne_zero h9
            · exact not_lt_zero _ h9
          have h' := par_lt h0
          have := size_par nf
          exact ihf _ this hf.par h'.1 (by omega) h9 (lt_transY hf.par.w hf.w hz.w h'.2 h4)
        · exact (h5 ⟨h6, h7 ▸ h2⟩).elim
  have hF := H.wF (hz.ar Pz.node) (ar_lt Pz.node kz)
  have hU := H.wU hz Pz.node kz
  obtain h3 | ⟨w, h3, h4⟩ | ⟨h3, h4, h5⟩ := FL' hl Pl hz Pz.node h1
  · exact (not_lt_of_leY T.d.w hz.w h3 h2).elim
  · have hw := hz.leaf h3
    have h8 : Le w (par z) := le_mx (fun _ h => wnf_fr hz.w h) h3
    have h9 : Le l (par z) := le_transY hl.w hw.w hz.par.w (le_of_not_ltY hw.w hl.w h4) h8
    have h0 : par z ≠ .zero := fun e => by
      rw [e] at h9
      rcases h9 with h9 | h9
      · exact Pl.node.ne_zero h9
      · exact not_lt_zero _ h9
    have h' := par_lt h0
    exact MahloOCF.lt_of_le_of_ltY (H.wB hl (.inr Pl) kl) hU (H.wcv hz Pz.node kz) (aux hz.par h'.1 (size_par Pz.node) h9 h'.2) (lt_ba rfl hF hU)
  · rw [bv_eq Pl]
    refine ba_lt rfl hF rfl (H.wF (hl.ar Pl.node) (ar_lt Pl.node kl)) (H.oF (hl.ar Pl.node) (hz.ar Pz.node) (ar_lt Pl.node kl) (ar_lt Pz.node kz) h5) hU (H.wU hl Pl.node kl) ?_
    obtain e | ⟨g1, g2, g3, g4, g5⟩ := uz_spec hl Pl.node
    · rw [e, bv_zero]; exact MahloOCF.zero_lt (ba_ne rfl)
    · have := wt_lt g5
      refine ih (by omega) g1 g2 hz Pz (by omega) kz (lt_transY g1.w hl.w hz.w g3 h1) ?_
      exact lt_of_lt_of_leY hz.w T.d.w (et g1 g2).d.w h2 (lam_le g1 g2 hl Pl g3 g4)

theorem bc (hv : D v) (Pv : P v) (kv : wt v ≤ k) : ∀ {w}, D w → P w → wt w ≤ k → inC w (ar v) v = true → ¬ Lt w v → bv w <ₘ cv v := by
  intro w
  induction w using size_induction with
  | h w ih =>
  intro hw Pw kw hC h1
  have hp := ((Pw.node.inC _ _).1 hC).resolve_left h1
  rw [bv_eq Pw]
  refine ba_lt rfl (H.wF (hv.ar Pv.node) (ar_lt Pv.node kv)) rfl (H.wF (hw.ar Pw.node) (ar_lt Pw.node kw))
    (H.oF (hw.ar Pw.node) (hv.ar Pv.node) (ar_lt Pw.node kw) (ar_lt Pv.node kv) hp.2.2.2) (H.wU hv Pv.node kv) (H.wU hw Pw.node kw) ?_
  obtain e | ⟨g1, g2, g3, g4, g5⟩ := uz_spec hw Pw.node
  · rw [e, bv_zero]; exact MahloOCF.zero_lt (ba_ne rfl)
  · have := wt_lt g5
    by_cases h2 : Lt (up w (par w)) v
    · exact H.m1 _ (Nat.le_refl _) g1 g2 hv Pv (by omega) kv h2 (lt_of_le_of_ltY hv.w hw.w (et g1 g2).d.w (le_of_not_ltY hw.w hv.w h1) g4)
    · exact ih _ g5 g1 g2 (by omega) (up_mem hw.par hv.w (par_inC hw Pw.node hv.w hC)) h2

end IH

/-- 所属の補題（`rho t`・`bv v` が `C(G, δ)` に入る）。`𝒯`・`ℬ` は部分項で閉じた集まり -/
theorem pos {𝒯 ℬ : Tm → Prop} {G δ : Mt} (hG : G ≠ .zero) (h0 : ∀ {t}, D t → 𝒯 t → Mw (rho t))
    (h1 : ∀ {a b}, 𝒯 (.plus a b) → 𝒯 a ∧ 𝒯 b) (h2 : ∀ {c}, 𝒯 (.Om c) → 𝒯 c)
    (h3 : ∀ {t}, D t → Node t → 𝒯 t → (rho t <ₘ δ) ∨ (𝒯 (ar t) ∧ (F (rho (ar t)) <ₘ G) ∧ (P t → 𝒯 (etg t) ∧ ℬ t ∧ bv t <ₘ G)))
    (h4 : ∀ {v}, D v → P v → ℬ v → 𝒯 (ar v) ∧ (up v (par v) ≠ .zero → ℬ (up v (par v)))) :
    ∀ m, (∀ v, wt v = m → D v → P v → ℬ v → MahloOCF.inC (bv v) G δ = true) ∧
      ∀ t, wt t = m → D t → 𝒯 t → MahloOCF.inC (rho t) G δ = true := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
  have hB : ∀ v, wt v = m → D v → P v → ℬ v → MahloOCF.inC (bv v) G δ = true := by
    intro v hm hv Pv hb
    have ⟨h5, h6⟩ := h4 hv Pv hb
    rw [bv_eq Pv, MahloOCF.V.inC_succT hG]
    refine MahloOCF.V.inC_ba ((MahloOCF.V.inC_F hG).trans ((ih _ (hm ▸ wt_lt Pv.node.size.2.2)).2 _ rfl (hv.ar Pv.node) h5)) ?_
    obtain e | ⟨g1, g2, _, _, g5⟩ := uz_spec hv Pv.node
    · rw [e, bv_zero]; exact MahloOCF.inC_zero _ _
    · exact (ih _ (hm ▸ wt_lt g5)).1 _ rfl g1 g2 (h6 g2.node.ne_zero)
  refine ⟨hB, fun t hm ht hT => ?_⟩
  have node (hn : Node t) : MahloOCF.inC (rho t) G δ = true := by
    obtain hP | hR | ⟨j, e, e2⟩ := node_cases ht hn
    · obtain h | ⟨h5, h6, h7⟩ := h3 ht hn hT
      · rw [rho_P ht hP] at h ⊢; exact MahloOCF.inC_psi_iff.2 (.inl h)
      · have ⟨h8, h9, h10⟩ := h7 hP
        rw [rho_P ht hP]
        exact MahloOCF.inC_psi_iff.2 (.inr ⟨(ih _ (hm ▸ wt_etg ht hP)).2 _ rfl (et ht hP).d h8, hB t hm ht hP h9, h10⟩)
    · obtain h | ⟨h5, h6, _⟩ := h3 ht hn hT
      · rw [rho_R ht hn hR.2] at h ⊢; exact MahloOCF.inC_xi_iff.2 (.inl h)
      · rw [rho_R ht hn hR.2]
        exact MahloOCF.inC_xi_iff.2 (.inr ⟨(MahloOCF.V.inC_F hG).trans ((ih _ (hm ▸ wt_lt hn.size.2.2)).2 _ rfl (ht.ar hn) h5), h6⟩)
    · rw [rho_A ht hn (e ▸ ix_can)]; exact MahloOCF.inC_M _ _ _
  cases t with
  | zero => rw [rho]; exact MahloOCF.inC_zero _ _
  | one => rw [rho]; exact MahloOCF.V.inC_one hG
  | K n => exact ht.o.elim
  | plus a b =>
    rw [rho, MahloOCF.inC_plus, (ih _ (hm ▸ wt_lt (by simp only [Tm.size]; omega))).2 a rfl ht.plus.1 (h1 hT).1,
      (ih _ (hm ▸ wt_lt (by simp only [Tm.size]; omega))).2 b rfl ht.plus.2 (h1 hT).2]; rfl
  | Om c =>
    rw [rho, MahloOCF.inC_om, MahloOCF.V.inC_tau hG (h0 ht.om (h2 hT))]
    exact (ih _ (hm ▸ wt_lt (by simp only [Tm.size]; omega))).2 c rfl ht.om (h2 hT)
  | Xi n a => exact node (.inl ⟨_, _, rfl⟩)
  | Psi ξ π a => exact node (.psi _ _ _)

namespace IH
variable (H : IH k)
include H

theorem posR (hr : D r) (Rr : R r) (kr : wt r ≤ k) {δ : Mt} (hδ : ∀ {l}, D l → Node l → wt l < k → Lt l r → rho l <ₘ δ) :
    MahloOCF.inC (F (rho (ar r))) (F (rho (ar r))) δ = true := by
  have N := nd Rr.1 hr.w
  have ka := ar_lt Rr.1 kr
  have da := hr.ar Rr.1
  have hμ := (lv hr Rr.1.ne_zero).lt
  have small {t} (ht : D t) (h : ¬ Lt t (can (lvl r))) : ¬ Lt t r := fun k => h (lt_transY ht.w hr.w D.can.w k hμ)
  have hB : ∀ {v}, D v → P v → wt v < k → inC v (ar r) r = true → ¬ Lt v (can (lvl r)) →
      (bv v <ₘ F (rho (ar r))) ∧ (up v (par v) ≠ .zero → wt (up v (par v)) < k ∧ inC (up v (par v)) (ar r) r = true ∧ ¬ Lt (up v (par v)) (can (lvl r))) := by
    intro v
    induction v using size_induction with
    | h v ih =>
    intro hv Pv kv hC h1
    have hp := ((Pv.node.inC _ _).1 hC).resolve_left (small hv h1)
    have key : up v (par v) = .zero ∨ (D (up v (par v)) ∧ P (up v (par v)) ∧ (up v (par v)).size < v.size ∧
        wt (up v (par v)) < k ∧ inC (up v (par v)) (ar r) r = true ∧ ¬ Lt (up v (par v)) (can (lvl r))) := by
      refine (uz_spec hv Pv.node).imp id fun ⟨g1, g2, g3, g4, g5⟩ => ?_
      refine ⟨g1, g2, g5, by have := wt_lt g5; omega, up_mem hv.par hr.w (par_inC hv Pv.node hr.w hC), fun h => ?_⟩
      have p := R.pos hr Rr
      obtain ⟨j, hj⟩ : ∃ j, lvl r = j + 1 := ⟨lvl r - 1, by omega⟩
      rw [hj] at h h1
      have h2 := lvl_lt_can g1 h
      have h3 := lvl_le D.can (et g1 g2).d (lt_of_le_of_ltY D.can.w hv.w (et g1 g2).d.w (le_of_not_ltY hv.w D.can.w h1) g4)
      rw [lvl_can, lvl_etg g1 g2] at h3; omega
    refine ⟨?_, fun h => (key.resolve_left h).2.2.2⟩
    rw [bv_eq Pv]
    refine MahloOCF.V.low rfl (H.wF da ka) rfl (H.wF (hv.ar Pv.node) (ar_lt Pv.node (by omega)))
      (H.oF (hv.ar Pv.node) da (ar_lt Pv.node (by omega)) ka hp.2.2.2) (H.wU hv Pv.node (by omega)) ?_
    obtain e | ⟨g1, g2, g3, g4, g5, g6⟩ := key
    · rw [e, bv_zero]; exact MahloOCF.zero_lt (by intro e; cases e)
    · exact (ih _ g3 g1 g2 g4 g5 g6).1
  rw [MahloOCF.V.inC_F (by intro e; cases e)]
  refine (pos (𝒯 := fun t => wt t < k ∧ inC t (ar r) r = true) (ℬ := fun v => wt v < k ∧ inC v (ar r) r = true ∧ ¬ Lt v (can (lvl r)))
    (by intro e; cases e) (fun ht h => H.w ht h.1) ?_ ?_ ?_ ?_ _).2 _ rfl da ⟨ka, N.Ca⟩
  · intro a b ⟨h1, h2⟩
    rw [inC_plus, Bool.and_eq_true] at h2
    exact ⟨⟨Nat.lt_trans (wt_lt (by simp only [Tm.size]; omega)) h1, h2.1⟩, ⟨Nat.lt_trans (wt_lt (by simp only [Tm.size]; omega)) h1, h2.2⟩⟩
  · intro c ⟨h1, h2⟩
    rw [inC_om] at h2
    exact ⟨Nat.lt_trans (wt_lt (by simp only [Tm.size]; omega)) h1, h2⟩
  · intro t ht hn ⟨h1, h2⟩
    by_cases h3 : Lt t (can (lvl r))
    · exact .inl (hδ ht hn h1 (R_coll hr Rr ht.w h2 h3))
    · have hp := ((hn.inC _ _).1 h2).resolve_left (small ht h3)
      refine .inr ⟨⟨Nat.lt_trans (wt_lt hn.size.2.2) h1, hp.2.2.1⟩, H.oF (ht.ar hn) da (ar_lt hn (by omega)) ka hp.2.2.2, fun hP => ?_⟩
      exact ⟨⟨Nat.lt_trans (wt_etg ht hP) h1, etg_mem ht hP (small ht h3) h2⟩, ⟨h1, h2, h3⟩, (hB ht hP h1 h2 h3).1⟩
  · intro v hv Pv ⟨h1, h2, h3⟩
    exact ⟨⟨Nat.lt_trans (wt_lt Pv.node.size.2.2) h1, (((Pv.node.inC _ _).1 h2).resolve_left (small hv h3)).2.2.1⟩, (hB hv Pv h1 h2 h3).2⟩

theorem posP (hx : D x) (Px : P x) (kx : wt x ≤ k) (hδ : ∀ {l}, D l → Node l → wt l < k → Lt l x → rho l <ₘ rho x) :
    MahloOCF.inC (bv x) (bv x) (rho x) = true := by
  -- `x` 自身か、`x` をまたぐ節点
  let V (v : Tm) : Prop := D v ∧ P v ∧ wt v ≤ k ∧ (v = x ∨ (Lt v x ∧ Lt x (etg v)))
  have Vle {v} (h : V v) : Le v x := h.2.2.2.elim .inl fun h => .inr h.1
  have Vlt {v} (h : V v) : bv v ≤ₘ bv x := by
    obtain ⟨h1, h2, h3, rfl | ⟨h4, h5⟩⟩ := h
    · exact .inl rfl
    · exact .inr (MahloOCF.transY (H.wB h1 (.inr h2) h3) (H.wcv hx Px.node kx) (H.wB hx (.inr Px) kx) (H.m1 _ (Nat.le_refl _) h1 h2 hx Px h3 kx h4 h5) (cv_lt Px))
  have cvx {v} (h : V v) : cv v <ₘ bv x := MahloOCF.lt_of_lt_of_leY (H.wcv h.1 h.2.1.node h.2.2.1) (H.wB h.1 (.inr h.2.1) h.2.2.1) (H.wB hx (.inr Px) kx) (cv_lt h.2.1) (Vlt h)
  have nlt {v t} (h : V v) (ht : D t) (h1 : ¬ Lt t x) : ¬ Lt t v := fun k => h1 (lt_of_lt_of_leY ht.w h.1.w hx.w k (Vle h))
  refine (pos (𝒯 := fun t => wt t < k ∧ ∃ v, V v ∧ inC t (ar v) v = true) (ℬ := fun w => wt w ≤ k ∧ (V w ∨ (¬ Lt w x ∧ ∃ v, V v ∧ inC w (ar v) v = true)))
    (by rw [bv_eq Px]; exact MahloOCF.succT_ne_zero _) (fun ht h => H.w ht h.1) ?_ ?_ ?_ ?_ _).1 _ rfl hx Px ⟨kx, .inl ⟨hx, Px, kx, .inl rfl⟩⟩
  · intro a b ⟨h1, v, hv, h2⟩
    rw [inC_plus, Bool.and_eq_true] at h2
    exact ⟨⟨Nat.lt_trans (wt_lt (by simp only [Tm.size]; omega)) h1, v, hv, h2.1⟩, ⟨Nat.lt_trans (wt_lt (by simp only [Tm.size]; omega)) h1, v, hv, h2.2⟩⟩
  · intro c ⟨h1, v, hv, h2⟩
    rw [inC_om] at h2
    exact ⟨Nat.lt_trans (wt_lt (by simp only [Tm.size]; omega)) h1, v, hv, h2⟩
  · intro t ht hn ⟨h1, v, hv, h2⟩
    by_cases h3 : Lt t x
    · exact .inl (hδ ht hn h1 h3)
    · have hp := ((hn.inC _ _).1 h2).resolve_left (nlt hv ht h3)
      have nv := hv.2.1.node
      have kv := hv.2.2.1
      have wFv := H.wF (hv.1.ar nv) (ar_lt nv kv)
      refine .inr ⟨⟨Nat.lt_trans (wt_lt hn.size.2.2) h1, v, hv, hp.2.2.1⟩, ?_, fun hP => ?_⟩
      · exact MahloOCF.transY (H.wF (ht.ar hn) (ar_lt hn (by omega))) wFv (H.wB hx (.inr Px) kx)
          (H.oF (ht.ar hn) (hv.1.ar nv) (ar_lt hn (by omega)) (ar_lt nv kv) hp.2.2.2)
          (MahloOCF.lt_of_le_of_ltY wFv (H.wcv hv.1 nv kv) (H.wB hx (.inr Px) kx) (le_ba rfl wFv (H.wU hv.1 nv kv)) (cvx hv))
      · refine ⟨⟨Nat.lt_trans (wt_etg ht hP) h1, v, hv, etg_mem ht hP (nlt hv ht h3) h2⟩, ⟨by omega, .inr ⟨h3, v, hv, h2⟩⟩, ?_⟩
        exact MahloOCF.transY (H.wB ht (.inr hP) (by omega)) (H.wcv hv.1 nv kv) (H.wB hx (.inr Px) kx) (H.bc hv.1 hv.2.1 kv ht hP (by omega) h2 (nlt hv ht h3)) (cvx hv)
  · intro w hw Pw ⟨h1, h2⟩
    have ka := ar_lt Pw.node h1
    obtain h2 | ⟨h2, v, hv, h3⟩ := h2
    · refine ⟨⟨ka, w, h2, (nd Pw.node hw.w).Ca⟩, fun h0 => ?_⟩
      obtain ⟨g1, g2, g3, g4, g5⟩ := (uz_spec hw Pw.node).resolve_left h0
      have := wt_lt g5
      refine ⟨by omega, .inl ⟨g1, g2, by omega, .inr ⟨lt_of_lt_of_leY g1.w hw.w hx.w g3 (Vle h2), ?_⟩⟩⟩
      obtain ⟨_, _, _, rfl | ⟨_, h4⟩⟩ := h2
      · exact g4
      · exact lt_of_lt_of_leY hx.w (et hw Pw).d.w (et g1 g2).d.w h4 (lam_le g1 g2 hw Pw g3 g4)
    · refine ⟨⟨ka, v, hv, (((Pw.node.inC _ _).1 h3).resolve_left (nlt hv hw h2)).2.2.1⟩, fun h0 => ?_⟩
      obtain ⟨g1, g2, g3, g4, g5⟩ := (uz_spec hw Pw.node).resolve_left h0
      have := wt_lt g5
      refine ⟨by omega, ?_⟩
      by_cases h4 : Lt (up w (par w)) x
      · exact .inl ⟨g1, g2, by omega, .inr ⟨h4, lt_of_le_of_ltY hx.w hw.w (et g1 g2).d.w (le_of_not_ltY hw.w hx.w h2) g4⟩⟩
      · exact .inr ⟨h4, v, hv, up_mem hw.par hv.1.w (par_inC hw Pw.node hv.1.w h3)⟩

theorem neg {j : Nat} (hj : j ≤ k) (hg : D g) (kg : wt g < k) (hw : Le w0 g) (wz : WNF z) {δ : Mt}
    (hz : ∀ {l}, D l → Node l → wt l < j → (rho l <ₘ δ) → Lt l z) :
    ∀ {t}, D t → wt t < j → MahloOCF.inC (rho t) (F (rho g)) δ = true → inC t g z = true := by
  have hG : F (rho g) ≠ .zero := by intro e; cases e
  intro t
  generalize hm : wt t = m
  induction m using Nat.strongRecOn generalizing t with
  | ind m ih =>
  subst hm
  intro ht kj hC
  have kt := Nat.lt_of_lt_of_le kj hj
  have arg {t} (ht : D t) (kt : wt t < k) (h : F (rho t) <ₘ F (rho g)) : Lt t g :=
    H.o' ht hg kt kg ((MahloOCF.V.F_lt_iff (H.w ht kt) (H.w hg kg)).1 h)
  have node (hn : Node t) : inC t g z = true := by
    have kar := ar_lt hn (Nat.le_of_lt kt)
    have dar := ht.ar hn
    have ihar := ih _ (wt_lt hn.size.2.2) rfl dar (Nat.lt_trans (wt_lt hn.size.2.2) kj)
    obtain hP | hR | ⟨j, e, e2⟩ := node_cases ht hn
    · rw [rho_P ht hP] at hC
      obtain h | ⟨h1, h2, h3⟩ := MahloOCF.inC_psi_iff.1 hC
      · rw [← rho_P ht hP] at h
        exact (hn.inC _ _).2 (.inl (hz ht hn kj h))
      · have wFa := H.wF dar kar
        have h4 := le_ba rfl wFa (H.wU ht hn (by omega))
        have h5 := MahloOCF.lt_of_le_of_ltY wFa (H.wcv ht hn (by omega)) (H.wB ht (.inr hP) (by omega)) h4 (cv_lt hP)
        have h6 := arg dar kar (MahloOCF.transY wFa (H.wB ht (.inr hP) (by omega)) (H.wF hg kg) h5 h3)
        rw [bv_eq hP, MahloOCF.V.inC_succT hG] at h2
        have h7 := ihar ((MahloOCF.V.inC_F hG).symm.trans (MahloOCF.V.inC_ba_r h2))
        have h8 := ih _ (wt_etg ht hP) rfl (et ht hP).d (Nat.lt_trans (wt_etg ht hP) kj) h1
        have parts : inC (tg t) g z = true → inC t g z = true := fun h => (hn.inC _ _).2 (.inr ⟨h, by rw [hP.ix]; exact inC_zero _ _, h7, h6⟩)
        obtain ⟨e, _⟩ | ⟨e, _⟩ := etg_spec ht hP
        · exact parts (e ▸ h8)
        · rw [e] at h8
          obtain h9 | h9 := inC_psi_iff.1 h8
          · exact (hn.inC _ _).2 (.inl (lt_transY ht.w (et ht hP).d.w wz (et ht hP).lt (e ▸ h9)))
          · exact parts h9.1
    · rw [rho_R ht hn hR.2] at hC
      obtain h | ⟨h1, h2⟩ := MahloOCF.inC_xi_iff.1 hC
      · rw [← rho_R ht hn hR.2] at h
        exact (hn.inC _ _).2 (.inl (hz ht hn kj h))
      · exact R_in ht hR hg.w (ihar ((MahloOCF.V.inC_F hG).symm.trans h1)) (arg dar kar h2)
    · rw [e]; exact A_in hw hg.w
  cases t with
  | zero => exact inC_zero _ _
  | one => exact inC_one _ _
  | K n => exact inC_K _ _ _
  | plus a b =>
    rw [rho, MahloOCF.inC_plus, Bool.and_eq_true] at hC
    have h1 : wt a < wt (.plus a b) := wt_lt (by simp only [Tm.size]; omega)
    have h2 : wt b < wt (.plus a b) := wt_lt (by simp only [Tm.size]; omega)
    rw [inC_plus, ih _ h1 rfl ht.plus.1 (by omega) hC.1, ih _ h2 rfl ht.plus.2 (by omega) hC.2]; rfl
  | Om c =>
    have h1 : wt c < wt (.Om c) := wt_lt (by simp only [Tm.size]; omega)
    rw [rho, MahloOCF.inC_om, MahloOCF.V.inC_tau hG (H.w ht.om (by omega))] at hC
    rw [inC_om]; exact ih _ h1 rfl ht.om (by omega) hC
  | Xi n a => exact node (.inl ⟨_, _, rfl⟩)
  | Psi ξ π a => exact node (.psi _ _ _)

end IH
end CompactOCF.Bk
