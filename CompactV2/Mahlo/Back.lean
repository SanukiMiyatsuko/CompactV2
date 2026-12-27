import CompactV2.Mahlo.Pos

/-! # 逆向きの写像は標準形と順序を保つ -/

namespace CompactOCF.Bk

open Tm W
open FS (par predT succT_predT om_nfix lt_om_fix wnf_omOf)

local notation "Mt" => MahloOCF.Tm
local notation "Mw" => MahloOCF.WNF
local notation a " <ₘ " b => MahloOCF.Lt a b
local notation a " ≤ₘ " b => MahloOCF.Le a b
open MahloOCF.V (ba F tau)

variable {a b c d f g h l r t u v w x y z : Tm} {i j k n : Nat}

theorem prin_or (h : t ≠ .zero) : isPrincipal t = true ∨ ∃ a b, t = .plus a b := by
  cases t <;> first | exact .inl rfl | exact (h rfl).elim | exact .inr ⟨_, _, rfl⟩

/-- 添字 `0` の節点の二つの形 -/
theorem P_cases (h : D w) (hP : P w) : (∃ c a, w = .Psi .zero (.Om c) a ∧ etg w = .Om c ∧ D c ∧ isSucc c = true) ∨
    (IsOF w ∧ R (etg w)) := by
  have T := et h hP
  obtain ⟨c, e⟩ | hR := T.reg
  · refine .inl ?_
    obtain ⟨π, a, rfl⟩ := hP
    have e1 : π = .Om c := by
      rw [etg] at e; split at e
      · exact e
      · cases e
    subst e1
    exact ⟨c, a, rfl, e, (e ▸ T.d).om, h.w.psiOm.2.2.1⟩
  · refine .inr ⟨FS.node_OF hP.node h.w fun c e => ?_, hR⟩
    rw [etg_om hP e, e] at hR; exact not_node_om hR.1

theorem R.of (h : D r) (hr : R r) : IsOF r := FS.node_OF hr.1 h.w fun c e => by
  have := R_le h hr
  rw [e] at this
  obtain (⟨j, h3, _⟩ | ⟨k, h3, _⟩) | rfl := R_tg h hr
  · rw [e] at h3; cases j <;> cases h3
  · rw [e] at h3; cases h3
  · cases e

theorem rho_R_of (h : D r) (hr : R r) : MahloOCF.IsOF (rho r) := by rw [rho_R h hr.1 hr.2]; exact .inl ⟨_, _, rfl⟩
theorem rho_P_of (h : D w) (hP : P w) (hr : R (etg w)) : MahloOCF.IsOF (rho w) := by
  rw [rho_P h hP, rho_R (et h hP).d hr.1 hr.2]; exact .inr ⟨_, _, _, rfl⟩

theorem fixed_rho (h : D c) : MahloOCF.omegaFixed (rho c) = omegaFixed c := by
  have node (hn : Node c) (ho : ∀ c', tg c ≠ .Om c') : MahloOCF.omegaFixed (rho c) = omegaFixed c := by
    rw [(FS.node_OF hn h.w ho).fixed]
    obtain hP | hR | ⟨j, e, _⟩ := node_cases h hn
    · obtain ⟨c', a, rfl, _⟩ | ⟨_, h2⟩ := P_cases h hP
      · exact (ho _ rfl).elim
      · exact (rho_P_of h hP h2).fixed
    · exact (rho_R_of h hR).fixed
    · rw [rho_A h hn (e ▸ ix_can)]; rfl
  cases c with
  | zero => rw [rho]; rfl
  | one => rw [rho]; rfl
  | K n => exact h.o.elim
  | plus a b => rw [rho]; rfl
  | Om c => rw [rho]; rfl
  | Xi n a => exact node (.inl ⟨_, _, rfl⟩) fun _ e => by cases e
  | Psi ξ π a =>
    by_cases ho : isOm π = true
    · obtain ⟨c', rfl⟩ : ∃ c', π = .Om c' := by cases π <;> first | exact ⟨_, rfl⟩ | cases ho
      obtain rfl := h.w.psiOm.2.2.2.2.2
      rw [rho_P h ⟨_, _, rfl⟩, show etg (.Psi .zero (.Om c') a) = .Om c' from rfl, rho]; rfl
    · exact node (.psi _ _ _) fun c' e => ho (by rw [show π = .Om c' from e]; rfl)

namespace IH

variable (H : IH k)
include H

theorem lev (ht : D t) (h : wt t ≤ k) : MahloOCF.lev (rho t) = lvl t := lev_rho (k := k) H.w ht h

/-- 添字 `0` の節点以外の値は標準形 -/
theorem wnp (ht : D t) (h : wt t ≤ k) (hP : ¬ P t) : Mw (rho t) := by
  have node (hn : Node t) : Mw (rho t) := by
    obtain h1 | hR | ⟨j, e, e2⟩ := node_cases ht hn
    · exact (hP h1).elim
    · have p := hR.pos ht
      rw [rho_R ht hn hR.2]
      refine MahloOCF.V.wnf_xi p (H.wF (ht.ar hn) (ar_lt hn h)) (H.posR ht hR h fun {l} hl nl kl h1 => ?_)
      exact (MahloOCF.lt_M_iffY (H.w hl kl) p).2 (by rw [H.lev hl (by omega)]; exact lvl_le hl ht h1)
    · rw [rho_A ht hn (e ▸ ix_can)]; exact .M' (by omega)
  cases t with
  | zero => rw [rho]; exact .zero
  | one => rw [rho]; exact .one
  | K n => exact ht.o.elim
  | plus a b =>
    have ka : wt a < k := Nat.lt_of_lt_of_le (wt_lt (by simp only [Tm.size]; omega)) h
    have kb : wt b < k := Nat.lt_of_lt_of_le (wt_lt (by simp only [Tm.size]; omega)) h
    have ⟨wa, wb, hp, b0⟩ := ht.w.plus
    rw [rho]
    refine MahloOCF.V.mk_plus (H.w ht.plus.1 ka) (H.w ht.plus.2 kb) (rho_prin ht.o.1 hp) (rho_ne ht.o.2 b0) ?_
    have key {x} (hx : D x) (kx : wt x < k) (h : Le x a) : rho x ≤ₘ rho a := h.imp (congrArg rho) (H.o hx ht.plus.1 kx ka)
    obtain pb | ⟨b1, b2, rfl⟩ := prin_or b0
    · rw [MahloOCF.V.hd_prin (rho_prin ht.o.2 pb)]
      exact key ht.plus.2 kb (le_of_ne_gtY wb wa (ht.w.plus_head (summands_principal pb)))
    · rw [show rho (.plus b1 b2) = .plus (rho b1) (rho b2) by rw [rho]]
      exact key ht.plus.2.plus.1 (Nat.lt_trans (wt_lt (by simp only [Tm.size]; omega)) kb) (le_of_ne_gtY wb.plus.1 wa (ht.w.plus_head rfl))
  | Om c =>
    have kc : wt c < k := Nat.lt_of_lt_of_le (wt_lt (by simp only [Tm.size]; omega)) h
    have wc := H.w ht.om kc
    rw [rho]
    exact MahloOCF.V.wnf_om (MahloOCF.V.wnf_tau wc) (by rw [MahloOCF.V.fixed_tau wc, fixed_rho ht.om, om_nfix ht.w])
  | Xi n a => exact node (.inl ⟨_, _, rfl⟩)
  | Psi ξ π a => exact node (.psi _ _ _)

end IH

/-! ### 後者 -/

theorem rho_one : rho .one = MahloOCF.one := by rw [rho]
theorem rho_plus : rho (.plus a b) = .plus (rho a) (rho b) := by rw [rho]

theorem rho_succT : ∀ {c}, Ok c → rho (succT c) = MahloOCF.succT (rho c)
  | .zero, _ => by rw [succT, rho_one, rho]; rfl
  | .plus a b, h => by rw [succT, rho, rho_succT h.2, rho]; rfl
  | .one, h | .Om c, h | .Xi n a, h | .Psi ξ π a, h => by
    rw [MahloOCF.V.succT_prin (rho_prin h rfl), ← rho_one]; exact rho_plus
  | .K n, h => h.elim

theorem ok_succT : ∀ {c}, Ok (succT c) → Ok c
  | .zero, _ => trivial
  | .plus _ _, h => ⟨h.1, ok_succT h.2⟩
  | .one, h | .K _, h | .Om _, h | .Xi _ _, h | .Psi _ _ _, h => h.1

theorem size_succT : ∀ c : Tm, c.size ≤ (succT c).size
  | .zero => Nat.le_refl _
  | .plus a b => by have := size_succT b; simp only [succT, Tm.size]; omega
  | .one | .K _ | .Om _ | .Xi _ _ | .Psi _ _ _ => by simp only [succT, Tm.size]; omega

/-- 後者 `c + 1` の `tau (rho ·)` -/
theorem tau_succ (h : D c) (hs : isSucc c = true) : (c = .one ∧ tau (rho c) = .zero) ∨
    ∃ c0, D c0 ∧ c0 ≠ .zero ∧ c = succT c0 ∧ c0.size ≤ c.size ∧ tau (rho c) = MahloOCF.succT (tau (rho c0)) := by
  have ⟨h1, h2, _⟩ := succT_predT h.w hs
  have h3 : Ok (predT c) := ok_succT (h1.symm ▸ h.o)
  by_cases h0 : predT c = .zero
  · rw [h0] at h1
    refine .inl ⟨h1.symm, ?_⟩
    rw [← h1, show rho (succT .zero) = MahloOCF.one by rw [succT, rho]]; exact MahloOCF.V.tau_one
  · refine .inr ⟨predT c, ⟨h2, h3⟩, h0, h1.symm, by have := size_succT (predT c); rw [h1] at this; exact this, ?_⟩
    rw [← MahloOCF.V.succT_tau (rho_ne h3 h0), ← rho_succT h3, h1]

theorem tgt_rho (h : D w) (hP : P w) : MahloOCF.IsTgt (rho (etg w)) := by
  obtain ⟨c, a, _, e, hc, hs⟩ | ⟨_, hR⟩ := P_cases h hP
  · rw [e, rho]
    obtain ⟨_, e⟩ | ⟨c0, _, _, _, _, e⟩ := tau_succ hc hs
    · rw [e]; exact .inl rfl
    · rw [e]; exact .inr (.inl ⟨_, rfl, MahloOCF.isSucc_succT _⟩)
  · rw [rho_R (et h hP).d hR.1 hR.2]; exact .inr (.inr ⟨_, _, rfl⟩)

namespace IH

variable (H : IH k)
include H

/-- `neg` の、段が有限の場合もまとめた形 -/
theorem noNeg (hx : D x) (hg : D g) (ht : D t) (kt : wt t < wt y) (kg : wt g < k) (htg : Le t g) (wx : Mw (rho x))
    (O : ∀ {l}, D l → Node l → wt l < wt y → Lt x l → rho x <ₘ rho l) (ky : wt y ≤ k)
    (h : MahloOCF.inC (F (rho t)) (F (rho g)) (rho x) = true) : inC t g x = true := by
  by_cases h2 : Lt g w0
  · obtain rfl | ⟨m, rfl⟩ := fin_of_lt ht.w (lt_of_le_of_ltY ht.w hg.w .w0 htg h2)
    · exact inC_zero _ _
    · exact inC_ones _ _ _
  · have h1 := le_of_not_ltY hg.w .w0 h2
    refine H.neg ky hg kg h1 hx.w (fun {l} hl nl kl h2 => ?_) ht kt ((MahloOCF.V.inC_F (by intro e; cases e)).symm.trans h)
    refine (triY hl.w hx.w).resolve_right fun h3 => ?_
    obtain rfl | h3 := h3
    · exact MahloOCF.Lt.irrefl _ h2
    · exact MahloOCF.Lt.asymmY wx (H.w hl (by omega)) (O hl nl kl h3) h2

/-- 和でない二つの項の場合 -/
theorem ordP (hx : D x) (hy : D y) (kx : wt x ≤ k) (ky : wt y ≤ k) (wx : Mw (rho x)) (px : isPrincipal x = true) (py : isPrincipal y = true)
    (hl : lvl x = lvl y) (O : ∀ {a b}, D a → D b → wt a ≤ wt x → wt b ≤ wt y → wt a + wt b < wt x + wt y → Lt a b → rho a <ₘ rho b)
    (h : Lt x y) : rho x <ₘ rho y := by
  have pX := rho_prin hx.o px
  have pY := rho_prin hy.o py
  have lX := H.lev hx kx
  have lY := H.lev hy ky
  have x0 : x ≠ .zero := by rintro rfl; cases px
  have y0 : y ≠ .zero := by rintro rfl; cases py
  have nl := (lv hy y0).pos
  -- `y` が `P` のとき
  have wT {w} (hw : D w) (hP : P w) (kw : wt w ≤ k) : Mw (rho (etg w)) := H.w (et hw hP).d (Nat.lt_of_lt_of_le (wt_etg hw hP) kw)
  have lT {w} (hw : D w) (hP : P w) (kw : wt w ≤ k) : MahloOCF.lev (rho (etg w)) = lvl w := by
    rw [H.lev (et hw hP).d (Nat.le_of_lt (Nat.lt_of_lt_of_le (wt_etg hw hP) kw)), lvl_etg hw hP]
  -- `R` の引数が `y` の値の `C` に入る
  have base {r} (hr : D r) (Rr : R r) (kr : wt r ≤ wt x) (hry : Le r y) :
      MahloOCF.inC (F (rho (ar r))) (F (rho (ar r))) (rho y) = true :=
    (H.mono (Nat.le_trans kr kx)).posR hr Rr (Nat.le_refl _) fun {l} hl _ kl h1 =>
      O hl hy (by omega) (Nat.le_refl _) (by omega) (lt_of_lt_of_leY hl.w hr.w hy.w h1 hry)
  have O1 {b} (hb : D b) (k1 : wt b < wt y) (h : Lt x b) : rho x <ₘ rho b := O hx hb (Nat.le_refl _) (Nat.le_of_lt k1) (by omega) h
  have O2 {a} (ha : D a) (k1 : wt a < wt x) (h : Lt a y) : rho a <ₘ rho y := O ha hy (Nat.le_of_lt k1) (Nat.le_refl _) (by omega) h
  have node (nx : Node x) (ny : Node y) : rho x <ₘ rho y := by
    obtain hP | hR | ⟨j, e, e2⟩ := node_cases hx nx
    · -- `x` が `P`
      have Tx := et hx hP
      obtain hP' | hR' | ⟨j, e, e2⟩ := node_cases hy ny
      · have Ty := et hy hP'
        have hlT := (lT hx hP kx).trans (hl.trans (lT hy hP' ky).symm)
        have kTx := Nat.lt_of_lt_of_le (wt_etg hx hP) kx
        have kTy := Nat.lt_of_lt_of_le (wt_etg hy hP') ky
        obtain h1 | h1 | h1 := triY Tx.d.w Ty.d.w
        · have hT := H.o Tx.d Ty.d kTx kTy h1
          have goal (hb : MahloOCF.baseOf (rho (etg x)) (rho y) = true) : rho x <ₘ rho y := by
            rw [rho_P hy hP'] at hb
            rw [rho_P hx hP, rho_P hy hP']
            exact (MahloOCF.lt_psi_psi_ltT hlT (fun e => MahloOCF.Lt.irrefl _ (e ▸ hT)) (MahloOCF.Lt.asymmY (wT hx hP kx) (wT hy hP' ky) hT)).2 hb
          refine goal ?_
          obtain ⟨c, a, e, e1, hc, hs⟩ | ⟨_, hR⟩ := P_cases hx hP
          · have e2 : rho (.Om c) = .Om (tau (rho c)) := by rw [rho]
            rw [e1, e2]
            obtain ⟨_, e3⟩ | ⟨c0, h2, h3, h4, h5, e3⟩ := tau_succ hc hs
            · rw [e3]; exact (MahloOCF.baseOf_om_zero _).2 (rho_ne hy.o y0)
            · have k0 : wt (.Om c0) < wt x := wt_lt (by rw [e]; simp only [Tm.size]; have := a.size_pos; omega)
              have k0' : wt c0 < wt x := Nat.lt_trans (wt_lt (by simp only [Tm.size]; omega)) k0
              have wc0 := H.w h2 (Nat.lt_of_lt_of_le k0' kx)
              have hcc : Lt c0 c := h4 ▸ lt_succT c0
              have wx' : WNF (.Psi .zero (.Om c) a) := e ▸ hx.w
              rw [e3, MahloOCF.baseOf_om_succ (MahloOCF.isSucc_succT _), MahloOCF.V.predT_succT (MahloOCF.V.wnf_tau wc0), MahloOCF.omOf,
                MahloOCF.V.fixed_tau wc0, fixed_rho h2]
              split <;> rename_i hf
              · rw [MahloOCF.V.tau_id fun e => ?_]
                · exact O2 h2 k0' (lt_transY h2.w hx.w hy.w (e ▸ (FS.lt_fix_psi h2.w hf wx').2 hcc) h)
                · have h6 := fixed_rho h2
                  rw [hf] at h6
                  rw [MahloOCF.V.hd_prin (MahloOCF.fixed_principal h6)] at e
                  rw [e] at h6; cases h6
              · have h6 : D (.Om c0) := ⟨FS.wnf_om h2.w h3 (Bool.eq_false_iff.2 hf), h2.o⟩
                have h7 := O2 h6 k0 (lt_transY h6.w hx.w hy.w (e ▸ (lt_om_psiY wx').2 hcc) h)
                rw [rho] at h7; exact h7
          · have hry : Le (etg x) y := le_of_not_ltY hy.w Tx.d.w fun k => not_lt_of_leY Ty.d.w Tx.d.w (lam_le hx hP hy hP' h k) h1
            rw [rho_R Tx.d hR.1 hR.2]
            refine (MahloOCF.baseOf_xi_iff _ _ _).2 ⟨?_, base Tx.d hR (Nat.le_of_lt (wt_etg hx hP)) hry⟩
            rw [rho_P hy hP', lvl_etg hx hP]
            exact MahloOCF.V.kTerm_lt_psi ((lT hy hP' ky).trans hl.symm) (by omega)
        · rw [rho_P hx hP, rho_P hy hP', h1]
          exact MahloOCF.lt_psi_psi_same.2 (MahloOCF.transY (H.wB hx (.inr hP) kx) (H.wcv hy ny ky) (H.wB hy (.inr hP') ky)
            (H.m1 _ (Nat.le_refl _) hx hP hy hP' kx ky h (h1 ▸ Ty.lt)) (cv_lt hP'))
        · have hT := H.o Ty.d Tx.d kTy kTx h1
          have h2 := O1 Ty.d (wt_etg hy hP') (lt_transY hx.w hy.w Ty.d.w h Ty.lt)
          rw [rho_P hx hP] at wx h2
          rw [rho_P hx hP, rho_P hy hP']
          exact (MahloOCF.lt_psi_psi_gtT hlT (fun e => MahloOCF.Lt.irrefl _ (e ▸ hT)) hT).2
            (MahloOCF.not_base_of_lt_tgtY wx (wT hy hP' ky) (tgt_rho hy hP') hlT hT h2)
      · have wy := H.wnp hy ky hR'.not_P
        have wa := H.w (hy.ar ny) (ar_lt ny ky)
        by_cases h1 : Lt y (etg x)
        · rw [rho_P hx hP, rho_R hy ny hR'.2]
          refine (MahloOCF.lt_psi_xiY ((lT hx hP kx).trans hl)).2 (.inr (Bool.eq_false_iff.2 fun hb => ?_))
          rw [← rho_P hx hP] at hb
          have hC := ((MahloOCF.baseOf_xi_iff _ _ _).1 hb).2
          have h2 := not_mem_of_lt hx hP hy hR' h h1 hl
          rw [(H.noNeg hx (hy.ar ny) (hy.ar ny) (wt_lt ny.size.2.2) (ar_lt ny ky) (.inl rfl) wx (fun hl' nl' kl' h3 => O hx hl' (Nat.le_refl _) (Nat.le_of_lt kl') (by omega) h3) ky) hC] at h2
          cases h2
        · have h1 := le_of_not_ltY hy.w Tx.d.w h1
          have h2 : rho (etg x) ≤ₘ rho y := h1.imp (congrArg rho) (O2 Tx.d (wt_etg hx hP))
          rw [rho_R hy ny hR'.2] at h2
          rw [rho_P hx hP, rho_R hy ny hR'.2]
          exact (MahloOCF.lt_psi_xiY ((lT hx hP kx).trans hl)).2 (.inl (MahloOCF.ne_gt_of_le h2))
      · subst e; have := lvl_lt_can hx h; omega
    · -- `x` が `R`
      obtain hP' | hR' | ⟨j, e, e2⟩ := node_cases hy ny
      · have Ty := et hy hP'
        have h1 := O1 Ty.d (wt_etg hy hP') (lt_transY hx.w hy.w Ty.d.w h Ty.lt)
        have h2 := base hx hR (Nat.le_refl _) (.inr h)
        rw [rho_P hy hP'] at h2
        rw [rho_R hx nx hR.2] at h1 wx
        rw [rho_R hx nx hR.2, rho_P hy hP']
        refine (MahloOCF.lt_xi_psi_iff ((lT hy hP' ky).trans hl.symm)).2 ⟨?_, (MahloOCF.baseOf_xi_iff _ _ _).2 ⟨?_, h2⟩⟩
        · rw [MahloOCF.swapY wx (wT hy hP' ky), show MahloOCF.cmp _ _ = .lt from h1]; rfl
        · exact MahloOCF.V.kTerm_lt_psi ((lT hy hP' ky).trans hl.symm) (by omega)
      · have wy := H.wnp hy ky hR'.not_P
        have kax := ar_lt nx kx
        have kay := ar_lt ny ky
        have dax := hx.ar nx
        have day := hy.ar ny
        have h2 := base hx hR (Nat.le_refl _) (.inr h)
        have ey := rho_R hy ny hR'.2
        rw [← hl] at ey
        obtain h1 | h1 | h1 := triY dax.w day.w
        · have h3 := H.oF dax day kax kay h1
          rw [rho_R hx nx hR.2, ey]
          refine (MahloOCF.lt_xi_xi0 fun e => MahloOCF.Lt.irrefl _ (e ▸ h3)).2 (.inl ⟨h3, ?_⟩)
          rw [← ey]
          exact MahloOCF.V.inC_up (H.wF dax kax) (H.wF dax kax) (H.wF day kay) wy wy (.inr h3) (.inl rfl) h2
        · exact absurd h (R_inj hx hy hR hR' hl h1 ▸ Lt.irrefl _)
        · have h3 := H.oF day dax kay kax h1
          rw [rho_R hx nx hR.2, ey]
          refine (MahloOCF.lt_xi_xi0 fun e => MahloOCF.Lt.irrefl _ (e ▸ h3)).2 (.inr ⟨h3, Bool.eq_false_iff.2 fun hC => ?_⟩)
          rw [← rho_R hx nx hR.2] at hC
          have h4 := H.noNeg hx dax day (wt_lt ny.size.2.2) kax (.inr h1) wx (fun hl' nl' kl' h3 => O hx hl' (Nat.le_refl _) (Nat.le_of_lt kl') (by omega) h3) ky hC
          exact Lt.asymmY hx.w hy.w h (R_coll hx hR hy.w (R_in hy hR' dax.w h4 h1) (hl ▸ (lv hy y0).lt))
      · subst e; have := lvl_lt_can hx h; omega
    · -- `x` が `can`
      rw [rho_A hx nx (e ▸ ix_can)]
      by_cases hP' : P y
      · rw [rho_P hy hP']; exact MahloOCF.V.lt_M_psi (by rw [lT hy hP' ky]; omega)
      · obtain h1 | hR' | ⟨j', e', e2'⟩ := node_cases hy ny
        · exact (hP' h1).elim
        · have wy := H.wnp hy ky hP'
          rw [rho_R hy ny hR'.2] at wy lY ⊢
          exact MahloOCF.bot_ltY rfl (by rw [lY]; simp only [MahloOCF.lev]; omega) rfl rfl wy
        · subst e'; have := lvl_lt_can hx h; omega
  have shp {t} (ht : D t) (p : isPrincipal t = true) : t = .one ∨ (∃ c, t = .Om c) ∨ Node t := by
    cases t with
    | zero | plus => cases p
    | one => exact .inl rfl
    | K n => exact ht.o.elim
    | Om c => exact .inr (.inl ⟨c, rfl⟩)
    | Xi n a => exact .inr (.inr (.inl ⟨_, _, rfl⟩))
    | Psi ξ π a => exact .inr (.inr (.psi _ _ _))
  obtain rfl | ⟨c, rfl⟩ | nx := shp hx px
  · -- `x = 1`
    have hy1 : y ≠ .one := by rintro rfl; exact Lt.irrefl _ h
    by_cases hP : P y
    · rw [rho_one, rho_P hy hP]
      by_cases h1 : rho (etg y) = .Om .zero
      · rw [h1]; exact MahloOCF.lt_psi_psi_same.2 (MahloOCF.zero_lt (by rw [bv_eq hP]; exact MahloOCF.succT_ne_zero _))
      · refine (MahloOCF.lt_psi_psi_ltT (show MahloOCF.lev (.Om .zero) = _ from ((lT hy hP ky).trans hl.symm).symm) (fun e => h1 e.symm) fun h2 => ?_).2
          ((MahloOCF.baseOf_om_zero _).2 (by intro e; cases e))
        have wT' := wT hy hP ky
        obtain h3 | ⟨c, h3, _⟩ | ⟨n, p, h3⟩ := tgt_rho hy hP
        · exact h1 h3
        · rw [h3] at h2; exact MahloOCF.not_lt_zero _ (MahloOCF.lt_om_iffG.1 h2)
        · rw [h3] at h2 wT'; exact MahloOCF.not_lt_zero _ ((MahloOCF.lt_OF_omY (.inl ⟨_, _, rfl⟩) wT' .zero).1 h2)
    · rw [rho_one]
      refine (MahloOCF.one_leY (H.wnp hy ky hP) (rho_ne hy.o y0)).resolve_left fun e => ?_
      obtain h1 | ⟨c, rfl⟩ | ny := shp hy py
      · exact hy1 h1
      · rw [rho] at e; cases e
      · obtain h1 | hR | ⟨j, e1, _⟩ := node_cases hy ny
        · exact hP h1
        · rw [rho_R hy ny hR.2] at e; cases e
        · rw [rho_A hy ny (e1 ▸ ix_can)] at e; cases e
  · -- `x = Ω_c`
    have kc : wt c < wt (.Om c) := wt_lt (by simp only [Tm.size]; omega)
    have dc := hx.om
    have wc := H.w dc (Nat.lt_of_lt_of_le kc kx)
    have c0 := rho_ne dc.o hx.w.om.2.1
    have ex : rho (.Om c) = .Om (tau (rho c)) := by rw [rho]
    have ofc (h1 : IsOF y) (h2 : MahloOCF.IsOF (rho y)) : rho (.Om c) <ₘ rho y := by
      have h3 := O2 dc kc ((lt_om_OFG h1).1 h)
      rw [ex] at lX ⊢
      exact MahloOCF.V.lt_om_OF h2 (lX.trans (hl.trans lY.symm)) (MahloOCF.V.tau_lt_prin wc c0 pY h3)
    obtain rfl | ⟨d, rfl⟩ | ny := shp hy py
    · exact (x0 (lt_oneY hx.w h)).elim
    · have kd : wt d < wt (.Om d) := wt_lt (by simp only [Tm.size]; omega)
      have wd := H.w hy.om (Nat.lt_of_lt_of_le kd ky)
      rw [ex, rho]
      exact MahloOCF.lt_om_iffG.2 (MahloOCF.V.tau_lt wc wd c0 (O dc hy.om (Nat.le_of_lt kc) (Nat.le_of_lt kd) (by omega) ((lt_om_iffY dc.w hy.om.w).1 h)))
    · obtain hP | hR | ⟨j, e1, _⟩ := node_cases hy ny
      · obtain ⟨d, a, rfl, e1, hd, hs⟩ | ⟨h1, h2⟩ := P_cases hy hP
        · have kd : wt d < wt (.Psi .zero (.Om d) a) := wt_lt (by simp only [Tm.size]; omega)
          have wd := H.w hd (Nat.lt_of_lt_of_le kd ky)
          rw [ex, rho_P hy hP, e1, rho]
          exact MahloOCF.lt_om_psiOmG.2 (MahloOCF.V.tau_lt wc wd c0 (O dc hd (Nat.le_of_lt kc) (Nat.le_of_lt kd) (by omega) ((lt_om_psiY hy.w).1 h)))
        · exact ofc h1 (rho_P_of hy hP h2)
      · exact ofc (hR.of hy) (rho_R_of hy hR)
      · subst e1; have := lvl_lt_can hx h; omega
  · -- `x` が節点
    obtain rfl | ⟨d, rfl⟩ | ny := shp hy py
    · exact (x0 (lt_oneY hx.w h)).elim
    · have kd : wt d < wt (.Om d) := wt_lt (by simp only [Tm.size]; omega)
      have dd := hy.om
      have wd := H.w dd (Nat.lt_of_lt_of_le kd ky)
      have ey : rho (.Om d) = .Om (tau (rho d)) := by rw [rho]
      have ofc (h1 : IsOF x) (h2 : MahloOCF.IsOF (rho x)) : rho x <ₘ rho (.Om d) := by
        rw [ey]
        exact (MahloOCF.lt_OF_omY h2 wx (MahloOCF.V.wnf_tau wd)).2 (MahloOCF.V.lt_tau_OF h2 wx wd (O1 dd kd ((lt_OF_omG h1 hx.w dd.w).1 h)))
      obtain hP | hR | ⟨j, e1, _⟩ := node_cases hx nx
      · obtain ⟨c, a, rfl, e1, hc, hs⟩ | ⟨h1, h2⟩ := P_cases hx hP
        · have kc : wt c < wt (.Psi .zero (.Om c) a) := wt_lt (by simp only [Tm.size]; omega)
          have wc := H.w hc (Nat.lt_of_lt_of_le kc kx)
          have h3 : rho c ≤ₘ rho d := ((lt_psi_omY hx.w dd.w).1 h).imp (congrArg rho) (O hc dd (Nat.le_of_lt kc) (Nat.le_of_lt kd) (by omega))
          have e2 : rho (.Om c) = .Om (tau (rho c)) := by rw [rho]
          rw [rho_P hx hP, e1, e2] at wx ⊢
          rw [ey]
          exact (MahloOCF.lt_psiOm_omY wx (MahloOCF.V.wnf_tau wd)).2 (MahloOCF.V.tau_le wc wd (rho_ne hc.o (et hx hP |>.d |> fun h => by rw [e1] at h; exact h.w.om.2.1)) h3)
        · exact ofc h1 (rho_P_of hx hP h2)
      · exact ofc (hR.of hx) (rho_R_of hx hR)
      · rw [rho_A hx nx (e1 ▸ ix_can)]
        have wy := H.wnp hy ky (by rintro ⟨_, _, e⟩; cases e)
        rw [ey] at wy lY ⊢
        exact MahloOCF.bot_ltY rfl (by rw [lY]; simp only [MahloOCF.lev]; omega) rfl rfl wy
    · exact node nx ny

/-- 二つの項の場合（`x` の値が標準形なら、`y` の値の標準形は要らない） -/
theorem ord (hx : D x) (hy : D y) (kx : wt x ≤ k) (ky : wt y ≤ k) (wx : Mw (rho x))
    (O : ∀ {a b}, D a → D b → wt a ≤ wt x → wt b ≤ wt y → wt a + wt b < wt x + wt y → Lt a b → rho a <ₘ rho b)
    (h : Lt x y) : rho x <ₘ rho y := by
  by_cases x0 : x = .zero
  · subst x0
    rw [show rho .zero = .zero by rw [rho]]
    exact MahloOCF.zero_lt (rho_ne hy.o fun e => Lt.irrefl _ (e ▸ h))
  have y0 : y ≠ .zero := by rintro rfl; exact not_lt_zero _ h
  rcases Nat.lt_or_eq_of_le (lvl_le hx hy h) with hl | hl
  · exact MahloOCF.lt_of_lev_lt' (by rw [H.lev hx kx, H.lev hy ky]; exact hl)
  have ka {a b : Tm} : wt a < wt (.plus a b) := wt_lt (by simp only [Tm.size]; omega)
  have kb {a b : Tm} : wt b < wt (.plus a b) := wt_lt (by simp only [Tm.size]; omega)
  obtain px | ⟨a, b, rfl⟩ := prin_or x0 <;> obtain py | ⟨a', b', rfl⟩ := prin_or y0
  · exact H.ordP hx hy kx ky wx px py hl O h
  · have wy := H.wnp hy ky (by rintro ⟨_, _, e⟩; cases e)
    rw [rho_plus] at wy ⊢
    exact (MahloOCF.lt_prin_plus_iffY wx (rho_prin hx.o px) wy).2
      (((lt_prin_plus_iffY hx.w px hy.w).1 h).imp (congrArg rho) (O hx hy.plus.1 (Nat.le_refl _) (Nat.le_of_lt ka) (by have := @ka a' b'; omega)))
  · rw [rho_plus] at wx ⊢
    exact (MahloOCF.lt_plus_prin_iffY wx (rho_prin hy.o py)).2
      (O hx.plus.1 hy (Nat.le_of_lt ka) (Nat.le_refl _) (by have := @ka a b; omega) ((lt_plus_prin_iffY hx.w py).1 h))
  · have wy := H.wnp hy ky (by rintro ⟨_, _, e⟩; cases e)
    rw [rho_plus] at wx wy ⊢
    rw [rho_plus]
    have k1 := @ka a b; have k2 := @kb a b; have k3 := @ka a' b'; have k4 := @kb a' b'
    by_cases e : a = a'
    · subst e
      exact MahloOCF.lt_plus_plus_same.2 (O hx.plus.2 hy.plus.2 (by omega) (by omega) (by omega) (lt_plus_plus_same.1 h))
    · have h1 := O hx.plus.1 hy.plus.1 (by omega) (by omega) (by omega) ((lt_plus_plus_neY hx.w hy.w e).1 h)
      exact (MahloOCF.lt_plus_plus_neY wx wy fun e => MahloOCF.Lt.irrefl _ (e ▸ h1)).2 h1

end IH

/-- `Ψ` の値の標準形 -/
theorem IH.wP (H : IH k) (hx : D x) (hP : P x) (kx : wt x ≤ k) (O : ∀ {l}, D l → wt l < k → Lt l x → rho l <ₘ rho x) : Mw (rho x) := by
  have T := et hx hP
  have kT := Nat.lt_of_lt_of_le (wt_etg hx hP) kx
  have wB := H.wB hx (.inr hP) kx
  rw [rho_P hx hP]
  refine MahloOCF.WNF.mk_psi ⟨tgt_rho hx hP, H.w T.d kT, wB, fun m d e => ?_, ?_⟩
  · obtain ⟨c, a, _, e1, _⟩ | ⟨_, hR⟩ := P_cases hx hP
    · rw [e1, rho] at e; cases e
    · rw [rho_R T.d hR.1 hR.2] at e
      injection e with _ e
      subst e
      have nx := hP.node
      have wF := H.wF (hx.ar nx) (ar_lt nx kx)
      have h1 : F (rho (ar x)) <ₘ bv x := MahloOCF.lt_of_le_of_ltY wF (H.wcv hx nx kx) wB (MahloOCF.V.le_ba rfl wF (H.wU hx nx kx)) (cv_lt hP)
      obtain ⟨e, _⟩ | ⟨e, _⟩ := etg_spec hx hP
      · have hn := hR.1
        rw [e] at hn ⊢
        have ht : D (tg x) := e ▸ T.d
        have ka : wt (ar (tg x)) < k := ar_lt hn (Nat.le_of_lt (e ▸ kT))
        exact MahloOCF.transY (H.wF (ht.ar hn) ka) wF wB (H.oF (ht.ar hn) (hx.ar nx) ka (ar_lt nx kx) (FS.ar_tg nx hx.w hn)) h1
      · rw [e]; exact h1
  · rw [← rho_P hx hP]
    exact H.posP hx hP kx fun hl _ kl h => O hl kl h

theorem ih_all : ∀ k, IH k := by
  intro k
  induction k with
  | zero => exact ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ k H =>
  have low : ∀ n {x y}, wt x ≤ n → D x → D y → wt x < k → wt y ≤ k → Lt x y → rho x <ₘ rho y := by
    intro n
    induction n with
    | zero => intro x y h; have := x.size_pos; simp only [wt] at h; omega
    | succ n ih =>
      intro x y hn hx hy kx ky h
      refine H.ord hx hy (Nat.le_of_lt kx) ky (H.w hx kx) (fun {a b} ha hb h1 h2 h3 h4 => ?_) h
      rcases Nat.lt_or_eq_of_le h2 with h2 | h2
      · exact H.o ha hb (by omega) (by omega) h4
      · exact ih (by omega) ha hb (by omega) (by omega) h4
  have W : ∀ {t}, D t → wt t ≤ k → Mw (rho t) := fun {t} ht kt => by
    by_cases hP : P t
    · exact H.wP ht hP kt fun hl kl h => low _ (Nat.le_refl _) hl ht kl kt h
    · exact H.wnp ht kt hP
  have all : ∀ n {x y}, wt x + wt y ≤ n → D x → D y → wt x ≤ k → wt y ≤ k → Lt x y → rho x <ₘ rho y := by
    intro n
    induction n with
    | zero => intro x y h; have := x.size_pos; simp only [wt] at h; omega
    | succ n ih =>
      intro x y hn hx hy kx ky h
      exact H.ord hx hy kx ky (W hx kx) (fun ha hb h1 h2 h3 h4 => ih (by omega) ha hb (by omega) (by omega) h4) h
  exact ⟨fun ht h => W ht (by omega), fun ha hb h1 h2 h => all _ (Nat.le_refl _) ha hb (by omega) (by omega) h⟩

theorem wnf_rho (h : D t) : Mw (rho t) := (ih_all _).w h (Nat.lt_succ_self _)

theorem rho_lt (ha : D a) (hb : D b) (h : Lt a b) : rho a <ₘ rho b :=
  (ih_all (wt a + wt b + 1)).o ha hb (by omega) (by omega) h

end CompactOCF.Bk
