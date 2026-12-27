import CompactV2.FS.Low
import CompactV2.WF.Main

/-! # 基本列の性質

`ap` の仕様（`ap_spec`）と、可算な標準形の基本列 `a[n]` の四つの性質：降下・単調性・共終性・バッハマン性。 -/

namespace CompactOCF.FS

open Tm W

variable {a b c d f g l p q r s t u v w x y z V X ζ : Tm} {i j k n m : Nat} {E : List (Tm × Tm)} {A : List (Tm × Tm) → Tm → Tm} {B : Tm → Tm}

/-! ### 効かない条件を落とす -/

theorem filt_sub : ∀ {E e}, e ∈ filt u E → e ∈ E
  | e' :: E, e, h => by
    rw [filt] at h; split at h
    · exact h
    · exact List.mem_cons_of_mem _ (filt_sub h)

theorem filt_spec (hE : Gd E) (hu : Hu E u) : Gd (filt u E) ∧ Hu (filt u E) u ∧ (∀ e, e ∈ filt u E → Lt e.2 u) ∧ (∀ z, WNF z → Lt z u → K (filt u E) z → K E z) := by
  induction hE with
  | nil => exact ⟨.nil, hu, nofun, fun _ _ _ h => h⟩
  | @cons g d E h1 h2 h3 h4 h5 h6 h7 ih =>
    rw [filt]; split <;> rename_i h
    · exact ⟨.cons h1 h2 h3 h4 h5 h6 h7, hu, List.forall_mem_cons.2 ⟨h, fun e he => lt_of_le_of_ltY (h7.wnf e he).2 h5.w hu.w (h6 e he).1 h⟩, fun _ _ _ h => h⟩
    · have hud := le_of_not_ltY h5.w hu.w h
      have ⟨i1, i2, i3, i4⟩ := ih ⟨hu.w, (K_cons.1 hu.k).2, fun e => lt_of_le_of_ltY hu.w h5.w .om_one hud (h5.e e)⟩
      exact ⟨i1, i2, i3, fun z wz hz hk => K_cons.2 ⟨inC_of_lt h5.w wz (lt_of_lt_of_leY wz hu.w h5.w hz hud), i4 z wz hz hk⟩⟩

theorem mu_filt : ∀ {E}, mu (filt u E) u ≤ mu E u
  | [] => Nat.le_refl _
  | e :: E => by
    rw [filt]; split
    · exact Nat.le_refl _
    · exact Nat.le_trans mu_filt (Nat.le_add_left _ _)

theorem mu_pos : ∀ {E}, 0 < mu E u
  | [] => Nat.succ_pos _
  | _ :: _ => Nat.lt_of_lt_of_le mu_pos (Nat.le_add_left _ _)

theorem mu_eq : ∀ {E}, mu E u + v.size = mu E v + u.size
  | [] => by simp only [mu]; omega
  | e :: E => by have := mu_eq (E := E); simp only [mu]; omega

/-! ### 始まりの項の大きさ -/

theorem par_lt (hz : WNF z) (h : par z ≠ .zero) : Lt (par z) z ∧ (par z).size < z.size := by
  have hm : par z ∈ fr z z := mx_mem.resolve_left h
  have wl := wnf_fr hz hm
  cases z with
  | Om c =>
    rw [fr] at hm
    exact ⟨lt_of_le_of_ltY wl hz.om.1 hz (fr_leY hz hz.om.1 hm) hz.om.2.2, by have := size_le_of_mem_subs (fr_spec hm).1; simp only [Tm.size]; omega⟩
  | plus a b =>
    rw [fr] at hm
    obtain hm | hm := List.mem_append.1 hm
    · exact ⟨lt_of_le_of_ltY wl hz.plus.1 hz (fr_leY hz hz.plus.1 hm) (lt_plus_leftY hz), by have := size_le_of_mem_subs (fr_spec hm).1; simp only [Tm.size]; omega⟩
    · exact ⟨lt_of_le_of_ltY wl hz.plus.2.1 hz (fr_leY hz hz.plus.2.1 hm) (lt_plus_rightY hz), by have := size_le_of_mem_subs (fr_spec hm).1; simp only [Tm.size]; omega⟩
  | Xi n a => have hn : Node (.Xi n a) := .inl ⟨_, _, rfl⟩; exact ⟨leaf_lt hn hz ((mem_fr_self hn hz).1 hm), size_leaf hn hm⟩
  | Psi ξ π a => have hn : Node (.Psi ξ π a) := .inr ⟨_, _, _, rfl⟩; exact ⟨leaf_lt hn hz ((mem_fr_self hn hz).1 hm), size_leaf hn hm⟩
  | _ => cases hm

theorem obs_le : ∀ {n f}, WNF f → obs u V n f ≠ .zero → WNF (obs u V n f) ∧ Le (obs u V n f) f ∧ (obs u V n f).size ≤ f.size := by
  intro n
  induction n with
  | zero => intro f _ h; exact (h rfl).elim
  | succ n ih =>
    intro f hf h
    rw [obs] at h ⊢
    split at h <;> rename_i h1
    · rw [ite_eq_left h1]
      split at h <;> rename_i h2
      · rw [ite_eq_left h2]; exact ⟨hf, .inl rfl, Nat.le_refl _⟩
      · rw [ite_eq_right h2]
        have hp : WNF (par f) := wnf_mx fun _ => wnf_fr hf
        have ⟨i1, i2, i3⟩ := ih hp h
        have h0 : par f ≠ .zero := fun e => h (by
          rw [e]; cases n <;> rfl)
        have ⟨j1, j2⟩ := par_lt hf h0
        exact ⟨i1, .inr (lt_of_le_of_ltY i1 hp hf i2 j1), by omega⟩
    · exact (h rfl).elim

/-! ### 始まりの項が、家族に入らない節点の上限になること -/

/-- 目標が `u` 以上の節点は、`u` の中に見えるものより大きければ `V` の家族に入る -/
theorem dic (hu : WNF u) (hy : Node y) (wy : WNF y) (h : Lt y u) (h1 : ¬ Lt (tg y) u) (h2 : rt y = rt u) (h3 : tg y = u → Fam V y) (h4 : Fam u y → Fam V y) :
    Le y (par u) ∨ Fam V y := by
  have Y := nd hy wy
  obtain h5 | h5 := le_of_not_ltY Y.wπ hu h1
  · exact .inr (h3 h5.symm)
  by_cases hn : isNd u = true
  · obtain h6 | ⟨l, h6, h7⟩ | h6 := FL (isNd_iff.1 hn) hu hy wy h
    · exact (not_lt_of_leY Y.wπ hu h6 h5).elim
    · have wl := wnf_fr hu h6
      exact .inl (le_transY wy wl (wnf_mx fun _ => wnf_fr hu) (le_of_not_ltY wl wy h7) (le_mx (fun _ => wnf_fr hu) h6))
    · exact .inr (h4 h6)
  · rw [rt_not fun h => hn (isNd_iff.2 h), rt_node hy] at h2
    have := rt_ge Y.wπ
    rw [h2] at this
    exact (not_lt_of_leY Y.wπ hu this.2 h5).elim

/-- 節点の目標は `Ω_1` 以上 -/
theorem tg_unc (hy : Node y) (wy : WNF y) : ¬ Lt (tg y) (.Om .one) := fun h => by
  have wx := (nd hy wy).wπ
  have hf (h1 : omegaFixed (tg y) = true) : False := prin_ne (fixed_prin h1) (lt_oneY wx ((lt_fix_om wx h1 .one).1 h))
  obtain h1 | ⟨n, h1⟩ | ⟨c, h1⟩ := Nd.kd hy wy
  · obtain ⟨_, _, rfl⟩ | ⟨ξ, π, a, rfl⟩ := hy
    · exact not_node_K h1
    · exact hf (node_OF h1 wx fun c e => by
        obtain ⟨_, h2, _⟩ | ⟨_, _, h2⟩ | ⟨ζ, κ, b, h2, h3⟩ := wy.psi.tgt
        · rw [show tg (Tm.Psi ξ π a) = π from rfl, h2] at h1; exact not_node_Om h1
        · rw [show tg (Tm.Psi ξ π a) = π from rfl, h2] at e; cases e
        · rw [show tg (Tm.Psi ξ π a) = π from rfl, h2] at e wx
          exact h3 (by have e' : κ = .Om c := e; subst e'; exact wx.psiOm.2.2.2.2.2)).fixed
  · exact hf (by rw [h1]; rfl)
  · rw [h1] at h wx
    exact wx.om.2.1 (lt_oneY wx.om.1 ((lt_om_iffY wx.om.1 .one).1 h))

/-- 節点の目標の列の終わりが `Ω_c` なら、`c` は後続 -/
theorem rt_succ (hy : Node y) (wy : WNF y) (e : rt y = .Om c) : isSucc c = true := by
  have := node_Om hy wy ((e ▸ ch_rt y).om wy hy)
  rw [this] at wy
  exact wy.psiOm.2.2.1

section
variable (h1 : 1 ≤ k) (HA : ∀ E c, Gd E → Hu E c → c ≠ .zero → Ap (k - 1) E c (A E c))
include h1 HA

/-- `reg` の仕様 -/
theorem reg_spec : ∀ {n E u}, Gd E → Hu E u → Kd u → (∀ c, rt u = .Om c → isSucc c = true) → mu (filt u E) u ≤ n → PP k E u (reg A k n E u) := by
  intro n
  induction n with
  | zero =>
    intro E u _ _ _ _ h
    exact absurd (Nat.lt_of_lt_of_le mu_pos h) (Nat.lt_irrefl _)
  | succ n ih =>
    intro E u hE hu ku hs hm
    have ⟨f1, f2, f3, f4⟩ := filt_spec hE hu
    have wu := hu.w
    -- 効く条件だけで示せばよい
    suffices PP k (filt u E) u (reg A k (n + 1) E u) from
      ⟨this.pr, ⟨this.mem.w, this.mem.lt, f4 _ this.mem.w this.mem.lt this.mem.k⟩, this.le,
        fun z hz => this.up z ⟨hz.w, hz.lt, fun e he => hz.k e (filt_sub he)⟩⟩
    rw [reg]
    generalize filt u E = F at *
    have hpu : par u = .zero ∨ Node (par u) ∧ In F u (par u) := mx_mem.imp id fun h =>
      have wl := wnf_fr wu h
      have h0 : par u ≠ .zero := (show Node (par u) from fr_node h).ne_zero
      ⟨fr_node h, wl, (par_lt wu h0).1, K_self f1 wu f2.k h⟩
    have ⟨wru, hru⟩ := rt_ge wu
    have hsv {v : Tm} (hv : Kd v) (wv : WNF v) (hO : ∀ c, v ≠ .Om c) : ∀ c, rt v = .Om c → isSucc c = true := fun c e => by
      obtain h | ⟨n, rfl⟩ | ⟨c, rfl⟩ := hv
      · exact rt_succ h wv e
      · cases e
      · exact (hO c rfl).elim
    -- 小さい項への再帰
    have hB {v : Tm} (hi : In F u v) (hv : Kd v) (hO : ∀ c, v ≠ .Om c) (hm : mu (filt v F) v ≤ n) : PP k F v (reg A k n F v) :=
      ih f1 ⟨hi.w, hi.k, fun e => lt_transY hi.w wu .om_one hi.lt (f2.e e)⟩ hv (hsv hv hi.w hO) hm
    have hsm {v : Tm} (h : v.size < u.size) : mu (filt v F) v ≤ n := by
      have := mu_filt (u := v) (E := F); have := mu_eq (E := F) (u := u) (v := v); omega
    -- 家族が尽きたとき
    have HL : ∀ V w, VI F u V → (w = .zero ∨ Wr F u w ∧ nm w < k) → J k F u V w → (∀ z, In F u z → Node z → Lt w z → nm z < k → rt z ≠ rt u) →
        PP k F u (last A (reg A k n F) k F w (rt u)) := fun V w _ hw hJ hn => by
      refine last_spec HA f1 f2 ku h1 hs (fun c e hi hf => hB hi ?_ ?_ (hsm ?_)) hw hJ hn
      · obtain ⟨m, h⟩ | h := fixed_shape hi.w hf
        · exact .inr (.inl ⟨m, h⟩)
        · exact .inl (h.imp id fun ⟨_, _, _, h, _⟩ => ⟨_, _, _, h⟩)
      · intro e h; rw [h] at hf; cases hf
      · have wO : WNF (.Om c) := e ▸ wru
        have := (fixl_spec wO.om.1).2.2.2.1
        obtain rfl | ⟨b, rfl⟩ := rt_Om ku wu e <;> simp only [Tm.size] <;> omega
    have hnd {v : Tm} (hv : Kd v) (h : v ≠ rt v) : Node v := by
      obtain h' | ⟨n, rfl⟩ | ⟨c, rfl⟩ := hv
      · exact h'
      · exact (h rfl).elim
      · exact (h rfl).elim
    have hd : ∀ e, e ∈ F → Le e.2 u := fun e he => .inr (f3 e he)
    -- `st u z` についての場合分けを、`z` に戻す
    have back {V z : Tm} (hz : Ng F u V z) (h : tg (st u z) = u → Fam V (st u z)) (h' : Fam u (st u z) → Fam V (st u z)) : Le z (par u) := by
      have ⟨s1, s2, s3, s4⟩ := st_spec (u := u) hz.n hz.i.w
      have ⟨s5, s6⟩ := s1.wnf hz.i.w
      exact le_transY hz.i.w s5 (wnf_mx fun _ => wnf_fr wu) s6 ((dic wu s2 s5 (s3 hz.i.lt) (s4 (by rw [hz.r]; exact not_lt_of_leY wu wru hru))
        (s1.rtEq.trans hz.r) h h').resolve_right hz.f)
    cases F with
    | nil =>
      have hc := f2.e rfl
      have hn : Node u := by
        obtain h | ⟨n, rfl⟩ | ⟨c, rfl⟩ := ku
        · exact h
        · cases lt_oneY wu ((lt_fix_om wu rfl .one).1 hc)
        · exact (wu.om.2.1 (lt_oneY wu.om.1 ((lt_om_iffY wu.om.1 .one).1 hc))).elim
      refine core_spec HA f1 f2 ku hd HL (.of_ch f1 wu f2.k hd .refl hn) h1 hpu (fun z hz => back hz (fun h => ?_) id) fun v hv hi e => hB hi (.inl hv) ?_ (hsm ?_)
      · exact (tg_unc (st_spec hz.n hz.i.w).2.1 ((st_spec hz.n hz.i.w).1.wnf hz.i.w).1 (h ▸ hc)).elim
      · rintro c rfl; exact not_node_Om hv
      · have h0 : par u ≠ .zero := fun h => hv.ne_zero (by rw [← e, h]; rfl)
        have := (obs_le (f := par u) (wnf_mx fun _ => wnf_fr wu) (e ▸ hv.ne_zero)).2.2
        have := (par_lt wu h0).2
        rw [e] at *; omega
    | cons e F =>
      obtain ⟨g, d⟩ := e
      have hdu : Lt d u := f3 _ List.mem_cons_self
      obtain ⟨hdk, Hd, hE'⟩ : Kd d ∧ Hu F d ∧ Gd F := by cases f1 with | cons _ h1 _ _ h2 _ h3 => exact ⟨h1, h2, h3⟩
      have wg := (f1.wnf _ List.mem_cons_self).1
      have wd := Hd.w
      dsimp only
      generalize eV : (if isRegTerm u = true ∨ u = rt u then fam u .zero g else u) = V
      -- 代表 `V` の性質
      obtain ⟨I, D1, D2⟩ : VI ((g, d) :: F) u V ∧ (∀ y, Node y → WNF y → Lt (ar y) g → tg y = u → Fam V y) ∧ (∀ y, Node y → WNF y → Fam u y → Fam V y) := by
        by_cases hv : isRegTerm u = true ∨ u = rt u
        · rw [ite_eq_left hv] at eV; subst eV
          have ⟨I, i1, i2⟩ := VI.virt f1 wu f2.k hdu (hv.elim .inl fun h => by
            obtain h' | ⟨n, rfl⟩ | ⟨c, rfl⟩ := ku
            · obtain ⟨j, e⟩ | ⟨c, e⟩ := rt_kind (.inl h') wu
              · exact .inr ⟨j, h.trans e⟩
              · rw [h, e] at h'; exact (not_node_Om h').elim
            · exact .inr ⟨n, rfl⟩
            · exact .inl (hs c rfl))
          exact ⟨I, fun y hy wy h e => (Fam_iff I.n).2 (.inl ⟨e.trans i1.symm, .inl (i2.symm ▸ h)⟩), fun y _ _ h => (Fam_iff I.n).2 (.inr (i1.symm ▸ h))⟩
        · rw [ite_eq_right hv] at eV; subst eV
          refine ⟨.of_ch f1 wu f2.k hd .refl (hnd ku fun h => hv (.inr h)), fun y hy wy _ e => (hv ?_).elim, fun _ _ _ h => h⟩
          obtain ⟨n, a, rfl⟩ | ⟨ξ, π, a, rfl⟩ := hy
          · subst e; exact .inr rfl
          · subst e; exact .inl (isReg_of_tgt wy.psi.tgt)
      clear eV
      rw [I.rtEq]
      split <;> rename_i h0
      · -- `d` 未満に置きかえる
        obtain ⟨hnd, hr, hg⟩ := h0
        have hnd := isNd_iff.1 hnd
        have hm' : mu F d ≤ n := by have := mu_eq (E := F) (u := u) (v := d); have := u.size_pos; simp only [mu] at hm; omega
        have P := ih hE' Hd hdk (fun c e => hs c (hr.symm.trans e)) (Nat.le_trans mu_filt hm')
        refine ⟨P.pr, ⟨P.mem.w, lt_transY P.mem.w wd wu P.mem.lt hdu, K_cons.2 ⟨inC_of_lt wd P.mem.w P.mem.lt, P.mem.k⟩⟩, P.le, fun z hz => P.up z ⟨hz.w, ?_, (K_cons.1 hz.k).2⟩⟩
        have ⟨s1, s2, _, s4⟩ := st_spec (u := u) hnd wd
        have S := nd s2 (s1.wnf wd).1
        exact desc wd hz.w s1 s2 (lt_of_lt_of_leY hz.w wu S.wπ hz.lt (le_of_not_ltY S.wπ wu (s4 (by rw [hr]; exact not_lt_of_leY wu wru hru))))
          (inC_le hz.w wg S.wa wd wd (K_cons.1 hz.k).1 (le_of_not_ltY S.wa wg hg) (.inl rfl))
      have hpd : par d = .zero ∨ Node (par d) ∧ In ((g, d) :: F) u (par d) := mx_mem.imp id fun h =>
        have wl := wnf_fr wd h
        have h0 : par d ≠ .zero := (show Node (par d) from fr_node h).ne_zero
        have hl := (par_lt wd h0).1
        ⟨fr_node h, wl, lt_transY wl wd wu hl hdu, K_cons.2 ⟨inC_of_lt wd wl hl, K_self hE' wd Hd.k h⟩⟩
      have wpu : WNF (par u) := wnf_mx fun _ => wnf_fr wu
      have wpd : WNF (par d) := wnf_mx fun _ => wnf_fr wd
      have hf : ∀ f, f = (if Lt (par u) (par d) then par d else par u) → f = .zero ∨ Node f ∧ In ((g, d) :: F) u f := fun f e => by
        split at e <;> subst e
        · exact hpd
        · exact hpu
      refine core_spec HA f1 f2 ku hd HL I h1 (hf _ rfl) (fun z hz => ?_) fun v hv hi e => hB hi (.inl hv) (fun c h => not_node_Om (h ▸ hv)) ?_
      · suffices Le z (par u) ∨ Le z (par d) by
          split <;> rename_i h2
          · exact this.elim (fun h => .inr (lt_of_le_of_ltY hz.i.w wpu wpd h h2)) id
          · exact this.elim id fun h => le_transY hz.i.w wpd wpu h (le_of_not_ltY wpu wpd h2)
        have ⟨s1, s2, s3, s4⟩ := st_spec (u := u) hz.n hz.i.w
        have ⟨s5, s6⟩ := s1.wnf hz.i.w
        have hrz : ¬ Lt (rt z) u := by rw [hz.r]; exact not_lt_of_leY wu wru hru
        by_cases hzd : Lt z d
        · have seen (h : Seen d z) : Le z (par d) := by
            obtain ⟨l, h2, h3⟩ := h
            have wl := wnf_fr wd h2
            exact le_transY hz.i.w wl wpd (le_of_not_ltY wl hz.i.w h3) (le_mx (fun _ => wnf_fr wd) h2)
          obtain hn | ⟨i, rfl⟩ | ⟨c, rfl⟩ := hdk
          · have ⟨t1, t2, t3, t4⟩ := st_spec (u := u) hn wd
            have ⟨t5, t6⟩ := t1.wnf wd
            obtain h2 | h2 := CL hn wd hdu wu hz.n hz.i.w hzd hrz
            · exact .inr (seen h2)
            have hrd : rt d = rt u := by
              obtain h2 | h2 := h2
              · rw [← t1.rtEq, ← h2, s1.rtEq, hz.r]
              · rw [← t1.rtEq, ← Fam_rt h2 s2, s1.rtEq, hz.r]
            have hg : Lt (ar (st u d)) g := by
              by_cases h : Lt (ar (st u d)) g
              · exact h
              · exact (h0 ⟨isNd_iff.2 hn, hrd, h⟩).elim
            obtain h3 | h3 := dic wu t2 t5 (t3 hdu) (t4 (by rw [hrd]; exact not_lt_of_leY wu wru hru)) (t1.rtEq.trans hrd) (D1 _ t2 t5 hg) (D2 _ t2 t5)
            · exact .inl (.inr (lt_of_lt_of_leY hz.i.w wd wpu hzd (le_transY wd t5 wpu t6 h3)))
            · obtain h2 | h2 := h2
              · exact (hz.f (h2 ▸ h3)).elim
              · exact (hz.f (Fam_trans I.toVl ((nd t2 t5).vl t2) ((nd s2 s5).vl s2) h3 h2)).elim
          · exact (hrz (CL_K wd hdu wu hz.n hz.i.w hzd)).elim
          · exact .inr (seen (CL_om wd hdu wu hz.n hz.i.w hzd hrz))
        · refine .inl (back hz (D1 _ s2 s5 ?_) (D2 _ s2 s5))
          have h3 := (((hz.n.inC _ _).1 (K_cons.1 hz.i.k).1).resolve_left hzd).2.2.2
          exact lt_of_le_of_ltY (nd s2 s5).wa (nd hz.n hz.i.w).wa wg (s1.arle hz.i.w s2) h3
      · split at e <;> rename_i h2
        · have h0 : par d ≠ .zero := fun h => hv.ne_zero (by rw [← e, h]; rfl)
          have ⟨_, l1, l2⟩ := obs_le (f := par d) wpd (e ▸ hv.ne_zero)
          have ⟨l3, l4⟩ := par_lt wd h0
          rw [e] at l1 l2
          have h3 : ¬ Lt d v := Lt.asymmY hi.w wd (lt_of_le_of_ltY hi.w wpd wd l1 l3)
          rw [filt, ite_eq_right h3]
          have := mu_filt (u := v) (E := F); have := mu_eq (E := F) (u := u) (v := v)
          simp only [mu] at hm; omega
        · have h0 : par u ≠ .zero := fun h => hv.ne_zero (by rw [← e, h]; rfl)
          have := (obs_le (f := par u) wpu (e ▸ hv.ne_zero)).2.2
          have := (par_lt wu h0).2
          rw [e] at *; exact hsm (by omega)
end

/-- `prn` の仕様 -/
theorem prn_spec (h1 : 1 ≤ k) (HA : ∀ E c, Gd E → Hu E c → c ≠ .zero → Ap (k - 1) E c (A E c)) (hE : Gd E) (hu : Hu E u) (pu : isPrincipal u = true) :
    Ap k E u (prn A k E u) := by
  have wu := hu.w
  have hr (ku : Kd u) (hs : ∀ c, rt u = .Om c → isSucc c = true) := reg_spec h1 HA hE hu ku hs mu_filt
  have hn (h : Node u) := hr (.inl h) fun c e => rt_succ h wu e
  unfold prn
  cases u with
  | zero | plus => cases pu
  | one => exact PP.ap rfl ⟨.inl rfl, ⟨.zero, zero_lt nofun, K_zero⟩, Nat.zero_le _, fun z hz pz _ => (prin_ne pz (lt_oneY hz.w hz.lt)).elim⟩
  | K n => exact PP.ap rfl (hr (.inr (.inl ⟨n, rfl⟩)) nofun)
  | Xi n a => exact PP.ap rfl (hn (.inl ⟨_, _, rfl⟩))
  | Psi ξ π a => exact PP.ap rfl (hn (.inr ⟨_, _, _, rfl⟩))
  | Om c =>
    refine PP.ap rfl ?_
    dsimp only
    split <;> rename_i h
    · exact hr (.inr (.inr ⟨c, rfl⟩)) fun c' e => by cases e; exact h
    · refine lim_spec (B := fun x => reg A k (mu E x) E x) HA hE hu h1 (.inl rfl) (fun z hz e => ?_) fun hx hf => ?_
      · have hn : Node z := isNd_iff.1 (by cases z <;> first | rfl | cases e)
        exact (h (rt_succ hn hz.w (by rw [rt_node hn, e]; rfl))).elim
      · have hk : Kd (fixl c) := by
          obtain ⟨m, h⟩ | h := fixed_shape hx.w hf
          · exact .inr (.inl ⟨m, h⟩)
          · exact .inl (h.imp id fun ⟨_, _, _, h, _⟩ => ⟨_, _, _, h⟩)
        refine reg_spec h1 HA hE ⟨hx.w, hx.k, fun e => lt_transY hx.w wu .om_one hx.lt (hu.e e)⟩ hk (fun e h2 => ?_) mu_filt
        obtain h3 | ⟨n, h3⟩ | ⟨c', h3⟩ := hk
        · exact rt_succ h3 hx.w h2
        · rw [h3] at h2; cases h2
        · rw [h3] at hf; cases hf

/-- `ap` の仕様 -/
theorem ap_spec : ∀ {k E u}, Gd E → Hu E u → u ≠ .zero → Ap k E u (ap k E u)
  | 0, _, _, _, _, h0 => ⟨⟨.zero, zero_lt h0, K_zero⟩, Nat.le_refl _, fun _ _ _ => Nat.zero_le _⟩
  | k + 1, E, u, hE, hu, h0 => by
    have HA : ∀ E c, Gd E → Hu E c → c ≠ .zero → Ap (k + 1 - 1) E c (ap k E c) := fun E c h1 h2 h3 => ap_spec h1 h2 h3
    have hk := Nat.le_add_left 1 k
    cases u with
    | zero => exact (h0 rfl).elim
    | plus a b =>
      have ⟨ha, hb, pa, hb0⟩ := hu.w.plus
      have ⟨ka, kb⟩ := K_plus.1 hu.k
      have hl {v : Tm} (hv : WNF v) (h : Lt v (.plus a b)) (e : E = []) : Lt v (.Om .one) := lt_transY hv hu.w .om_one h (hu.e e)
      rw [ap]; split <;> rename_i h1
      · exact pl_spec hu.w ka h1 (HA E b hE ⟨hb, kb, hl hb (lt_plus_rightY hu.w)⟩ hb0) hk
      · have P := prn_spec hk HA hE ⟨ha, ka, hl ha (lt_plus_leftY hu.w)⟩ pa
        refine ⟨⟨P.mem.w, lt_transY P.mem.w ha hu.w P.mem.lt (lt_plus_leftY hu.w), P.mem.k⟩, P.le, fun z hz h => ?_⟩
        by_cases h2 : Lt z a
        · exact P.up z ⟨hz.w, h2, hz.k⟩ h
        · obtain rfl | ⟨z', rfl, _⟩ := btw hu.w hz.w hz.lt h2
          · omega
          · simp only [nm]; omega
    | _ => exact prn_spec hk HA hE hu rfl

/-! ## 基本列 -/

theorem fs_zero : fs .zero n = .zero := by simp only [fs, nm, Nat.zero_add, Nat.add_comm 1 n, ap]

section
variable (ha : WNF a) (h0 : a ≠ .zero) (hc : Lt a (.Om .one))
include ha h0 hc

theorem fs_spec (n : Nat) : Ap (nm a + 1 + n) [] a (fs a n) := ap_spec .nil ⟨ha, nofun, fun _ => hc⟩ h0

theorem fs_mono (h : m ≤ n) : Le (fs a m) (fs a n) := by
  have hm := fs_spec ha h0 hc m
  have hn := fs_spec ha h0 hc n
  refine le_of_not_ltY hn.mem.w hm.mem.w fun k => ?_
  have h1 := hn.up _ ⟨hm.mem.w, hm.mem.lt, nofun⟩ k
  have h2 := hm.le
  have : m = n := by omega
  subst this; exact Lt.irrefl _ k

theorem fs_cof (hb : WNF b) (h : Lt b a) : Le b (fs a (nm b)) :=
  have S := fs_spec ha h0 hc (nm b)
  le_of_not_ltY S.mem.w hb fun k => by have := S.up b ⟨hb, h, nofun⟩ k; omega

theorem fs_bach (hb : WNF b) (h : Lt b a) (h' : Lt (fs a n) b) : Le (fs a n) (fs b 0) := by
  have S := fs_spec ha h0 hc n
  have T := fs_spec hb (by rintro rfl; exact not_lt_zero _ h') (lt_transY hb ha .om_one h hc) 0
  refine le_of_not_ltY T.mem.w S.mem.w fun k => ?_
  have := T.up _ ⟨S.mem.w, h', nofun⟩ k
  have := S.up b ⟨hb, h, nofun⟩ h'
  have := S.le
  omega

end

end CompactOCF.FS

namespace CompactOCF

open W

/-- 基本列の性質：降下・単調性・共終性・バッハマン性（`MahloV2` と同じもの） -/
structure FS {A : Type} (lt : A → A → Prop) (fs : A → Nat → A) : Prop where
  down {a b} n : lt b a → lt (fs a n) a
  mono {a m n} : m ≤ n → fs a m = fs a n ∨ lt (fs a m) (fs a n)
  cof {a b} : lt b a → ∃ n, b = fs a n ∨ lt b (fs a n)
  bach {a b n} : lt (fs a n) b → lt b a → fs a n = fs b 0 ∨ lt (fs a n) (fs b 0)

/-- 可算な標準形（`Ω_1` 未満の標準形） -/
abbrev CNF : Type := {t : Tm // isNF t = true ∧ lt t (.Om .one) = true}

/-- 可算な標準形の上の順序 -/
def CNF.Lt (a b : CNF) : Prop := lt a.1 b.1 = true

/-- 可算な標準形の基本列 `a[n]`（項の構造から直接計算する） -/
def CNF.fs (a : CNF) (n : Nat) : CNF :=
  ⟨FS.fs a.1 n, by
    have h2 := lt_iff_Lt.1 a.2.2
    by_cases h : a.1 = .zero
    · have : FS.fs a.1 n = .zero := by rw [h, FS.fs_zero]
      exact (this.trans h.symm).symm ▸ a.2
    · have ⟨h3, h4, _⟩ := (FS.fs_spec a.2.1 h h2 n).mem
      exact ⟨h3, lt_iff_Lt.2 (lt_transY h3 a.2.1 .om_one h4 h2)⟩⟩

theorem CNF.ne {a b : CNF} (h : CNF.Lt b a) : a.1 ≠ .zero := fun e => not_lt_zero _ (e ▸ lt_iff_Lt.1 h)

theorem CNF.le {a b : CNF} (h : Le a.1 b.1) : a = b ∨ CNF.Lt a b := h.imp Subtype.ext lt_iff_Lt.2

/-- `CNF.fs` は四つの性質をもつ -/
theorem CNF.isFS : FS CNF.Lt CNF.fs where
  down {a _} n h := lt_iff_Lt.2 (FS.fs_spec a.2.1 (ne h) (lt_iff_Lt.1 a.2.2) n).mem.lt
  mono {a m n} h := by
    by_cases h0 : a.1 = .zero
    · refine .inl (Subtype.ext ?_)
      show FS.fs a.1 m = FS.fs a.1 n
      rw [h0, FS.fs_zero, FS.fs_zero]
    · exact le (FS.fs_mono a.2.1 h0 (lt_iff_Lt.1 a.2.2) h)
  cof {a b} h := ⟨_, le (FS.fs_cof a.2.1 (ne h) (lt_iff_Lt.1 a.2.2) b.2.1 (lt_iff_Lt.1 h))⟩
  bach {a b _} h1 h2 := le (FS.fs_bach a.2.1 (ne h2) (lt_iff_Lt.1 a.2.2) b.2.1 (lt_iff_Lt.1 h2) (lt_iff_Lt.1 h1))

end CompactOCF

/-- info: 'CompactOCF.CNF.isFS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CompactOCF.CNF.isFS
