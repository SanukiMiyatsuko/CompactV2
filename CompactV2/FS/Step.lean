import CompactV2.FS.Rel
import CompactV2.FS.Sum

/-! 家族の中の一段の近似（`stepS`・`stepA`・`step`） -/

namespace CompactOCF.FS

open Tm W

variable {a b c d f g l p q r s t u v w x y z V X ζ : Tm} {i j k n m : Nat} {E : List (Tm × Tm)} {A : List (Tm × Tm) → Tm → Tm}

/-! ### 条件と部品 -/

theorem K_node (hy : Node y) (h : K E y) (hd : ∀ e, e ∈ E → ¬ Lt y e.2) : K E (ix y) ∧ K E (tg y) ∧ K E (ar y) ∧ ∀ e, e ∈ E → Lt (ar y) e.1 := by
  have H := fun e he => ((hy.inC _ _).1 (h e he)).resolve_left (hd e he)
  exact ⟨fun e he => (H e he).2.1, fun e he => (H e he).1, fun e he => (H e he).2.2.1, fun e he => (H e he).2.2.2⟩

/-- 引数が条件の `g` 以下なら、部品も条件を満たす -/
theorem K_parts (hE : Gd E) (hy : Node y) (wy : WNF y) (h : K E y) (hg : ∀ e, e ∈ E → Le (ar y) e.1) : K E (ix y) ∧ K E (ar y) := by
  have Y := nd hy wy
  constructor <;> intro e he <;> have ⟨h1, h2⟩ := hE.wnf e he
  all_goals
    by_cases k : Lt y e.2
  · exact inC_le Y.wξ Y.wξ h1 wy h2 Y.Cξ (le_transY Y.wξ Y.wa h1 Y.le (hg e he)) (.inr k)
  · exact (((hy.inC _ _).1 (h e he)).resolve_left k).2.1
  · exact inC_le Y.wa Y.wa h1 wy h2 Y.Ca (hg e he) (.inr k)
  · exact (((hy.inC _ _).1 (h e he)).resolve_left k).2.2.1

theorem K_fr (hE : Gd E) (hR : WNF t) (hd : ∀ e, e ∈ E → Le e.2 t) (hz : WNF z) (h : K E z) (hl : l ∈ fr t z) : K E l := fun e he =>
  fr_of_inC z (fun _ hv h1 h2 => h1 (lt_of_lt_of_leY (hz.of_mem_subs hv) (hE.wnf e he).2 hR h2 (hd e he))) (h e he) l hl

theorem Ch.K (hE : ∀ e, e ∈ E → WNF e.1 ∧ WNF e.2) (hu : WNF u) (h : Ch u y) (hK : FS.K E u) (hd : ∀ e, e ∈ E → Le e.2 u) : FS.K E y ∧ ∀ e, e ∈ E → Le e.2 y := by
  induction h with
  | refl => exact ⟨hK, hd⟩
  | next h hy ih =>
    have wy := (h.wnf hu).1
    have Y := nd hy wy
    exact ⟨(K_node hy ih.1 fun e he => not_lt_of_leY (hE e he).2 wy (ih.2 e he)).2.1,
      fun e he => le_transY (hE e he).2 wy Y.wπ (ih.2 e he) (.inr Y.lt_tg)⟩

/-- 目標の列に沿った崩壊 -/
theorem desc (hx : WNF x) (hp : WNF p) (h : Ch x y) (hy : Node y) (h1 : Lt p (tg y)) (h2 : inC p (ar y) x = true) : Lt p x := by
  induction h with
  | refl => exact (nd hy hx).coll p hp h2 h1
  | next h hy' ih =>
    have ⟨wy, le⟩ := h.wnf hx
    have Y := nd hy' wy
    have Z := nd hy Y.wπ
    exact ih hy' (Z.coll p hp (inC_le hp Z.wa Z.wa hx Y.wπ h2 (.inl rfl) (le_transY hx wy Y.wπ le (.inr Y.lt_tg))) h1)
      (inC_le hp Z.wa Y.wa hx hx h2 (.inr (ar_tg hy' wy hy)) (.inl rfl))

/-! ### 家族の代表 -/

/-- `V` が、`u` の目標の列にある目標をもつ節点の代表であること（`V` 自身は標準形でなくてよい） -/
structure VI (E : List (Tm × Tm)) (u V : Tm) : Prop extends Vl V where
  Ka : K E (ar V)
  Ki : K E (ix V)
  Kt : K E (tg V)
  Ca : inC (ar V) (ar V) u = true
  Ci : inC (ix V) (ar V) u = true
  Cs : inC (ix V) (ix V) (tg V) = true
  Ct : inC (tg V) (ar V) u = true
  le : Le (ix V) (ar V)
  lo : Node (tg V) → Lt (ar (tg V)) (ar V)
  tt : (∃ n b, V = .Xi n b ∧ 1 ≤ n) ∨ ∃ ζ x b, V = .Psi ζ x b ∧ isRegTerm x = true ∧ Lt ζ (mi x)
  hg : ∀ e, e ∈ E → Le (ar V) e.1
  hs : ∀ ζ x b, V = .Psi ζ x b → ζ ≠ .zero → ∀ e, e ∈ E → Lt b e.1
  ch : Ch u (tg V)
  bd : ∀ y, Node y → WNF y → tg y = tg V → pr y V → inC (ix y) (ar V) u = true → inC (tg y) (ar V) u = true → inC (ar y) (ar V) u = true → Lt y u

theorem isReg_of_tgt (h : IsTgt x) : isRegTerm x = true := by
  obtain ⟨c, rfl, h⟩ | ⟨n, p, rfl⟩ | ⟨ζ, κ, b, rfl, h⟩ := h
  · exact h
  · rfl
  · simpa [isRegTerm] using h

/-- 目標の列の節点 -/
theorem VI.of_ch (hE : Gd E) (hu : WNF u) (hK : K E u) (hd : ∀ e, e ∈ E → Le e.2 u) (h : Ch u V) (hV : Node V) : VI E u V := by
  have ⟨wV, le⟩ := h.wnf hu
  have N := nd hV wV
  have ⟨k1, k2⟩ := h.K hE.wnf hu hK hd
  have ⟨k3, k4, k5, k6⟩ := K_node hV k1 fun e he => not_lt_of_leY (hE.wnf e he).2 wV (k2 e he)
  have ⟨c1, c2, c3, c4⟩ := h.parts hu hV
  refine ⟨N.vl hV, k5, k3, k4, c3, c1, inC_le N.wξ N.wξ N.wξ hu N.wπ c4 (.inl rfl) (le_transY hu wV N.wπ le (.inr N.lt_tg)), c2, N.le, ar_tg hV wV, ?_,
    fun e he => .inr (k6 e he), fun ζ x b e _ => by subst e; exact k6, .next h hV, fun y hy wy e hp h1 h2 h3 => ?_⟩
  · obtain ⟨n, a, rfl⟩ | ⟨ξ, π, a, rfl⟩ := hV
    · exact .inl ⟨n, a, rfl, wV.xi.1⟩
    · exact .inr ⟨ξ, π, a, rfl, isReg_of_tgt wV.psi.tgt, wV.psi.mlt⟩
  · have Y := nd hy wy
    have up {p : Tm} (hp : WNF p) (k : inC p (ar V) u = true) := inC_le hp N.wa N.wa hu wV k (.inl rfl) le
    have h4 : Lt y V := (lt_iff_E hy hV Y N fun e => pr_irrefl (e ▸ hp)).2 <| by
      by_cases k : Lt V (tg y)
      · refine .inr ⟨k, e ▸ Y.lt_tg, hp.elim (fun h => .inl ⟨h, up Y.wa h3, up Y.wξ h1, up Y.wπ h2⟩) fun h => .inr (.inr (.inl ⟨?_, e.symm, h.2, up Y.wξ h1⟩))⟩
        rw [h.1]; exact cmp_self _
      · exact .inl k
    obtain rfl | ⟨_, _⟩ := h.cases
    · exact h4
    · cases h with
      | refl => exact h4
      | @next v h hv =>
        have wv := (h.wnf hu).1
        have M := nd hv wv
        have h5 := ar_tg hv wv hV
        refine desc hu wy h hv h4 ((hy.inC _ _).2 (.inr ⟨inC_le Y.wπ N.wa M.wa hu hu h2 (.inr h5) (.inl rfl), inC_le Y.wξ N.wa M.wa hu hu h1 (.inr h5) (.inl rfl),
          inC_le Y.wa N.wa M.wa hu hu h3 (.inr h5) (.inl rfl), hp.elim (fun h => lt_transY Y.wa N.wa M.wa h h5) fun h => h.1 ▸ h5⟩))

/-- `u` 自身が目標のときの代表 -/
theorem VI.virt (hE : Gd ((g, d) :: E)) (hu : WNF u) (hK : K ((g, d) :: E) u) (hd : Lt d u) (ht : isRegTerm u = true ∨ ∃ n, u = .K n) :
    VI ((g, d) :: E) u (fam u .zero g) ∧ tg (fam u .zero g) = u ∧ ar (fam u .zero g) = g := by
  have ⟨wg, hg, hkg, Hd, hs⟩ : WNF g ∧ inC g g d = true ∧ K E g ∧ Hu E d ∧ ∀ e, e ∈ E → Le e.2 d ∧ Le g e.1 := by
    cases hE with | cons h1 _ h2 h3 h4 h5 _ => exact ⟨h1, h2, h3, h4, h5⟩
  have hgg := inC_le wg wg wg Hd.w hu hg (.inl rfl) (.inr hd)
  have hug := inC_le hu wg wg Hd.w hu (K_cons.1 hK).1 (.inl rfl) (.inr hd)
  have hge : ∀ e, e ∈ (g, d) :: E → Le g e.1 := List.forall_mem_cons.2 ⟨.inl rfl, fun e he => (hs e he).2⟩
  have hlo : Node u → Lt (ar u) g := fun hn => (((hn.inC _ _).1 (K_cons.1 hK).1).resolve_left (Lt.asymmY Hd.w hu hd)).2.2.2
  obtain h | ⟨n, rfl⟩ := ht
  · have e : fam u .zero g = .Psi .zero u g := by cases u <;> first | rfl | cases h
    rw [e]
    have hm : Lt .zero (mi u) := zero_lt <| by
      cases u with
      | Om c => nofun
      | Xi n a => exact hu.xi.2.2.1
      | Psi ζ π a => show ζ ≠ .zero; simpa [isRegTerm] using h
      | _ => cases h
    exact ⟨⟨⟨.inr ⟨_, _, _, rfl⟩, wg, .zero, hu⟩, K_cons.2 ⟨hg, hkg⟩, K_zero, hK, hgg, inC_zero _ _, inC_zero _ _, hug, zero_le, hlo, .inr ⟨_, _, _, rfl, h, hm⟩, hge,
      fun _ _ _ e h => by injection e with e; exact (h e.symm).elim, .refl, fun y hy wy e _ _ _ _ => by have := (nd hy wy).lt_tg; rwa [e] at this⟩, rfl, rfl⟩
  · exact ⟨⟨⟨.inl ⟨_, _, rfl⟩, wg, wg, hu⟩, K_cons.2 ⟨hg, hkg⟩, K_cons.2 ⟨hg, hkg⟩, hK, hgg, hgg, hgg, hug, .inl rfl, hlo, .inl ⟨_, _, rfl, hu.k⟩, hge,
      (fun _ _ _ e => by cases e), .refl, fun y hy wy e _ _ _ _ => by have := (nd hy wy).lt_tg; rwa [e] at this⟩, rfl, rfl⟩

/-! ### `w` -/

/-- 見えるようにしたい節点 `w` -/
structure Wn (k : Nat) (E : List (Tm × Tm)) (u w : Tm) : Prop where
  n : Node w
  wf : WNF w
  lt : Lt w u
  K : K E w
  nm : nm w < k
  H : ∀ l, In E u l → Node l → ¬ Lt l w → FS.nm w ≤ FS.nm l

/-- 候補 -/
structure Cd (k : Nat) (E : List (Tm × Tm)) (u w V y : Tm) : Prop where
  n : Node y
  wf : WNF y
  lt : Lt y u
  K : K E y
  nm : nm y < k
  tg : ¬ Lt (tg y) u
  fam : Fam V y
  see : w = .zero ∨ Seen y w

/-- 一段の結果の性質 -/
structure St (k : Nat) (E : List (Tm × Tm)) (u w r : Tm) : Prop where
  wf : WNF r
  lt : Lt r u
  K : K E r
  nm : nm r ≤ k
  vi : VI E u r
  see : w = .zero ∨ Seen r w

/-! ### 近似を直す -/

/-- 近似した項は、それ自身の崩壊の条件を満たす -/
theorem self_inC (hX : WNF X) (hE : Gd E) (hd : ∀ e, e ∈ E → Le e.2 X) (hc : WNF c) (hy : Ap k ((c, X) :: E) c y) :
    ∀ {p}, WNF p → K ((c, X) :: E) p → p.size ≤ y.size → nm p ≤ k → inC p y X = true
  | .zero, _, _, _, _ => inC_zero _ _
  | .one, _, _, _, _ => inC_one _ _
  | .K _, _, _, _, _ => inC_K _ _ _
  | .plus a b, h, h1, h2, h3 => by
    simp only [Tm.size, nm] at h2 h3
    have ⟨h4, h5⟩ := K_plus.1 h1
    rw [inC_plus, self_inC hX hE hd hc hy h.plus.1 h4 (by omega) (by omega), self_inC hX hE hd hc hy h.plus.2.1 h5 (by omega) (by omega)]; rfl
  | .Om a, h, h1, h2, h3 => by
    simp only [Tm.size, nm] at h2 h3
    rw [inC_om]; exact self_inC hX hE hd hc hy h.om.1 (K_om.1 h1) (by omega) (by omega)
  | .Xi n a, h, h1, h2, h3 => by
    by_cases k1 : Lt (.Xi n a) X
    · exact inC_xi_iff.2 (.inl k1)
    have ⟨h4, h5⟩ := K_cons.1 h1
    have h6 := (inC_xi_iff.1 h4).resolve_left k1
    have h7 : K ((c, X) :: E) a := K_cons.2 ⟨h6.1, (K_node (.inl ⟨n, a, rfl⟩) h5 fun e he k2 => k1 (lt_of_lt_of_leY h (hE.wnf e he).2 hX k2 (hd e he))).1⟩
    simp only [Tm.size, nm] at h2 h3
    have wa := h.xi.2.1
    refine inC_xi_iff.2 (.inr ⟨self_inC hX hE hd hc hy wa h7 (by omega) (by omega), ?_⟩)
    obtain h8 | h8 | h8 := triY wa hy.mem.w
    · exact h8
    · subst h8; omega
    · have := hy.up a ⟨wa, h6.2, h7⟩ h8; omega
  | .Psi ξ π a, h, h1, h2, h3 => by
    by_cases k1 : Lt (.Psi ξ π a) X
    · exact inC_psi_iff.2 (.inl k1)
    have ⟨h4, h5⟩ := K_cons.1 h1
    have h6 := (inC_psi_iff.1 h4).resolve_left k1
    have ⟨h9, h10, h11, _⟩ := K_node (.inr ⟨ξ, π, a, rfl⟩) h5 fun e he k2 => k1 (lt_of_lt_of_leY h (hE.wnf e he).2 hX k2 (hd e he))
    have h7 : K ((c, X) :: E) a := K_cons.2 ⟨h6.2.2.1, h11⟩
    simp only [Tm.size, nm] at h2 h3
    have wa := h.psi.aF
    refine inC_psi_iff.2 (.inr ⟨self_inC hX hE hd hc hy h.psi.piF (K_cons.2 ⟨h6.1, h10⟩) (by omega) (by omega),
      self_inC hX hE hd hc hy h.psi.xiF (K_cons.2 ⟨h6.2.1, h9⟩) (by omega) (by omega), self_inC hX hE hd hc hy wa h7 (by omega) (by omega), ?_⟩)
    obtain h8 | h8 | h8 := triY wa hy.mem.w
    · exact h8
    · subst h8; omega
    · have := hy.up a ⟨wa, h6.2.2.2, h7⟩ h8; omega

/-- 直した近似 `t` の性質。`f` なら `w` は別のところに見えている -/
structure Fx (k : Nat) (x w X c y : Tm) (f : Bool) (t : Tm) : Prop where
  wf : WNF t
  lt : Lt t c
  le : nm t ≤ k
  C : ∀ g d, inC y g d = true → (w = .zero ∨ inC w g d = true) → inC t g d = true
  s : inC t t X = true
  see : f = true ∨ sees x w t = true
  up : ∀ q, WNF q → Lt q c → (f = true ∨ sees x w q = true) → (∀ l, l ∈ fr x q → ¬ Lt l w → nm w ≤ nm l) →
    (Lt q (if f then c else cut x w c) → Lt y q → k ≤ nm q) → Lt t q → k ≤ nm q

theorem fix_spec (hx : WNF x) (hc : WNF c) {fl : Bool} (hw : w = .zero ∧ fl = true ∨ Node w ∧ WNF w ∧ Lt w x ∧ Lt w X ∧ nm w ≤ k)
    (h : ∀ c', c' = (if fl then c else cut x w c) → WNF y ∧ Lt y c' ∧ nm y ≤ k ∧ inC y y X = true) : Fx k x w X c y fl (if fl || sees x w y then y else ad w k y) := by
  have ⟨h1, h2, h3, h4⟩ := h _ rfl
  by_cases h5 : fl = true ∨ sees x w y = true
  · rw [ite_eq_left (by simpa only [Bool.or_eq_true] using h5)]
    have h6 : Lt y c := by
      split at h2 <;> rename_i h7
      · exact h2
      · obtain ⟨_, h8⟩ | ⟨hn, ww, _⟩ := hw
        · exact (h7 h8).elim
        · have C := cut_spec hn ww hx hc
          exact lt_of_lt_of_leY h1 C.wf hc h2 C.le
    refine ⟨h1, h6, h3, fun _ _ h _ => h, h4, h5, fun q hq h7 h8 _ h9 h10 => h9 ?_ h10⟩
    split <;> rename_i h11
    · exact h7
    · obtain ⟨_, h12⟩ | ⟨hn, ww, _⟩ := hw
      · exact (h11 h12).elim
      · exact (cut_spec hn ww hx hc).up q hq h7 (h8.resolve_left h11)
  · have hf : ¬ fl = true := fun k => h5 (.inl k)
    rw [ite_eq_right (by simpa only [Bool.or_eq_true] using h5)]
    rw [ite_eq_right hf] at h2
    obtain ⟨_, h8⟩ | ⟨hn, ww, wx, wX, h7⟩ := hw
    · exact (hf h8).elim
    have D := ad_spec hn ww wx h1 h3 h7 (Bool.eq_false_iff.2 fun k => h5 (.inr k))
    refine ⟨D.wf, ad_lt hn ww wx hx hc h1 h3 h7 (Bool.eq_false_iff.2 fun k => h5 (.inr k)) h2, D.le,
      fun g d h h' => D.C g d h (h'.resolve_left hn.ne_zero), D.sf _ _ _ h4 wX fun v _ nv H h => ?_, .inr D.see, fun q hq h8 h9 H h10 h11 => ?_⟩
    · have wv := D.wf.of_mem_subs ‹_›
      exact H _ (nd nv wv).wa nv.size.2.2 h
    · have h9 := h9.resolve_left hf
      by_cases h12 : Lt y q
      · exact h10 (by rw [ite_eq_right hf]; exact (cut_spec hn ww hx hc).up q hq h8 h9) h12
      · exact D.up q hq H h9 h11 h12

/-! ### 新しい節点 -/

theorem WNF_xi (hn : 1 ≤ n) (ha : WNF a) (h0 : a ≠ .zero) (h : inC a a (.K n) = true) : WNF (.Xi n a) := by
  show isNF (.Xi n a) = true
  simp only [isNF, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
  exact ⟨⟨⟨hn, ha⟩, h0⟩, h⟩

theorem mOf_mi (h : isRegTerm x = true) : mOf x = some (mi x) := by cases x <;> first | rfl | cases h

theorem om_lt (hu : WNF u) (h : Ch u (.Om c)) : Lt c u := by
  obtain rfl | ⟨hn, _⟩ := h.cases
  · exact hu.om.2.2
  · have e := node_Om hn hu (h.om hu hn)
    rw [e] at hu ⊢
    exact FWOrder.cx hu

/-- 節点か `K_n` か `Ω_c` -/
def Kd (d : Tm) : Prop := Node d ∨ (∃ n, d = .K n) ∨ ∃ c, d = .Om c

theorem Kd.reg (h : isRegTerm x = true) : Kd x := by
  cases x <;> first | exact .inl (.inl ⟨_, _, rfl⟩) | exact .inl (.inr ⟨_, _, _, rfl⟩) | exact .inr (.inr ⟨_, rfl⟩) | cases h

/-- 目標は、それより大きい引数の `C` に入る -/
theorem tgt_inC (hu : WNF u) (ch : Ch u x) (kx : Kd x) (wy : WNF y) (h5 : Node x → Lt (ar x) y) : inC x y u = true := by
  have wx := (ch.wnf hu).1
  obtain hx | ⟨n, rfl⟩ | ⟨c, rfl⟩ := kx
  · have ⟨c1, c2, c3, _⟩ := ch.parts hu hx
    have X := nd hx wx
    have h5 := h5 hx
    exact (hx.inC _ _).2 (.inr ⟨inC_le X.wπ X.wa wy hu hu c2 (.inr h5) (.inl rfl), inC_le X.wξ X.wa wy hu hu c1 (.inr h5) (.inl rfl),
      inC_le X.wa X.wa wy hu hu c3 (.inr h5) (.inl rfl), h5⟩)
  · exact inC_K _ _ _
  · exact (inC_om _ _ _).trans (inC_of_lt hu wx.om.1 (om_lt hu ch))

theorem Nd.kd (hr : Node r) (wr : WNF r) : Kd (tg r) := by
  obtain ⟨n, a, rfl⟩ | ⟨ξ, π, a, rfl⟩ := hr
  · exact .inr (.inl ⟨n, rfl⟩)
  · exact .reg (isReg_of_tgt wr.psi.tgt)

theorem St_mk (hu : WNF u) (I : VI E u V) (hr : Node r) (wr : WNF r) (e : tg r = tg V) (h1 : K E (ix r)) (h2 : K E (ar r))
    (h3 : inC (ar r) (ar r) u = true) (h4 : inC (ix r) (ar r) u = true) (h5 : Node (tg V) → Lt (ar (tg V)) (ar r)) (h6 : Le (ar r) (ar V)) (h7 : ∀ e, e ∈ E → Lt (ar r) e.1)
    (h8 : pr r V) (h9 : nm r ≤ k) (h10 : w = .zero ∨ Seen r w) : St k E u w r := by
  have R := nd hr wr
  have Ct : inC (tg r) (ar r) u = true := e ▸ tgt_inC hu I.ch (e ▸ Nd.kd hr wr) R.wa h5
  have up {p : Tm} (wp : WNF p) (h : inC p (ar r) u = true) : inC p (ar V) u = true := inC_le wp R.wa I.a hu hu h h6 (.inl rfl)
  have hKt : K E (tg r) := e ▸ I.Kt
  refine ⟨wr, I.bd r hr wr e h8 (up R.wξ h4) (up R.wπ Ct) (up R.wa h3), fun f hf => (hr.inC _ _).2 (.inr ⟨hKt f hf, h1 f hf, h2 f hf, h7 f hf⟩), h9, ?_, h10⟩
  refine ⟨R.vl hr, h2, h1, hKt, h3, h4, inC_le R.wξ R.wξ R.wξ wr R.wπ R.Cξ (.inl rfl) (.inr R.lt_tg), Ct, R.le, e ▸ h5, ?_, fun f hf => .inr (h7 f hf),
    fun ζ x b e _ => by subst e; exact h7, e ▸ I.ch, fun y hy wy e' hp k1 k2 k3 => I.bd y hy wy (e'.trans e) (pr_trans ((nd hy wy).vl hy) (R.vl hr) I.toVl hp h8)
      (up (nd hy wy).wξ k1) (up (nd hy wy).wπ k2) (up (nd hy wy).wa k3)⟩
  obtain ⟨n, a, rfl⟩ | ⟨ξ, π, a, rfl⟩ := hr
  · exact .inl ⟨n, a, rfl, wr.xi.1⟩
  · exact .inr ⟨ξ, π, a, rfl, isReg_of_tgt wr.psi.tgt, wr.psi.mlt⟩

/-! ### 候補の部品 -/

/-- 節点の中に `w` が見えるのは、部品のどれかに見えるとき -/
theorem seen_iff (hr : Node r) (wr : WNF r) (e : tg r = x) (hw : w = .zero ∨ Node w ∧ WNF w) :
    w = .zero ∨ Seen r w ↔ sees x w x = true ∨ sees x w (ix r) = true ∨ sees x w (ar r) = true := by
  subst e
  have R := nd hr wr
  obtain rfl | ⟨hn, ww⟩ := hw
  · simp only [true_or, sees_zero, or_self]
  rw [sees_iff R.wπ ww hn.ne_zero, sees_iff R.wξ ww hn.ne_zero, sees_iff R.wa ww hn.ne_zero]
  constructor
  · rintro (h | ⟨l, h1, h2⟩)
    · exact (hn.ne_zero h).elim
    · obtain h1 | h1 | h1 := (mem_fr_self hr wr).1 h1
      · exact .inr (.inl ⟨l, h1, h2⟩)
      · exact .inl ⟨l, h1, h2⟩
      · exact .inr (.inr ⟨l, h1, h2⟩)
  · rintro (⟨l, h1, h2⟩ | ⟨l, h1, h2⟩ | ⟨l, h1, h2⟩) <;> refine .inr ⟨l, (mem_fr_self hr wr).2 ?_, h2⟩
    · exact .inr (.inl h1)
    · exact .inl h1
    · exact .inr (.inr h1)

/-- 候補 `y` の引数と添字 -/
theorem Cd_parts (hE : Gd E) (hu : WNF u) (hd : ∀ e, e ∈ E → Le e.2 u) (I : VI E u V) (hw : w = .zero ∨ Wn k E u w) (h : Cd k E u w V y) (e : tg y = tg V) (hle : Le (ar y) (ar V)) :
    K E (ix y) ∧ K E (ar y) ∧ inC (ar y) (ar y) u = true ∧ inC (ix y) (ar y) u = true ∧ inC (ix y) (ix y) (tg V) = true ∧
    (Node (tg V) → Lt (ar (tg V)) (ar y)) ∧
    (sees (tg V) w (tg V) = true ∨ sees (tg V) w (ix y) = true ∨ sees (tg V) w (ar y) = true) ∧
    ∀ p, p = ix y ∨ p = ar y → ∀ l, l ∈ fr (tg V) p → ¬ Lt l w → nm w ≤ nm l := by
  have Y := nd h.n h.wf
  have wV := I.t
  have ⟨k1, k2⟩ := K_parts hE h.n h.wf h.K fun f hf => le_transY Y.wa I.a (hE.wnf f hf).1 hle (I.hg f hf)
  have hux := (I.ch.wnf hu).2
  refine ⟨k1, k2, inC_le Y.wa Y.wa Y.wa h.wf hu Y.Ca (.inl rfl) (.inr h.lt), inC_le Y.wξ Y.wξ Y.wa h.wf hu Y.Cξ Y.le (.inr h.lt),
    inC_le Y.wξ Y.wξ Y.wξ h.wf wV Y.Cξ (.inl rfl) (.inr (e ▸ Y.lt_tg)), fun hn => e ▸ ar_tg h.n h.wf (e ▸ hn), ?_, fun p hp l hl hlw => ?_⟩
  · exact (seen_iff h.n h.wf e (hw.imp id fun h => ⟨h.n, h.wf⟩)).1 h.see
  · obtain rfl | hw := hw
    · exact Nat.zero_le _
    have wp : WNF p := hp.elim (· ▸ Y.wξ) (· ▸ Y.wa)
    have kp : K E p := hp.elim (· ▸ k1) (· ▸ k2)
    have h1 : Lt l y := leaf_lt h.n h.wf (by rw [e]; exact hp.elim (fun h => .inl (h ▸ hl)) fun h => .inr (.inr (h ▸ hl)))
    exact hw.H l ⟨wnf_fr wp hl, lt_transY (wnf_fr wp hl) h.wf hu h1 h.lt,
      K_fr hE wV (fun f hf => le_transY (hE.wnf f hf).2 hu wV (hd f hf) hux) wp kp hl⟩ (fr_node hl) hlw

/-! ### 添字と引数の近似 -/

/-- 上限を `w` で切ったもの -/
theorem bound_spec (hx : WNF x) (hw : w = .zero ∨ Wn k E u w) {fl : Bool} (hf : w = .zero → fl = true) (hc : WNF c) (e : a = if fl then c else cut x w c) :
    WNF a ∧ Le a c ∧ (∀ g d, inC c g d = true → inC a g d = true) ∧ ∀ d, inC c c d = true → inC a a d = true := by
  cases h : fl with
  | true => rw [h] at e; subst e; exact ⟨hc, .inl rfl, fun _ _ h => h, fun _ h => h⟩
  | false =>
    rw [h] at e hf
    have hw := hw.resolve_left fun h => Bool.false_ne_true (hf h)
    have C := cut_spec hw.n hw.wf hx hc
    subst e
    exact ⟨C.wf, C.le, C.C, fun d h => inC_args (C.C _ _ h) fun v hv nv h => C.tr _ v (nd nv (C.wf.of_mem_subs hv)).wa nv hv nv.size.2.2 h⟩

theorem fam_reg (h : isRegTerm x = true) : fam x s y = .Psi s x y := by cases x <;> first | rfl | cases h

theorem lo_spec (hE : Gd E) (hu : Hu E u) (hd : ∀ e, e ∈ E → Le e.2 u) (I : VI E u V) (hx : nm (tg V) + nOm (tg V) ≤ k) :
    WNF (lo (tg V)) ∧ K E (lo (tg V)) ∧ inC (lo (tg V)) (lo (tg V)) u = true ∧ nm (lo (tg V)) ≤ k - 1 ∧
      ∀ y, WNF y → ¬ Lt y (lo (tg V)) → Node (tg V) → Lt (ar (tg V)) y := by
  have wx := I.t
  by_cases hn : Node (tg V)
  · have X := nd hn wx
    have e : lo (tg V) = succT (ar (tg V)) := by obtain ⟨_, _, e⟩ | ⟨_, _, _, e⟩ := hn <;> rw [e] <;> rfl
    have e' : nOm (tg V) = 1 := by obtain ⟨_, _, e⟩ | ⟨_, _, _, e⟩ := hn <;> rw [e] <;> rfl
    have ws := succT_WNF X.wa
    have hs := lt_succT (ar (tg V))
    have ⟨k1, k2⟩ := I.ch.K hE.wnf hu.w hu.k hd
    have k3 := (K_node hn k1 fun e he => not_lt_of_leY (hE.wnf e he).2 wx (k2 e he)).2.2.1
    rw [e]
    refine ⟨ws, fun f hf => inC_succT (k3 f hf), inC_succT (inC_le X.wa X.wa ws hu.w hu.w (I.ch.parts hu.w hn).2.2.1 (.inr hs) (.inl rfl)), ?_, fun y hy h _ =>
      lt_of_lt_of_leY X.wa ws hy hs (le_of_not_ltY hy ws h)⟩
    have := nm_succT (x := ar (tg V)); have := nm_ar hn; omega
  · generalize tg V = x at *
    cases x with
    | K n => exact ⟨.one, K_one, inC_one _ _, by simp only [nm, nOm] at hx; simp only [lo, nm]; omega, fun _ _ _ h => (hn h).elim⟩
    | Xi n a => exact (hn (.inl ⟨_, _, rfl⟩)).elim
    | Psi ξ π a => exact (hn (.inr ⟨_, _, _, rfl⟩)).elim
    | _ => exact ⟨.zero, K_zero, inC_zero _ _, Nat.zero_le _, fun _ _ _ h => (hn h).elim⟩

theorem lo_le (hy : Node y) (wy : WNF y) : ¬ Lt (ar y) (lo (tg y)) := by
  have Y := nd hy wy
  by_cases hn : Node (tg y)
  · have e : lo (tg y) = succT (ar (tg y)) := by obtain ⟨_, _, e⟩ | ⟨_, _, _, e⟩ := hn <;> rw [e] <;> rfl
    have X := nd hn Y.wπ
    rw [e]; exact not_lt_of_leY (succT_WNF X.wa) Y.wa (succT_leY X.wa Y.wa (ar_tg hy wy hn))
  · obtain ⟨n, a, rfl⟩ | ⟨ξ, π, a, rfl⟩ := hy
    · exact not_lt_of_leY .one wy.xi.2.1 (one_leY wy.xi.2.1 wy.xi.2.2.1)
    · obtain ⟨c, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h, _⟩ := wy.psi.tgt
      · rw [show tg (.Psi ξ π a) = .Om c from h]; exact not_lt_zero _
      · exact (hn (.inl ⟨_, _, h⟩)).elim
      · exact (hn (.inr ⟨_, _, _, h⟩)).elim

theorem reg_cases (hr : isRegTerm x = true) (wx : WNF x) : (∃ c, x = .Om c) ∨ Node x ∧ ix x ≠ .zero ∧ mi x = ix x := by
  cases x with
  | Om c => exact .inl ⟨c, rfl⟩
  | Xi n a => exact .inr ⟨.inl ⟨_, _, rfl⟩, wx.xi.2.2.1, rfl⟩
  | Psi ζ π a => exact .inr ⟨.inr ⟨_, _, _, rfl⟩, by show ζ ≠ .zero; simpa [isRegTerm] using hr, rfl⟩
  | _ => cases hr

/-- 目標が節点か `Ω_c` のときの添字の範囲 -/
theorem reg_ix (hr : isRegTerm x = true) (wx : WNF x) (hy : Node y) (wy : WNF y) (e : tg y = x) :
    ix x = .zero ∧ ix y = .zero ∧ mi x = .one ∨ Node x ∧ ix x ≠ .zero ∧ Lt (ix y) (ix x) ∧ mi x = ix x := by
  obtain ⟨n, a, rfl⟩ | ⟨ξ, π, a, rfl⟩ := hy
  · subst e; cases hr
  · subst e
    obtain ⟨c, rfl, _⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl, h⟩ := wy.psi.tgt
    · exact .inl ⟨rfl, wy.psiOm.2.2.2.2.2, rfl⟩
    · exact .inr ⟨.inl ⟨_, _, rfl⟩, wx.xi.2.2.1, wy.psi.mlt, rfl⟩
    · exact .inr ⟨.inr ⟨_, _, _, rfl⟩, h, wy.psi.mlt, rfl⟩

variable (HA : ∀ E c, Gd E → Hu E c → c ≠ .zero → Ap (k - 1) E c (A E c))
include HA

/-- 添字の近似 -/
theorem idx_spec (hE : Gd E) (hu : Hu E u) (ku : Kd u) (hd : ∀ e, e ∈ E → Le e.2 u) (hw : w = .zero ∨ Wn k E u w)
    (wx : WNF x) (kx : Kd x) (hux : Le u x) (hx : inC x p u = true) (Kx : K E x)
    (wp : WNF p) (hp : inC p p u = true) (Kp : K E p) (hpe : ∀ e, e ∈ E → Le p e.1)
    (wc : WNF c) (h1 : inC c c x = true) (h2 : inC c p u = true) (h3 : K E c) (h4 : Le c p) {fl : Bool} (hf : w = .zero → fl = true)
    (e : a = if fl then c else cut x w c) (h0 : a ≠ .zero) (es : s = fixw k w x fl (A ((a, x) :: (p, u) :: E) a)) :
    WNF s ∧ Lt s c ∧ nm s ≤ k - 1 ∧ K E s ∧ inC s p u = true ∧ inC s s x = true ∧ (fl = true ∨ sees x w s = true) ∧
      ∀ q, WNF q → Lt q c → (fl = true ∨ sees x w q = true) → K E q → inC q p u = true → inC q q x = true →
        (∀ l, l ∈ fr x q → ¬ Lt l w → nm w ≤ nm l) → Lt s q → k - 1 ≤ nm q := by
  have ⟨wa, a1, a2, a3⟩ := bound_spec wx hw hf wc e
  have G1 : Gd ((p, u) :: E) := .cons wp ku hp Kp hu (fun f hf => ⟨hd f hf, hpe f hf⟩) hE
  have hd1 : ∀ f, f ∈ (p, u) :: E → Le f.2 x := List.forall_mem_cons.2 ⟨hux, fun f hf => le_transY (hE.wnf f hf).2 hu.w wx (hd f hf) hux⟩
  have ka : K ((p, u) :: E) a := K_cons.2 ⟨a2 _ _ h2, fun f hf => a2 _ _ (h3 f hf)⟩
  have hap := le_transY wa wc wp a1 h4
  have G2 : Gd ((a, x) :: (p, u) :: E) := .cons wa kx (a3 _ h1) ka ⟨wx, K_cons.2 ⟨hx, Kx⟩, nofun⟩
    (List.forall_mem_cons.2 ⟨⟨hux, hap⟩, fun f hf => ⟨hd1 f (List.mem_cons_of_mem _ hf), le_transY wa wp (hE.wnf f hf).1 hap (hpe f hf)⟩⟩) G1
  have P := HA _ a G2 ⟨wa, K_cons.2 ⟨a3 _ h1, ka⟩, nofun⟩ h0
  have F := fix_spec (k := k - 1) (X := x) (y := A ((a, x) :: (p, u) :: E) a) wx wc (hw.imp (fun h => ⟨h, hf h⟩) fun h => ⟨h.n, h.wf, lt_of_lt_of_leY h.wf hu.w wx h.lt hux,
    lt_of_lt_of_leY h.wf hu.w wx h.lt hux, by have := h.nm; omega⟩) fun c' e' => by
      rw [e', ← e]; exact ⟨P.mem.w, P.mem.lt, P.le, self_inC wx G1 hd1 wa P P.mem.w P.mem.k (Nat.le_refl _) P.le⟩
  unfold fixw at es
  rw [← es] at F
  have ⟨k1, k2⟩ := K_cons.1 (K_cons.1 P.mem.k).2
  refine ⟨F.wf, F.lt, F.le, fun f hf => F.C _ _ (k2 f hf) (hw.imp id fun h => h.K f hf), F.C _ _ k1 (hw.imp id fun h => inC_of_lt_node h.n h.lt), F.s, F.see,
    fun q hq q1 q2 q3 q4 q5 q6 q7 => F.up q hq q1 q2 q6 (fun q8 q9 => P.up q ⟨hq, by rw [e]; exact q8, K_cons.2 ⟨?_, K_cons.2 ⟨q4, q3⟩⟩⟩ q9) q7⟩
  exact inC_le hq hq wa wx wx q5 (.inr (by rw [e]; exact q8)) (.inl rfl)

/-- 添字だけを下げる段 -/
theorem stepS_spec (hE : Gd E) (hu : Hu E u) (ku : Kd u) (hd : ∀ e, e ∈ E → Le e.2 u) (hw : w = .zero ∨ Wn k E u w)
    (I : VI E u (.Psi ζ x b)) (hx : nm x + nOm x ≤ k) (er : r = stepS A k E u w x b ζ) :
    (r = .zero ∧ ∀ y, Cd k E u w (.Psi ζ x b) y → tg y = x → ar y = b → ¬ Lt (ix y) ζ) ∨
    (St k E u w r ∧ tg r = x ∧ ar r = b ∧ Lt (ix r) ζ ∧ ∀ y, Cd k E u w (.Psi ζ x b) y → tg y = x → ar y = b → Lt (ix y) ζ → Le (ix y) (ix r)) := by
  obtain ⟨_, _, h, _⟩ | ⟨_, _, _, h, hr, hm⟩ := I.tt <;> cases h
  have wx : WNF x := I.t
  have wb : WNF b := I.a
  have hux : Le u x := (I.ch.wnf hu.w).2
  have see0 : w = .zero → (sees x w x || sees x w b) = true := fun h => by subst h; rw [sees_zero]; rfl
  have hQ {y : Tm} (h : Cd k E u w (.Psi ζ x b) y) (e1 : tg y = x) (e2 : ar y = b) := Cd_parts hE hu.w hd I hw h e1 (.inl e2)
  have hQs {y : Tm} (h : Cd k E u w (.Psi ζ x b) y) (e1 : tg y = x) (e2 : ar y = b) : (sees x w x || sees x w b) = true ∨ sees x w (ix y) = true := by
    have ⟨_, _, _, _, _, _, h7, _⟩ := hQ h e1 e2
    rw [e2] at h7
    rw [Bool.or_eq_true]
    exact h7.elim (fun h => .inl (.inl h)) fun h => h.elim .inr fun h => .inl (.inr h)
  unfold stepS at er
  dsimp only at er
  generalize hf : (sees x w x || sees x w b) = fl at *
  generalize ea : (if fl = true then ζ else cut x w ζ) = a at *
  split at er <;> rename_i h0
  · refine .inl ⟨er, fun y hy e1 e2 hl => ?_⟩
    obtain h0 | h0 := h0
    · have h1 := hQs hy e1 e2
      rw [h0] at ea
      split at ea <;> rename_i h2
      · rw [ea] at hl; exact not_lt_zero _ hl
      · have hw := hw.resolve_left fun h => h2 (see0 h)
        have := (cut_spec hw.n hw.wf wx I.i).up _ (nd hy.n hy.wf).wξ hl (h1.resolve_left h2)
        rw [show ix (Tm.Psi ζ x b) = ζ from rfl, ea] at this; exact not_lt_zero _ this
    · have := nm_ar hy.n; have := hy.nm; rw [e2] at *; omega
  · rw [fam_reg hr] at er
    obtain ⟨h1, h2⟩ := not_or.1 h0; clear h0
    have hζ : ζ ≠ .zero := fun h => h1 (by rw [← ea, h]; split <;> rfl)
    have hbe := I.hs ζ x b rfl hζ
    generalize es : fixw k w x fl (A ((a, x) :: (b, u) :: E) a) = s at er
    have ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := idx_spec HA hE hu ku hd hw wx (.reg hr) hux I.Ct I.Kt wb I.Ca I.Ka (fun e he => .inr (hbe e he)) I.i I.Cs I.Ci I.Ki I.le see0
      ea.symm h1 es.symm
    subst er
    have wr : WNF (.Psi s x b) := .mk_psi s1 wx wb hr (inC_le wb wb wb hu.w wx I.Ca (.inl rfl) hux) (inC_le wx wb wb hu.w wx I.Ct (.inl rfl) hux) s6 (mOf_mi hr)
      (lt_transY s1 I.i (by cases x <;> first | exact .one | exact wx.xi.2.1 | exact wx.psi.xiF | cases hr) s2 hm)
    have hn : Node (.Psi s x b) := .inr ⟨_, _, _, rfl⟩
    have := nm_fam (x := x) (s := s) (y := b) (k := k) (by omega) (by omega) hx
    rw [fam_reg hr] at this
    refine .inr ⟨St_mk hu.w I hn wr rfl s4 I.Ka I.Ca s5 I.lo (.inl rfl) hbe (.inr ⟨rfl, s2⟩) this ((seen_iff hn wr rfl (hw.imp id fun h => ⟨h.n, h.wf⟩)).2 ?_), rfl, rfl, s2,
      fun y hy e1 e2 hl => ?_⟩
    · rw [← hf, Bool.or_eq_true] at s7
      exact s7.elim (fun h => h.elim .inl fun h => .inr (.inr h)) fun h => .inr (.inl h)
    · have Y := nd hy.n hy.wf
      refine le_of_not_ltY s1 Y.wξ fun k' => ?_
      have ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hQ hy e1 e2
      rw [e2] at q4
      have := s8 _ Y.wξ hl (hQs hy e1 e2) q1 q4 q5 (q8 _ (.inl rfl)) k'
      have := nm_ix hy.n; have := hy.nm; omega

/-- 引数を下げる段 -/
theorem stepA_spec (hE : Gd E) (hu : Hu E u) (ku : Kd u) (hd : ∀ e, e ∈ E → Le e.2 u) (hw : w = .zero ∨ Wn k E u w)
    (I : VI E u V) (ex : tg V = x) (eb : ar V = b) (hx : nm x + nOm x ≤ k) (er : r = stepA A k E u w x b) :
    (r = .zero ∧ ∀ y, Cd k E u w V y → tg y = x → ¬ Lt (ar y) b) ∨
    (St k E u w r ∧ tg r = x ∧ Lt (ar r) b ∧ ∀ y, Cd k E u w V y → tg y = x → Lt (ar y) b → pr y r ∨ y = r) := by
  subst ex eb
  generalize ex : tg V = x at *
  generalize eb : ar V = b at *
  have wx : WNF x := ex ▸ I.t
  have wb : WNF b := eb ▸ I.a
  have hux : Le u x := ex ▸ (I.ch.wnf hu.w).2
  have hQ {y : Tm} (h : Cd k E u w V y) (e1 : tg y = x) (e2 : Lt (ar y) b) := Cd_parts hE hu.w hd I hw h (e1.trans ex.symm) (.inr (eb.symm ▸ e2))
  rw [ex] at hQ
  have L := lo_spec hE hu hd I (ex.symm ▸ hx)
  rw [ex] at L
  have ⟨l1, l2, l3, l4, l5⟩ := L
  unfold stepA at er
  dsimp only at er
  generalize ec₀ : (if sees x w x = true then ix x else cut x w (ix x)) = c₀ at *
  generalize hf : (sees x w x || c₀ != .zero) = fl at *
  generalize ea : (if fl = true then b else cut x w b) = a at *
  have see0 : w = .zero → fl = true := fun h => by subst h; rw [← hf, sees_zero]; rfl
  -- 候補の引数か、ほかのところに `w` が見える
  have hQs {y : Tm} (h : Cd k E u w V y) (e1 : tg y = x) (e2 : Lt (ar y) b) : fl = true ∨ sees x w (ar y) = true := by
    have ⟨_, _, _, _, _, _, h7, _⟩ := hQ h e1 e2
    have Y := nd h.n h.wf
    by_cases h8 : sees x w x = true
    · left; rw [← hf, h8]; rfl
    obtain h7 | h7 := h7.resolve_left h8
    · obtain ⟨n, c, rfl, _⟩ | ⟨ζ, π, c, rfl, hr, hm⟩ := I.tt
      · obtain ⟨m, p, rfl⟩ | ⟨ξ, π, p, rfl⟩ := h.n
        · exact .inr h7
        · exact (tg_ne_K h.wf n (e1.trans ex.symm)).elim
      · rw [show tg (.Psi ζ π c) = π from rfl] at ex; subst ex
        left
        obtain ⟨_, h9, _⟩ | ⟨hxn, _, h9, _⟩ := reg_ix hr wx h.n h.wf e1
        · refine see0 (Decidable.byContradiction fun h0 => ?_)
          have hw := hw.resolve_left h0
          exact sees_le wx Y.wξ hw.wf h7 (h9 ▸ zero_lt h0)
        · by_cases h0 : w = .zero
          · exact see0 h0
          have hw := hw.resolve_left h0
          have := (cut_spec hw.n hw.wf wx (nd hxn wx).wξ).up _ Y.wξ h9 h7
          rw [ite_eq_right h8] at ec₀
          rw [ec₀] at this
          rw [← hf, Bool.or_eq_true, bne_iff_ne]
          exact .inr fun h => not_lt_zero _ (h ▸ this)
    · exact .inr h7
  have hab {p : Tm} (wp : WNF p) (h1 : Lt p b) (h2 : fl = true ∨ sees x w p = true) : Lt p a := by
    rw [← ea]; split <;> rename_i h3
    · exact h1
    · have hw := hw.resolve_left fun h => h3 (see0 h)
      exact (cut_spec hw.n hw.wf wx wb).up _ wp h1 (h2.resolve_left h3)
  have hp {y : Tm} (h : Cd k E u w V y) (e1 : tg y = x) (h1 : Lt (ar y) b) (h2 : k - 1 ≤ nm (ar y)) : False := by
    have := nm_ar h.n; have := h.nm; omega
  split at er <;> rename_i h0
  · refine .inl ⟨er, fun y hy e1 hl => h0 ?_⟩
    have Y := nd hy.n hy.wf
    exact lt_of_le_of_ltY l1 Y.wa (ea ▸ (bound_spec wx hw see0 wb ea.symm).1) (le_of_not_ltY Y.wa l1 (e1 ▸ lo_le hy.n hy.wf)) (hab Y.wa hl (hQs hy e1 hl))
  have h0 := Decidable.not_not.1 h0
  have ⟨wa, a1, a2, a3⟩ := bound_spec wx hw see0 wb ea.symm
  have ha0 : a ≠ .zero := fun h => not_lt_zero _ (h ▸ h0)
  have hbe : ∀ e, e ∈ E → Le b e.1 := eb ▸ I.hg
  have kb : K E b := eb ▸ I.Ka
  have cb : inC b b u = true := eb ▸ I.Ca
  have ka : K E a := fun f hf => a2 _ _ (kb f hf)
  have G1 : Gd ((a, u) :: E) := .cons wa ku (a3 _ cb) ka hu (fun f hf => ⟨hd f hf, le_transY wa wb (hE.wnf f hf).1 a1 (hbe f hf)⟩) hE
  have P := HA _ a G1 ⟨wa, K_cons.2 ⟨a3 _ cb, ka⟩, nofun⟩ ha0
  have S := self_inC hu.w hE hd wa P P.mem.w P.mem.k (Nat.le_refl _) P.le
  generalize A ((a, u) :: E) a = y₀ at *
  -- 下限で直したもの
  obtain ⟨y₁, e₁, P, S, h1⟩ : ∃ y₁, y₁ = (if Lt y₀ (lo x) then lo x else y₀) ∧ Ap (k - 1) ((a, u) :: E) a y₁ ∧ inC y₁ y₁ u = true ∧ ¬ Lt y₁ (lo x) := by
    refine ⟨_, rfl, ?_⟩
    split <;> rename_i h
    · exact ⟨⟨⟨l1, h0, K_cons.2 ⟨inC_le l1 l1 wa hu.w hu.w l3 (.inr h0) (.inl rfl), l2⟩⟩, l4, fun z hz k => P.up z hz (lt_transY P.mem.w l1 hz.w h k)⟩, l3, Lt.irrefl _⟩
    · exact ⟨P, S, h⟩
  rw [← e₁] at er
  have F := fix_spec (k := k - 1) (X := u) (y := y₁) wx wb (hw.imp (fun h => ⟨h, see0 h⟩) fun h => ⟨h.n, h.wf, lt_of_lt_of_leY h.wf hu.w wx h.lt hux, h.lt, by have := h.nm; omega⟩)
    fun c' e' => by rw [e', ea]; exact ⟨P.mem.w, P.mem.lt, P.le, S⟩
  unfold fixw at er
  generalize (if fl || sees x w y₁ then y₁ else ad w (k - 1) y₁) = y₂ at *
  -- 候補の引数は `y₂` 以下
  have hA {y : Tm} (hy : Cd k E u w V y) (e1 : tg y = x) (hl : Lt (ar y) b) : ¬ Lt y₂ (ar y) := fun k' => by
    have Y := nd hy.n hy.wf
    have ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hQ hy e1 hl
    refine hp hy e1 hl (F.up _ Y.wa hl (hQs hy e1 hl) (q8 _ (.inr rfl)) (fun h2 h3 => P.up _ ⟨Y.wa, ea ▸ h2, K_cons.2 ⟨?_, q2⟩⟩ h3) k')
    exact inC_le Y.wa Y.wa wa hu.w hu.w q3 (.inr (ea ▸ h2)) (.inl rfl)
  split at er <;> rename_i h2
  · exact .inl ⟨er, fun y hy e1 hl => hA hy e1 hl (lt_of_lt_of_leY F.wf l1 (nd hy.n hy.wf).wa h2 (le_of_not_ltY (nd hy.n hy.wf).wa l1 (e1 ▸ lo_le hy.n hy.wf)))⟩
  have ky : K E y₂ := fun f hf => F.C _ _ ((K_cons.1 P.mem.k).2 f hf) (hw.imp id fun h => h.K f hf)
  have hye : ∀ e, e ∈ E → Lt y₂ e.1 := fun f hf => lt_of_lt_of_leY F.wf wb (hE.wnf f hf).1 F.lt (hbe f hf)
  have hlo := l5 y₂ F.wf h2
  have hw' : w = .zero ∨ Node w ∧ WNF w := hw.imp id fun h => ⟨h.n, h.wf⟩
  right
  have fin {r : Tm} (hn : Node r) (wr : WNF r) (e : tg r = x) (e2 : ar r = y₂) (h3 : K E (ix r)) (h4 : inC (ix r) y₂ u = true) (h5 : nm r ≤ k)
      (h6 : sees x w x = true ∨ sees x w (ix r) = true ∨ sees x w y₂ = true) (h7 : ∀ y, Cd k E u w V y → tg y = x → ar y = y₂ → Le (ix y) (ix r)) :
      St k E u w r ∧ tg r = x ∧ Lt (ar r) b ∧ ∀ y, Cd k E u w V y → tg y = x → Lt (ar y) b → pr y r ∨ y = r := by
    refine ⟨St_mk hu.w I hn wr (e.trans ex.symm) h3 (e2 ▸ ky) (e2 ▸ F.s) (e2 ▸ h4) (by rw [ex, e2]; exact hlo) (by rw [e2, eb]; exact .inr F.lt) (e2 ▸ hye)
      (.inl (by rw [e2, eb]; exact F.lt)) h5 ((seen_iff hn wr e hw').2 (e2 ▸ h6)), e, e2 ▸ F.lt, fun y hy e1 hl => ?_⟩
    have Y := nd hy.n hy.wf
    obtain h8 | h8 := le_of_not_ltY F.wf Y.wa (hA hy e1 hl)
    · obtain h9 | h9 := h7 y hy e1 h8
      · exact .inr (node_ext hy.n hn hy.wf wr (e.trans e1.symm) h9 (h8.trans e2.symm))
      · exact .inl (.inr ⟨h8.trans e2.symm, h9⟩)
    · exact .inl (.inl (e2 ▸ h8))
  obtain ⟨n, b', rfl, hn⟩ | ⟨ζ, π, b', rfl, hr, hm⟩ := I.tt
  · subst ex
    have er : r = .Xi n y₂ := er
    subst er
    have wr : WNF (.Xi n y₂) := WNF_xi hn F.wf (fun h => h2 (by rw [h]; exact zero_lt nofun)) (inC_le F.wf F.wf F.wf hu.w wx F.s (.inl rfl) hux)
    refine fin (.inl ⟨_, _, rfl⟩) wr rfl rfl ky F.s (by have := F.le; simp only [nm]; simp only [tg, nm, nOm] at hx; omega) ?_ fun y hy e1 e2 => ?_
    · refine F.see.elim (fun h => .inl ?_) fun h => .inr (.inr h)
      rw [h, Bool.or_eq_true] at hf
      refine hf.resolve_right fun h' => ?_
      rw [← ec₀] at h'
      split at h' <;> cases h'
    · obtain ⟨m, p, rfl⟩ | ⟨ξ, π, p, rfl⟩ := hy.n
      · exact .inl e2
      · exact (tg_ne_K hy.wf n e1).elim
  · rw [show tg (.Psi ζ π b') = π from rfl] at ex; subst ex
    have hk : 1 ≤ k := by have := nm_pos (x := π) (by rintro rfl; cases hr); omega
    have hcx : inC π y₂ u = true := tgt_inC hu.w I.ch (.reg hr) F.wf hlo
    generalize eg : (sees π w π || sees π w y₂) = g at *
    generalize ec' : (if g = true then ix π else c₀) = c' at *
    have hmi : WNF (mi π) := by cases π <;> first | exact .one | exact wx.xi.2.1 | exact wx.psi.xiF | cases hr
    have fin' {s : Tm} (er : r = fam π s y₂) (s1 : WNF s) (s2 : K E s) (s3 : inC s y₂ u = true) (s4 : inC s s π = true) (s5 : Lt s (mi π)) (s6 : nm s + 1 ≤ k)
        (s7 : g = true ∨ sees π w s = true) (s8 : ∀ y, Cd k E u w (.Psi ζ π b') y → tg y = π → ar y = y₂ → Le (ix y) s) :
        St k E u w r ∧ tg r = π ∧ Lt (ar r) b ∧ ∀ y, Cd k E u w (.Psi ζ π b') y → tg y = π → Lt (ar y) b → pr y r ∨ y = r := by
      have h9 := nm_fam (x := π) s6 (by have := F.le; omega : nm y₂ + 1 ≤ k) hx
      rw [← er] at h9
      rw [fam_reg hr] at er
      subst er
      refine fin (r := .Psi s π y₂) (.inr ⟨_, _, _, rfl⟩) (.mk_psi s1 wx F.wf hr (inC_le F.wf F.wf F.wf hu.w wx F.s (.inl rfl) hux) (inC_le wx F.wf F.wf hu.w wx hcx (.inl rfl) hux)
        s4 (mOf_mi hr) s5) rfl rfl s2 s3 h9 ?_ s8
      rw [← eg, Bool.or_eq_true] at s7
      exact s7.elim (fun h => h.elim .inl fun h => .inr (.inr h)) fun h => .inr (.inl h)
    have ec₀' : g = false → c₀ = cut π w (ix π) := fun h => by
      rw [← eg, Bool.or_eq_false_iff] at h
      rw [← ec₀, ite_eq_right (by rw [h.1]; nofun)]
    have see1 : w = .zero → g = true := fun h => by rw [← eg, h, sees_zero]; rfl
    split at er <;> rename_i h3
    · split at er <;> rename_i h4
      · refine fin' er .zero K_zero (inC_zero _ _) (inC_zero _ _) (lt_of_le_of_ltY .zero I.i hmi zero_le hm) (by simp only [nm]; omega) (.inl h4) fun y hy e1 e2 => ?_
        obtain h3 | h3 := h3
        · rw [ite_eq_left h4] at ec'
          obtain ⟨_, h5, _⟩ | ⟨_, h5, _⟩ := reg_ix hr wx hy.n hy.wf e1
          · exact .inl h5
          · exact (h5 (ec'.trans h3)).elim
        · exact (hp hy e1 (e2 ▸ F.lt) (e2 ▸ h3)).elim
      · have hw := hw.resolve_left fun h => h4 (see1 h)
        have h4 := Bool.eq_false_iff.2 h4
        have h5 := h4
        rw [← eg, Bool.or_eq_false_iff] at h5
        have h6 := F.see.resolve_right (by rw [h5.2]; nofun)
        rw [← hf, h5.1, Bool.false_or, bne_iff_ne] at h6
        have h7 : k - 1 ≤ nm y₂ := h3.resolve_left (by rw [← ec', h4]; exact h6)
        have h8 : Node π ∧ ix π ≠ .zero ∧ mi π = ix π := by
          obtain ⟨c, rfl⟩ | h := reg_cases hr wx
          · exact (h6 (ec₀' h4)).elim
          · exact h
        refine fin' er hw.wf hw.K (inC_of_lt_node hw.n hw.lt) (inC_of_lt_node hw.n (lt_of_lt_of_leY hw.wf hu.w wx hw.lt hux))
          (h8.2.2 ▸ cut_lt hw.n hw.wf wx (nd h8.1 wx).wξ (ec₀' h4 ▸ h6)) hw.nm (.inr (sees_self hw.n hw.wf (lt_of_lt_of_leY hw.wf hu.w wx hw.lt hux)))
          fun y hy e1 e2 => (hp hy e1 (e2 ▸ F.lt) (e2 ▸ h7)).elim
    · obtain ⟨h4, h5⟩ := not_or.1 h3; clear h3
      have e : c' = if g = true then ix π else cut π w (ix π) := by
        rw [← ec']; split <;> rename_i h
        · rfl
        · exact ec₀' (Bool.eq_false_iff.2 h)
      have h8 : Node π ∧ ix π ≠ .zero ∧ mi π = ix π := by
        obtain ⟨c, rfl⟩ | h := reg_cases hr wx
        · exact (h4 (e.trans (by split <;> rfl))).elim
        · exact h
      have X := nd h8.1 wx
      have I' := VI.of_ch hE hu.w hu.k hd I.ch h8.1
      have ⟨_, _, _, x4⟩ := I.ch.parts hu.w h8.1
      have h9 := hlo h8.1
      have h10 := lt_of_le_of_ltY X.wξ X.wa F.wf X.le h9
      change r = fam π (fixw k w π g (A ((c', π) :: (y₂, u) :: E) c')) y₂ at er
      generalize es : fixw k w π g (A ((c', π) :: (y₂, u) :: E) c') = s at er
      have ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := idx_spec HA hE hu ku hd hw wx (.reg hr) hux hcx I.Kt F.wf F.s ky (fun e he => .inr (hye e he)) X.wξ
        (inC_le X.wξ X.wξ X.wξ hu.w wx x4 (.inl rfl) hux) (inC_le X.wξ X.wa F.wf hu.w hu.w I'.Ci (.inr h9) (.inl rfl)) I'.Ki (.inr h10) see1 e h4 es.symm
      refine fin' er s1 s4 s5 s6 (h8.2.2 ▸ s2) (by omega) s7 fun y hy e1 e2 => ?_
      have Y := nd hy.n hy.wf
      have hl : Lt (ar y) b := e2 ▸ F.lt
      refine le_of_not_ltY s1 Y.wξ fun k' => ?_
      have ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hQ hy e1 hl
      rw [e2] at q4 q7
      have h11 : Lt (ix y) (ix π) := by
        obtain ⟨h, _⟩ | ⟨_, _, h, _⟩ := reg_ix hr wx hy.n hy.wf e1
        · exact (h8.2.1 h).elim
        · exact h
      have := s8 _ Y.wξ h11 (by rw [← eg, Bool.or_eq_true]; exact q7.elim (fun h => .inl (.inl h)) fun h => h.elim .inr fun h => .inl (.inr h)) q1 q4 q5 (q8 _ (.inl rfl)) k'
      have := nm_ix hy.n; have := hy.nm; omega

end CompactOCF.FS
