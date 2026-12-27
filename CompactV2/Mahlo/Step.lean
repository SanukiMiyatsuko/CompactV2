import CompactV2.Mahlo.Into

/-! `phi` が標準形を標準形に写し（`wnf_phi`）、順序と `C` への所属を保つこと（`phi_lt`・`inC_phi`）。

大きさ `s` 以下の項で像が標準形であることから、同じ範囲で順序と所属が保たれることを大きさの和の帰納で示し
（`ci`）、それを使って大きさ `s + 1` の項の像が標準形であることを示す。 -/

namespace CompactOCF.W

open Tm

local notation a " <ₘ " b => MahloOCF.Lt a b
local notation "Mw" => MahloOCF.WNF
local notation "MNd" => MahloOCF.V.Nd

/-- 節点の像の添字 -/
def mix : MahloOCF.Tm → Tm
  | .Xi _ _ => .one
  | _ => .zero

theorem phi_node {x : MahloOCF.Tm} (hx : MahloOCF.V.Node x) :
    phi x = .Psi (mix x) (phi (MahloOCF.V.tg x)) (snoc w0 (phi (MahloOCF.V.ar x))) := by
  rcases hx with ⟨n, a, rfl⟩ | ⟨p, a, rfl⟩ <;> rfl

theorem phi_ne {a : MahloOCF.Tm} (h : a ≠ .zero) : phi a ≠ .zero := by
  cases a <;> first | exact absurd rfl h | (intro e; cases e)

theorem phi_prin {a : MahloOCF.Tm} (h : MahloOCF.isPrincipal a = true) : isPrincipal (phi a) = true := by
  cases a <;> first | rfl | cases h

theorem summands_phi : ∀ {t : MahloOCF.Tm}, summands (phi t) = (MahloOCF.summands t).map phi
  | .zero => rfl
  | .plus a b => by rw [phi, summands_plus, MahloOCF.summands_plus, List.map_cons, summands_phi]
  | .M _ | .Om _ | .Xi _ _ | .Psi _ _ => rfl

/-- 像が標準形なら、主要項の像は `ω` より大きい -/
theorem w0_lt_phi {x : MahloOCF.Tm} (hp : MahloOCF.isPrincipal x = true) (h : WNF (phi x)) : Lt w0 (phi x) := by
  have key : ∀ {x p t}, WNF (.Psi x p (snoc w0 t)) → Lt w0 (.Psi x p (snoc w0 t)) := fun h => w0_lt h (snoc_ne_zero rfl _)
  cases x with
  | zero => cases hp
  | plus _ _ => cases hp
  | M n => exact w0_lt h (by cases n <;> (intro e; cases e))
  | Om a =>
    refine lt_of_lt_of_leY WNF.w0 .om_one h (lt_psi_om_self _ _) ?_
    exact le_om_of_leY .one h.om.1 (one_leY h.om.1 (snoc_ne_zero rfl _))
  | Xi n a => exact key h
  | Psi p a => exact key h

theorem big_phi {w : Tm} (ww : WNF w) (hw : isPrincipal w = true) (h : Le w w0) {t : MahloOCF.Tm} (ht : Mw t)
    (H : WNF (phi t)) : Big w (phi t) := by
  refine ⟨H, fun y hy => ?_⟩
  have h1 := summands_WNF _ H y hy
  rw [summands_phi, List.mem_map] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  rw [← cmp_principal hw h1.2]
  exact lt_of_le_of_ltY ww WNF.w0 h1.1 h (w0_lt_phi (MahloOCF.summands_WNF t ht x hx).2 h1.1)

theorem ones_lt_snoc (n : Nat) {t : MahloOCF.Tm} (ht : Mw t) (H : WNF (phi t)) : Lt (ones n) (snoc w0 (phi t)) := by
  have B := big_phi .one rfl (.inr one_lt_w0) ht H
  have : ∃ y ys, summands (snoc w0 (phi t)) = y :: ys ∧ cmpP .one y = .lt := by
    rw [summands_snoc rfl]
    cases h : summands (phi t) with
    | nil => exact ⟨w0, [], rfl, (lt_principal_iff rfl rfl).1 one_lt_w0⟩
    | cons y ys => exact ⟨y, ys ++ [w0], rfl, B.2 y (by rw [h]; exact List.mem_cons_self)⟩
  obtain ⟨y, ys, h1, h2⟩ := this
  unfold Lt
  rw [cmp_eq, summands_ones, h1, List.replicate_succ, cmpList_cons_cons_ne _ _ (by rw [h2]; decide), h2]

theorem inC_mu' (n : Nat) {t : MahloOCF.Tm} (ht : Mw t) (H : WNF (phi t)) (d : Tm) : inC (mu n) (snoc w0 (phi t)) d = true :=
  inC_mu n (ones_lt_snoc _ ht H) (ones_lt_snoc _ ht H)

/-- 大きさ `s` 以下の項では像が標準形 -/
def Ws (s : Nat) : Prop := ∀ a, Mw a → a.size ≤ s → WNF (phi a)

/-- 像はどれも `X` より小さい -/
theorem phi_lt_X3 {s : Nat} (hW : Ws s) : ∀ {t}, Mw t → t.size ≤ s → Lt (phi t) X3
  | .zero, _, _ => zero_lt (by intro e; cases e)
  | .M n, h, _ => (nd (.psi _ _ _) (WNF.mu h.M)).lt_tg
  | .plus a b, h, hs => (lt_plus_prin_iffY (hW _ h hs) rfl).2 (phi_lt_X3 hW h.plus.1 (by simp only [MahloOCF.Tm.size] at hs; omega))
  | .Om a, h, hs => by
    simp only [MahloOCF.Tm.size] at hs
    rw [phi, snoc_one]
    exact (lt_om_OFG (.inl ⟨_, _, rfl⟩)).2 (succT_lt_OF (.inl ⟨_, _, rfl⟩) (hW _ h.om.1 (by omega)) .X3 (phi_lt_X3 hW h.om.1 (by omega)))
  | .Xi n a, h, hs => lt_transY (hW _ h hs) (.mu h.xi.1) .X3 (nd (.psi _ _ _) (hW _ h hs)).lt_tg (nd (.psi _ _ _) (WNF.mu h.xi.1)).lt_tg
  | .Psi p a, h, hs => by
    have hp := h.psi.piF
    have h1 : p.size ≤ s := by simp only [MahloOCF.Tm.size] at hs; omega
    exact lt_transY (hW _ h hs) (hW _ hp h1) .X3 (nd (.psi _ _ _) (hW _ h hs)).lt_tg (phi_lt_X3 hW hp h1)

/-- 大きさが `s` 以下で、和が `N` 未満の範囲での主張 -/
structure CI (s N : Nat) : Prop where
  C : ∀ a b, Mw a → Mw b → a.size ≤ s → b.size ≤ s → a.size + b.size < N → (a <ₘ b) → Lt (phi a) (phi b)
  I : ∀ a g d, Mw a → Mw g → Mw d → a.size ≤ s → g.size ≤ s → d.size ≤ s → a.size + g.size < N →
    a.size + d.size < N → inC (phi a) (snoc w0 (phi g)) (phi d) = MahloOCF.inC a g d

section
variable {s N : Nat} (hW : Ws s) (H : CI s N)
include hW H

theorem CI.iff {a b : MahloOCF.Tm} (ha : Mw a) (hb : Mw b) (sa : a.size ≤ s) (sb : b.size ≤ s) (h : a.size + b.size < N) :
    Lt (phi a) (phi b) ↔ (a <ₘ b) := by
  refine ⟨fun k => ?_, H.C a b ha hb sa sb h⟩
  rcases MahloOCF.triY ha hb with e | e | e
  · exact e
  · rw [e] at k; exact absurd k (Lt.irrefl _)
  · exact absurd k (Lt.asymmY (hW b hb sb) (hW a ha sa) (H.C b a hb ha sb sa (by omega) e))

omit hW in
theorem CI.le {a b : MahloOCF.Tm} (ha : Mw a) (hb : Mw b) (sa : a.size ≤ s) (sb : b.size ≤ s) (h : a.size + b.size < N)
    (k : MahloOCF.Le a b) : Le (phi a) (phi b) := k.imp (congrArg phi) (H.C a b ha hb sa sb h)

theorem CI.sn {w : Tm} (ww : WNF w) (hw : isPrincipal w = true) (hl : Le w w0) {a b : MahloOCF.Tm} (ha : Mw a) (hb : Mw b)
    (sa : a.size ≤ s) (sb : b.size ≤ s) (h : a.size + b.size < N) (k : a <ₘ b) : Lt (snoc w (phi a)) (snoc w (phi b)) :=
  snoc_lt hw (big_phi ww hw hl hb (hW b hb sb)) (H.C a b ha hb sa sb h k)

/-- 節点どうし -/
theorem CI.node {x y : MahloOCF.Tm} (hx : MahloOCF.V.Node x) (hy : MahloOCF.V.Node y) (wx : Mw x) (wy : Mw y)
    (sx : x.size ≤ s) (sy : y.size ≤ s) (hN : x.size + y.size ≤ N) (h : x <ₘ y) : Lt (phi x) (phi y) := by
  have X := MahloOCF.V.nd hx wx
  have Y := MahloOCF.V.nd hy wy
  have x1 := hx.size
  have y1 := hy.size
  have wpx := hW x wx sx
  have wpy := hW y wy sy
  have ex := phi_node hx
  have ey := phi_node hy
  have nx : Node (phi x) := by rw [ex]; exact .psi _ _ _
  have ny : Node (phi y) := by rw [ey]; exact .psi _ _ _
  have hix : ∀ x g d, inC (mix x) g d = true := fun x g d => by cases x <;> first | exact inC_one _ _ | exact inC_zero _ _
  have ww := WNF.w0
  have hne : phi x ≠ phi y := by
    rw [ex, ey]
    intro e
    injection e with e1 e2 e3
    have t1 : MahloOCF.V.tg x = MahloOCF.V.tg y := by
      rcases MahloOCF.triY X.wπ Y.wπ with k | k | k
      · have := H.C _ _ X.wπ Y.wπ (by omega) (by omega) (by omega) k
        rw [e2] at this; exact absurd this (Lt.irrefl _)
      · exact k
      · have := H.C _ _ Y.wπ X.wπ (by omega) (by omega) (by omega) k
        rw [e2] at this; exact absurd this (Lt.irrefl _)
    have t2 : MahloOCF.V.ar x = MahloOCF.V.ar y := by
      rcases MahloOCF.triY X.wa Y.wa with k | k | k
      · have := CI.sn hW H ww rfl (.inl rfl) X.wa Y.wa (by omega) (by omega) (by omega) k
        rw [e3] at this; exact absurd this (Lt.irrefl _)
      · exact k
      · have := CI.sn hW H ww rfl (.inl rfl) Y.wa X.wa (by omega) (by omega) (by omega) k
        rw [e3] at this; exact absurd this (Lt.irrefl _)
    rw [MahloOCF.V.node_ext hx hy wx wy t2 t1] at h
    exact MahloOCF.Lt.irrefl _ h
  refine (lt_iff_E nx ny (nd nx wpx) (nd ny wpy) hne).2 ?_
  have q1 : tg (phi x) = phi (MahloOCF.V.tg x) := by rw [ex]; rfl
  have q2 : tg (phi y) = phi (MahloOCF.V.tg y) := by rw [ey]; rfl
  have q3 : ar (phi x) = snoc w0 (phi (MahloOCF.V.ar x)) := by rw [ex]; rfl
  have q4 : ar (phi y) = snoc w0 (phi (MahloOCF.V.ar y)) := by rw [ey]; rfl
  have q5 : ix (phi x) = mix x := by rw [ex]; rfl
  have q6 : ix (phi y) = mix y := by rw [ey]; rfl
  unfold E
  rw [q1, q2, q3, q4, q5, q6, CI.iff hW H wy X.wπ sy (by omega) (by omega)]
  rcases MahloOCF.V.lt_cases hy X Y h with k | ⟨k1, k2, k⟩
  · exact .inl k
  refine .inr ⟨k1, H.C _ _ wx Y.wπ sx (by omega) (by omega) k2, ?_⟩
  rcases k with ⟨k3, k4, k5⟩ | ⟨k3, k4⟩ | ⟨k3, k4⟩
  · refine .inl ⟨CI.sn hW H ww rfl (.inl rfl) X.wa Y.wa (by omega) (by omega) (by omega) k3, ?_, hix _ _ _, ?_⟩
    · rw [inC_snoc (inC_w0 (snoc_ne_zero rfl _)), H.I _ _ _ X.wa Y.wa wy (by omega) (by omega) sy (by omega) (by omega)]; exact k4
    · rw [H.I _ _ _ X.wπ Y.wa wy (by omega) (by omega) sy (by omega) (by omega)]; exact k5
  · refine .inr (.inl ⟨ne_gt_of_le ?_, fun c => k4 ?_⟩)
    · exact k3.imp (congrArg fun t => snoc w0 (phi t)) (CI.sn hW H ww rfl (.inl rfl) Y.wa X.wa (by omega) (by omega) (by omega))
    · rw [inC_snoc (inC_w0 (snoc_ne_zero rfl _)), H.I _ _ _ Y.wa X.wa wx (by omega) (by omega) sx (by omega) (by omega),
        H.I _ _ _ Y.wπ X.wa wx (by omega) (by omega) sx (by omega) (by omega)] at c
      exact ⟨c.1, c.2.2⟩
  · rw [MahloOCF.V.node_ext hx hy wx wy k3 k4] at h
    exact absurd h (MahloOCF.Lt.irrefl _)


/-- 主要項どうし -/
theorem CI.prin {x y : MahloOCF.Tm} (hx : MahloOCF.isPrincipal x = true) (hy : MahloOCF.isPrincipal y = true) (wx : Mw x) (wy : Mw y)
    (sx : x.size ≤ s) (sy : y.size ≤ s) (hN : x.size + y.size ≤ N) (h : x <ₘ y) : Lt (phi x) (phi y) := by
  have w1 := hW x wx sx
  have w2 := hW y wy sy
  have o1 : Le .one w0 := .inr one_lt_w0
  have kind : ∀ {z : MahloOCF.Tm}, MahloOCF.isPrincipal z = true → (∃ m, z = .M m) ∨ (∃ c, z = .Om c) ∨ MahloOCF.V.Node z := by
    intro z hz
    cases z with
    | zero => cases hz
    | plus _ _ => cases hz
    | M m => exact .inl ⟨m, rfl⟩
    | Om c => exact .inr (.inl ⟨c, rfl⟩)
    | Xi n a => exact .inr (.inr (.inl ⟨_, _, rfl⟩))
    | Psi p a => exact .inr (.inr (.inr ⟨_, _, rfl⟩))
  have nodeK : ∀ {z}, MahloOCF.V.Node z → Mw z → WNF (phi z) → (MahloOCF.IsOF z ∧ IsOF (phi z)) ∨ ∃ c b, z = .Psi (.Om c) b := by
    rintro z (⟨n, a, rfl⟩ | ⟨p, a, rfl⟩) wz w
    · exact .inl ⟨.inl ⟨_, _, rfl⟩, .inr ⟨_, _, _, rfl, w, fun c e => by cases e⟩⟩
    · rcases wz.psi_shape with rfl | ⟨c, rfl, -⟩ | ⟨n, d, rfl⟩
      · exact .inr ⟨_, _, rfl⟩
      · exact .inr ⟨_, _, rfl⟩
      · exact .inl ⟨.inr ⟨_, _, _, rfl⟩, .inr ⟨_, _, _, rfl, w, fun c e => by cases e⟩⟩
  have ofM : ∀ {n}, Mw (.M n) → IsOF (mu n) := fun hn => .inr ⟨_, _, _, rfl, .mu hn.M, fun c e => by cases e⟩
  -- `Ω_c` の像
  have omW : ∀ {c}, Mw (.Om c) → c.size + 1 ≤ s → WNF (phi c) ∧ phi (.Om c) = .Om (succT (phi c)) ∧ WNF (succT (phi c)) := fun wc hs =>
    have k := hW _ wc.om.1 (by omega)
    ⟨k, by rw [phi, snoc_one], succT_WNF k⟩
  have omL : ∀ {c z}, Mw (.Om c) → c.size + 1 ≤ s → WNF z → IsOF z → Lt (phi c) z → Lt (phi (.Om c)) z := fun wc hs wz hz k => by
    have ⟨k1, k2, k3⟩ := omW wc hs
    rw [k2]; exact (lt_om_OFG hz).2 (succT_lt_OF hz k1 wz k)
  have omR : ∀ {c z}, Mw (.Om c) → c.size + 1 ≤ s → WNF z → IsOF z → Le z (phi c) → Lt z (phi (.Om c)) := fun wc hs wz hz k => by
    have ⟨k1, k2, k3⟩ := omW wc hs
    rw [k2]; exact (lt_OF_omG hz wz k3).2 (lt_of_le_of_ltY wz k1 k3 k (lt_succT _))
  have sn1 : ∀ {a b : MahloOCF.Tm}, Mw a → Mw b → a.size ≤ s → b.size ≤ s → a.size + b.size < N → (a <ₘ b) → Lt (snoc .one (phi a)) (snoc .one (phi b)) :=
    fun ha hb sa sb hs k => CI.sn hW H .one rfl o1 ha hb sa sb hs k
  rcases kind hx with ⟨m, rfl⟩ | ⟨c, rfl⟩ | nx <;> rcases kind hy with ⟨k, rfl⟩ | ⟨d, rfl⟩ | ny
  · -- `M_m < M_k`
    have hk := (MahloOCF.lt_M_iffY wx wy.M).1 h
    simp only [MahloOCF.lev] at hk
    have wm := WNF.mu wx.M
    have wk := WNF.mu wy.M
    refine (lt_iff_E (.psi _ _ _) (.psi _ _ _) (nd (.psi _ _ _) wm) (nd (.psi _ _ _) wk) fun e => ?_).2
      (.inr ⟨(nd (.psi _ _ _) wk).lt_tg, (nd (.psi _ _ _) wm).lt_tg, .inl ⟨lt_ones (by omega), inC_ones _ _ _, inC_ones _ _ _, inC_X3 (lt_ones (by omega))⟩⟩)
    have : Lt (ones (m + 2)) (ones (k + 2)) := lt_ones (by omega)
    injection e with _ _ e
    rw [e] at this
    exact absurd this (Lt.irrefl _)
  · -- `M_m < Ω_d`
    simp only [MahloOCF.Tm.size] at sx sy hN
    refine omR wy sy w1 (ofM wx) (CI.le H wx wy.om.1 sx (by omega) (by simp only [MahloOCF.Tm.size]; omega) ?_)
    refine MahloOCF.le_of_not_ltY wy.om.1 wx fun k => ?_
    have h1 := (MahloOCF.lt_M_iffY wy.om.1 wx.M).1 k
    have h2 := MahloOCF.lev_le_of_lt_gen h
    have := wx.M
    simp only [MahloOCF.lev] at h2; omega
  · -- `M_m < y`
    have Y := MahloOCF.V.nd ny wy
    have ys := ny.size
    simp only [MahloOCF.Tm.size] at sx hN
    have k1 := H.C _ _ wx Y.wπ sx (by omega) (by simp only [MahloOCF.Tm.size]; omega) (MahloOCF.transY wx wy Y.wπ h Y.lt_tg)
    have ey := phi_node ny
    rw [ey] at w2 ⊢
    have k3 := ones_lt_snoc (m + 2) Y.wa (hW _ Y.wa (by omega))
    refine (lt_iff_E (.psi _ _ _) (.psi _ _ _) (nd (.psi _ _ _) w1) (nd (.psi _ _ _) w2) fun e => ?_).2 ?_
    · injection e with _ _ e
      change ones (m + 2) = _ at e
      rw [← e] at k3; exact Lt.irrefl _ k3
    · refine .inr ⟨?_, k1, .inl ⟨k3, inC_ones _ _ _, inC_ones _ _ _, inC_X3 (ones_lt_snoc _ Y.wa (hW _ Y.wa (by omega)))⟩⟩
      rw [← ey]; exact phi_lt_X3 hW wy sy
  · -- `Ω_c < M_k`
    simp only [MahloOCF.Tm.size] at sx sy hN
    refine omL wx sx w2 (ofM wy) (H.C _ _ wx.om.1 wy (by omega) sy (by simp only [MahloOCF.Tm.size]; omega) ?_)
    have h1 := (MahloOCF.lt_M_iffY wx wy.M).1 h
    simp only [MahloOCF.lev] at h1
    exact (MahloOCF.lt_M_iffY wx.om.1 wy.M).2 (by omega)
  · -- `Ω_c < Ω_d`
    simp only [MahloOCF.Tm.size] at sx sy hN
    have ⟨_, _, _⟩ := omW wx sx
    have ⟨_, _, _⟩ := omW wy sy
    exact (lt_om_iffY (by rw [snoc_one]; assumption) (by rw [snoc_one]; assumption)).2
      (sn1 wx.om.1 wy.om.1 (by omega) (by omega) (by omega) (MahloOCF.lt_om_iffG.1 h))
  · -- `Ω_c < y`
    simp only [MahloOCF.Tm.size] at sx hN
    rcases nodeK ny wy w2 with ⟨k1, k2⟩ | ⟨d, b, rfl⟩
    · exact omL wx sx w2 k2 (H.C _ _ wx.om.1 wy (by omega) sy (by omega) ((MahloOCF.lt_om_OFG k1 wy).1 h))
    · simp only [MahloOCF.Tm.size] at sy hN
      exact (lt_om_psiY w2).2 (sn1 wx.om.1 wy.psi.piF.om.1 (by omega) (by omega) (by omega) (MahloOCF.lt_om_psiOmG.1 h))
  · -- `x < M_k`
    have X := MahloOCF.V.nd nx wx
    have xs := nx.size
    simp only [MahloOCF.Tm.size] at sy hN
    have k1 := CI.le H X.wπ wy (by omega) sy (by simp only [MahloOCF.Tm.size]; omega) (MahloOCF.V.lt_M_node wy.M X h)
    have k2 : Lt (phi x) (phi (MahloOCF.V.tg x)) := by
      rw [phi_node nx] at w1 ⊢; exact (nd (.psi _ _ _) w1).lt_tg
    exact lt_of_lt_of_leY w1 (hW _ X.wπ (by omega)) w2 k2 k1
  · -- `x < Ω_d`
    simp only [MahloOCF.Tm.size] at sy hN
    have G := MahloOCF.goodYL (MahloOCF.wnf_list2 wx wy.om.1)
    rcases nodeK nx wx w1 with ⟨k1, k2⟩ | ⟨c, b, rfl⟩
    · exact omR wy sy w1 k2 (.inr (H.C _ _ wx wy.om.1 sx (by omega) (by omega)
        ((G.lt_OF_omS k1 (MahloOCF.mem_subsL_self (by simp)) (MahloOCF.mem_subsL_self (by simp))).1 h)))
    · simp only [MahloOCF.Tm.size] at sx hN
      have ⟨_, k2, k3⟩ := omW wy sy
      rw [k2]
      refine (lt_psi_omY w1 k3).2 ?_
      rw [← snoc_one]
      exact ((G.lt_psiOm_omS (MahloOCF.mem_subsL_self (by simp)) (MahloOCF.mem_subsL_self (by simp))).1 h).imp
        (congrArg fun t => snoc .one (phi t)) (sn1 wx.psi.piF.om.1 wy.om.1 (by omega) (by omega) (by omega))
  · exact CI.node hW H nx ny wx wy sx sy hN h

/-! ### 和と所属 -/

omit hW H in
theorem cmpList_phi : ∀ {l1 l2 : List MahloOCF.Tm},
    (∀ x, x ∈ l1 → ∀ y, y ∈ l2 → MahloOCF.cmpP x y = .lt → cmpP (phi x) (phi y) = .lt) →
    (∀ x, x ∈ l1 → ∀ y, y ∈ l2 → MahloOCF.cmpP x y = .eq → x = y) →
    MahloOCF.cmpList l1 l2 = .lt → cmpList (l1.map phi) (l2.map phi) = .lt
  | [], [], _, _, h => by rw [MahloOCF.cmpList_nil_nil] at h; cases h
  | [], y :: ys, _, _, _ => cmpList_nil_cons _ _
  | _ :: _, [], _, _, h => by rw [MahloOCF.cmpList_cons_nil] at h; cases h
  | x :: xs, y :: ys, h1, h2, h => by
    rw [List.map_cons, List.map_cons]
    rcases MahloOCF.cmpList_lt_cases h with e | ⟨e, h⟩
    · have := h1 x List.mem_cons_self y List.mem_cons_self e
      rw [cmpList_cons_cons_ne _ _ (by rw [this]; decide), this]
    · rw [h2 x List.mem_cons_self y List.mem_cons_self e, cmpList_cons_cons_eq _ _ (cmpP_self _)]
      exact cmpList_phi (fun x hx y hy => h1 x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
        (fun x hx y hy => h2 x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)) h

theorem CI.stepC {a b : MahloOCF.Tm} (ha : Mw a) (hb : Mw b) (sa : a.size ≤ s) (sb : b.size ≤ s) (hN : a.size + b.size ≤ N)
    (h : a <ₘ b) : Lt (phi a) (phi b) := by
  unfold Lt
  rw [cmp_eq, summands_phi, summands_phi]
  unfold MahloOCF.Lt at h
  rw [MahloOCF.cmp_eq] at h
  refine cmpList_phi (fun x hx y hy k => ?_) (fun x hx y hy k => ?_) h
  · have ⟨x1, x2⟩ := MahloOCF.summands_WNF a ha x hx
    have ⟨y1, y2⟩ := MahloOCF.summands_WNF b hb y hy
    have := MahloOCF.size_le_of_mem_summands a x hx
    have := MahloOCF.size_le_of_mem_summands b y hy
    exact (lt_principal_iff (phi_prin x2) (phi_prin y2)).1
      (CI.prin hW H x2 y2 x1 y1 (by omega) (by omega) (by omega) ((MahloOCF.lt_principal_iff x2 y2).2 k))
  · have ⟨x1, x2⟩ := MahloOCF.summands_WNF a ha x hx
    have ⟨y1, y2⟩ := MahloOCF.summands_WNF b hb y hy
    exact MahloOCF.eqY x1 y1 (by rw [MahloOCF.cmp_principal x2 y2]; exact k)

theorem CI.stepI : ∀ {a g d : MahloOCF.Tm}, Mw a → Mw g → Mw d → a.size ≤ s → g.size ≤ s → d.size ≤ s → a.size + g.size ≤ N →
    a.size + d.size ≤ N → inC (phi a) (snoc w0 (phi g)) (phi d) = MahloOCF.inC a g d := by
  intro a g d ha hg hd sa sg sd h1 h2
  have node : MahloOCF.V.Node a → inC (phi a) (snoc w0 (phi g)) (phi d) = MahloOCF.inC a g d := fun na => by
    have A := MahloOCF.V.nd na ha
    have as := na.size
    have ea := phi_node na
    have hH : CI s (N + 1) → (Lt (phi a) (phi d) ↔ (a <ₘ d)) := fun H' => CI.iff hW H' ha hd sa sd (by omega)
    have e1 : Lt (phi a) (phi d) ↔ (a <ₘ d) := by
      refine ⟨fun k => ?_, CI.stepC hW H ha hd sa sd h2⟩
      rcases MahloOCF.triY ha hd with e | e | e
      · exact e
      · rw [e] at k; exact absurd k (Lt.irrefl _)
      · exact absurd k (Lt.asymmY (hW d hd sd) (hW a ha sa) (CI.stepC hW H hd ha sd sa (by omega) e))
    have e2 : Lt (snoc w0 (phi (MahloOCF.V.ar a))) (snoc w0 (phi g)) ↔ (MahloOCF.V.ar a <ₘ g) := by
      have S : ∀ {u v : MahloOCF.Tm}, Mw u → Mw v → u.size ≤ s → v.size ≤ s → u.size + v.size < N → (u <ₘ v) →
        Lt (snoc w0 (phi u)) (snoc w0 (phi v)) := fun hu hv su sv hs k => CI.sn hW H WNF.w0 rfl (.inl rfl) hu hv su sv hs k
      refine ⟨fun k => ?_, S A.wa hg (by omega) sg (by omega)⟩
      rcases MahloOCF.triY A.wa hg with e | e | e
      · exact e
      · rw [e] at k; exact absurd k (Lt.irrefl _)
      · have B := fun {t} (ht : Mw t) (hs : t.size ≤ s) => wnf_snoc WNF.w0 rfl (big_phi WNF.w0 rfl (.inl rfl) ht (hW t ht hs))
        exact absurd k (Lt.asymmY (B hg sg) (B A.wa (by omega)) (S hg A.wa sg (by omega) (by omega) e))
    have n' : Node (phi a) := by rw [ea]; exact .psi _ _ _
    have hix : ∀ x g d, inC (mix x) g d = true := fun x g d => by cases x <;> first | exact inC_one _ _ | exact inC_zero _ _
    rw [Bool.eq_iff_iff, n'.inC, na.inC, e1]
    have q1 : tg (phi a) = phi (MahloOCF.V.tg a) := by rw [ea]; rfl
    have q3 : ar (phi a) = snoc w0 (phi (MahloOCF.V.ar a)) := by rw [ea]; rfl
    have q5 : ix (phi a) = mix a := by rw [ea]; rfl
    rw [q1, q3, q5, hix, inC_snoc (inC_w0 (snoc_ne_zero rfl _)), e2, H.I _ _ _ A.wπ hg hd (by omega) sg sd (by omega) (by omega),
      H.I _ _ _ A.wa hg hd (by omega) sg sd (by omega) (by omega)]
    simp only [true_and]
  cases a with
  | zero => rw [phi, inC_zero, MahloOCF.inC_zero]
  | M n => rw [MahloOCF.inC_M]; exact inC_mu' n hg (hW g hg sg) _
  | plus a b =>
    simp only [MahloOCF.Tm.size] at sa h1 h2
    rw [phi, inC_plus, MahloOCF.inC_plus, H.I _ _ _ ha.plus.1 hg hd (by omega) sg sd (by omega) (by omega),
      H.I _ _ _ ha.plus.2.1 hg hd (by omega) sg sd (by omega) (by omega)]
  | Om c =>
    simp only [MahloOCF.Tm.size] at sa h1 h2
    rw [phi, inC_om, MahloOCF.inC_om, inC_snoc (inC_one _ _), H.I _ _ _ ha.om.1 hg hd (by omega) sg sd (by omega) (by omega)]
  | Xi n a => exact node (.inl ⟨_, _, rfl⟩)
  | Psi p a => exact node (.inr ⟨_, _, rfl⟩)

end

theorem ci {s : Nat} (hW : Ws s) : ∀ N, CI s N
  | 0 => ⟨fun _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | N + 1 =>
    have H := ci hW N
    ⟨fun _ _ ha hb sa sb h => H.stepC hW ha hb sa sb (Nat.le_of_lt_succ h),
      fun _ _ _ ha hg hd sa sg sd h1 h2 => H.stepI hW ha hg hd sa sg sd (Nat.le_of_lt_succ h1) (Nat.le_of_lt_succ h2)⟩

theorem lt_of_ws {s : Nat} (hW : Ws s) {a b : MahloOCF.Tm} (ha : Mw a) (hb : Mw b) (sa : a.size ≤ s) (sb : b.size ≤ s)
    (h : a <ₘ b) : Lt (phi a) (phi b) := (ci hW _).C a b ha hb sa sb (Nat.lt_succ_self _) h

theorem inC_of_ws {s : Nat} (hW : Ws s) {a g d : MahloOCF.Tm} (ha : Mw a) (hg : Mw g) (hd : Mw d) (sa : a.size ≤ s) (sg : g.size ≤ s)
    (sd : d.size ≤ s) : inC (phi a) (snoc w0 (phi g)) (phi d) = MahloOCF.inC a g d :=
  (ci hW (a.size + g.size + d.size + 1)).I a g d ha hg hd sa sg sd (by omega) (by omega)

/-- 像は標準形 -/
theorem ws : ∀ s, Ws s
  | 0 => fun a _ h => absurd h (by have := a.size_pos; omega)
  | s + 1 => by
    have hW := ws s
    intro x hx hs
    -- 節点
    have psi : ∀ {p a : MahloOCF.Tm} {i j : Tm}, Mw p → Mw a → p.size ≤ s → a.size ≤ s → MahloOCF.inC a a p = true → MahloOCF.inC p a p = true →
        isRegTerm (phi p) = true → WNF i → (∀ g d, inC i g d = true) → mOf (phi p) = some j → Lt i j →
        WNF (.Psi i (phi p) (snoc w0 (phi a))) := by
      intro p a i j wp wa sp sa h1 h2 hr wi hi hm hlt
      have hg : snoc w0 (phi a) ≠ .zero := snoc_ne_zero rfl _
      refine WNF.mk_psi wi (hW p wp sp) (wnf_snoc WNF.w0 rfl (big_phi WNF.w0 rfl (.inl rfl) wa (hW a wa sa))) hr ?_ ?_ (hi _ _) hm hlt
      · rw [inC_snoc (inC_w0 hg), inC_of_ws hW wa wa wp sa sa sp]; exact h1
      · rw [inC_of_ws hW wp wa wp sp sa sp]; exact h2
    cases x with
    | zero => exact .zero
    | M n => exact .mu hx.M
    | plus a b =>
      simp only [MahloOCF.Tm.size] at hs
      obtain ⟨h1, h2, h3, h4⟩ := hx.plus
      refine WNF.mk_plus (hW a h1 (by omega)) (hW b h2 (by omega)) (phi_prin h3) (phi_ne h4) fun k rest hk => ?_
      rw [summands_phi] at hk
      cases hb : MahloOCF.summands b with
      | nil => exact absurd hb (MahloOCF.summands_ne_nil h4)
      | cons y ys =>
        rw [hb, List.map_cons, List.cons.injEq] at hk
        have hy := MahloOCF.summands_WNF b h2 y (by rw [hb]; exact List.mem_cons_self)
        have hs' := MahloOCF.size_le_of_mem_summands b y (by rw [hb]; exact List.mem_cons_self)
        have h5 := hx.plus_head hb
        rw [← hk.1]
        refine ne_gt_of_le ?_
        rcases MahloOCF.triY hy.1 h1 with e | e | e
        · exact .inr (lt_of_ws hW hy.1 h1 (by omega) (by omega) e)
        · exact .inl (congrArg phi e)
        · exact absurd (by rw [MahloOCF.swapY h1 hy.1, e]; rfl) h5
    | Om c =>
      simp only [MahloOCF.Tm.size] at hs
      rw [phi, snoc_one]; exact WNF.om_succT (hW c hx.om.1 (by omega))
    | Xi n a =>
      simp only [MahloOCF.Tm.size] at hs
      obtain ⟨h1, h2, h3⟩ := hx.xi
      have := a.size_pos
      exact psi (p := .M n) (MahloOCF.WNF.M' h1) h2 (by simp only [MahloOCF.Tm.size]; omega) (by omega) h3 (MahloOCF.inC_M _ _ _) rfl .one
        (fun _ _ => inC_one _ _) rfl (lt_ones (m := 0) (n := 1) (by omega))
    | Psi p a =>
      have X := MahloOCF.V.nd (.inr ⟨_, _, rfl⟩) hx
      simp only [MahloOCF.Tm.size] at hs
      have hP := hx.psi
      have ps := p.size_pos
      have as := a.size_pos
      have up : ∀ {z}, Mw z → MahloOCF.inC z a (.Psi p a) = true → MahloOCF.inC z a p = true := fun wz h =>
        MahloOCF.V.inC_up wz hP.aF hP.aF hx hP.piF (.inl rfl) (.inr X.lt_tg) h
      have hz : Lt .zero .one := zero_lt (by intro e; cases e)
      rcases hx.psi_shape with rfl | ⟨c, rfl, -⟩ | ⟨n, d, rfl⟩
      · exact psi hP.piF hP.aF (by omega) (by omega) (up hP.aF X.Ca) (up hP.piF X.Cπ) (by rw [phi, snoc_one]; exact isSucc_succT _) .zero
          (fun _ _ => inC_zero _ _) rfl hz
      · exact psi hP.piF hP.aF (by omega) (by omega) (up hP.aF X.Ca) (up hP.piF X.Cπ) (by rw [phi, snoc_one]; exact isSucc_succT _) .zero
          (fun _ _ => inC_zero _ _) rfl hz
      · exact psi hP.piF hP.aF (by omega) (by omega) (up hP.aF X.Ca) (up hP.piF X.Cπ) rfl .zero
          (fun _ _ => inC_zero _ _) rfl hz

theorem wnf_phi {a : MahloOCF.Tm} (h : Mw a) : WNF (phi a) := ws _ a h (Nat.le_refl _)

/-- `phi` は順序を保つ -/
theorem phi_lt {a b : MahloOCF.Tm} (ha : Mw a) (hb : Mw b) (h : a <ₘ b) : Lt (phi a) (phi b) :=
  lt_of_ws (ws (max a.size b.size)) ha hb (Nat.le_max_left _ _) (Nat.le_max_right _ _) h

theorem inC_phi {a g d : MahloOCF.Tm} (ha : Mw a) (hg : Mw g) (hd : Mw d) :
    inC (phi a) (snoc w0 (phi g)) (phi d) = MahloOCF.inC a g d :=
  inC_of_ws (ws (a.size + g.size + d.size)) ha hg hd (by omega) (by omega) (by omega)

end CompactOCF.W
