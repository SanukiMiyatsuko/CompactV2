import CompactV2.FS.Basic

/-! 節点どうしの比較を、見える節点（`Seen`）と目標の列（`Fam`）で書く

* `FL`：節点 `w < z` なら、`w` の目標が `z` 以下か、`z` の中に `w` 以上の節点が見えるか、`w` は `z` の家族。
* `CL`：それを、`u` 未満の最後の目標 `st u` について述べたもの。 -/

namespace CompactOCF.FS

open Tm W

variable {a b c d f g p q r s t u v w x y z R V : Tm} {i j k n m : Nat}

/-- `z` の中に `w` 以上の節点が見える -/
def Seen (z w : Tm) : Prop := ∃ h, h ∈ fr z z ∧ ¬ Lt h w

theorem not_node_K : ¬ Node (.K n) := fun h => by cases isNd_iff.2 h
theorem not_node_Om : ¬ Node (.Om c) := fun h => by cases isNd_iff.2 h

theorem lev_pos (h : Node z) (wz : WNF z) : 1 ≤ lev z := lev_posY wz h.ne_zero

theorem node_bot (h : Node z) : isBot z = false := by obtain ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ := h <;> rfl

/-- 節点の目標が `Ω` でなければ `Ω` の不動点 -/
theorem node_OF (h : Node z) (wz : WNF z) (ho : ∀ c, tg z ≠ .Om c) : IsOF z := by
  obtain ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ := h
  · exact .inl ⟨_, _, rfl⟩
  · exact .psi wz ho

theorem node_Om (h : Node z) (wz : WNF z) (e : tg z = .Om c) : z = .Psi .zero (.Om c) (ar z) := by
  obtain ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ := h
  · cases e
  · cases e; rw [(WNF.psiOm wz).2.2.2.2.2]; rfl

theorem pr_irrefl : ¬ pr z z := fun h => h.elim (Lt.irrefl _) fun h => Lt.irrefl _ h.2

/-! ### 見える節点 -/

/-- `w` 以上で `tg w` 未満の項の中には、`w` 以上の節点が見える -/
theorem leaf_ge (hw : Node w) (ww : WNF w) (hR : WNF R) : ∀ {t}, WNF t → ¬ Lt t w → Lt t (tg w) → Lt t R → ∃ h, h ∈ fr R t ∧ ¬ Lt h w := by
  have W := nd hw ww
  intro t
  induction t with
  | zero => intro _ h; exact (h (zero_lt hw.ne_zero)).elim
  | one => intro _ h; exact (h ((one_leY ww hw.ne_zero).resolve_left fun e => by subst e; cases isNd_iff.2 hw)).elim
  | K m =>
    intro ht h h1
    have := lt_of_lt_of_leY ht W.wπ (.K' (lev_pos hw ww)) h1 W.tg_leK
    exact (h (bot_ltY rfl ((lt_K_iffY ht (lev_pos hw ww)).1 this) hw.principal (node_bot hw) ww)).elim
  | plus a b iha _ =>
    intro ht h h1 h2
    obtain ⟨l, h3, h4⟩ := iha ht.plus.1 (fun k => h ((lt_plus_prin_iffY ht hw.principal).2 k)) (lt_transY ht.plus.1 ht W.wπ (lt_plus_leftY ht) h1)
      (lt_transY ht.plus.1 ht hR (lt_plus_leftY ht) h2)
    exact ⟨l, fr_mem_plus_l h3, h4⟩
  | Om a ih =>
    intro ht h h1 h2
    have wa := ht.om.1
    have ha : ¬ Lt a w := fun k => by
      cases e : tg w with
      | Om c =>
        rw [e] at h1
        have e' := node_Om hw ww e
        rw [e'] at h ww
        exact h ((lt_om_psiY ww).2 ((lt_om_iffY wa ww.psiOm.1).1 h1))
      | _ => exact h ((lt_om_OFG (node_OF hw ww fun c e' => by rw [e] at e'; cases e')).2 k)
    obtain ⟨l, h3, h4⟩ := ih wa ha (lt_transY wa ht W.wπ ht.om.2.2 h1) (lt_transY wa ht hR ht.om.2.2 h2)
    exact ⟨l, fr_mem_om h3, h4⟩
  | Xi => intro ht h _ h2; exact ⟨_, fr_mem_xi_self h2, h⟩
  | Psi => intro ht h _ h2; exact ⟨_, fr_mem_psi_self h2, h⟩

/-! ### 家族 -/

theorem Fam_iff (hV : Node V) : Fam V z ↔ (tg z = tg V ∧ pr z V) ∨ Fam (tg V) z := by
  obtain ⟨n, b, rfl⟩ | ⟨ξ, π, b, rfl⟩ := hV
  · exact (or_iff_left id).symm
  · exact Iff.rfl

theorem Fam_node (h : Fam V z) : Node V := by
  cases V <;> first | exact .inl ⟨_, _, rfl⟩ | exact .inr ⟨_, _, _, rfl⟩ | exact h.elim

theorem tg_size (h : Node z) : (tg z).size < z.size := h.size.2.1

/-- 目標の列 -/
inductive Ch (x : Tm) : Tm → Prop
  | refl : Ch x x
  | next {y : Tm} : Ch x y → Node y → Ch x (tg y)

theorem Ch.head (hx : Node x) (h : Ch (tg x) y) : Ch x y := by
  induction h with
  | refl => exact .next .refl hx
  | next _ hy ih => exact .next ih hy

theorem Ch.cases (h : Ch x y) : y = x ∨ Node x ∧ Ch (tg x) y := by
  induction h with
  | refl => exact .inl rfl
  | next _ hy ih =>
    obtain rfl | ⟨h1, h2⟩ := ih
    · exact .inr ⟨hy, .refl⟩
    · exact .inr ⟨h1, .next h2 hy⟩

theorem Ch.trans (h : Ch x y) (h' : Ch y z) : Ch x z := by
  induction h' with
  | refl => exact h
  | next _ hy ih => exact .next ih hy

theorem Ch.wnf (hx : WNF x) (h : Ch x y) : WNF y ∧ Le x y := by
  induction h with
  | refl => exact ⟨hx, .inl rfl⟩
  | next _ hy ih => exact ⟨(nd hy ih.1).wπ, .inr (lt_of_le_of_ltY hx ih.1 (nd hy ih.1).wπ ih.2 (nd hy ih.1).lt_tg)⟩

theorem Ch.size (h : Ch x y) : y.size ≤ x.size := by
  induction h with
  | refl => exact Nat.le_refl _
  | next _ hy ih => exact Nat.le_trans (Nat.le_of_lt (tg_size hy)) ih

theorem Ch.leaf (hx : WNF x) (h : Ch x y) (hw : w ∈ fr y y) : w ∈ fr x x := by
  induction h with
  | refl => exact hw
  | next h hy ih => exact ih ((mem_fr_self hy (h.wnf hx).1).2 (.inr (.inl hw)))

theorem rt_node (h : Node z) : rt z = rt (tg z) := by obtain ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ := h <;> rfl
theorem rt_not (h : ¬ Node z) : rt z = z := by
  cases z <;> first | rfl | exact (h (.inl ⟨_, _, rfl⟩)).elim | exact (h (.inr ⟨_, _, _, rfl⟩)).elim

theorem Ch.rtEq (h : Ch x y) : rt y = rt x := by
  induction h with
  | refl => rfl
  | next _ hy ih => rw [← rt_node hy, ih]

theorem ch_rt : ∀ x, Ch x (rt x)
  | .Xi n a => .next .refl (.inl ⟨n, a, rfl⟩)
  | .Psi _ π _ => (ch_rt π).head (.inr ⟨_, _, _, rfl⟩)
  | .zero | .one | .K _ | .plus _ _ | .Om _ => .refl

theorem Fam_ch (h : Fam V z) : Ch V (tg z) := by
  induction V with
  | Xi n b => rw [h.1]; exact Ch.next (y := .Xi n b) .refl (.inl ⟨n, b, rfl⟩)
  | Psi ξ π b _ ih _ =>
    have hn : Node (.Psi ξ π b) := .inr ⟨ξ, π, b, rfl⟩
    exact h.elim (fun h => by rw [h.1]; exact Ch.next (y := .Psi ξ π b) .refl hn) fun h => (ih h).head hn
  | _ => exact h.elim

theorem Fam_rt (h : Fam V z) (hz : Node z) : rt z = rt V := by rw [rt_node hz, (Fam_ch h).rtEq]

theorem Fam_size (h : Fam V z) : (tg z).size ≤ (tg V).size := by
  obtain e | ⟨_, h'⟩ := (Fam_ch h).cases
  · have hV := Fam_node h
    obtain h | h := (Fam_iff hV).1 h
    · rw [h.1]; exact Nat.le_refl _
    · have := (Fam_ch h).size; exact this
  · exact h'.size

theorem Fam_irrefl (hr : Node r) : ¬ Fam r r := fun h => by
  obtain h | h := (Fam_iff hr).1 h
  · exact pr_irrefl h.2
  · exact Nat.not_lt_of_le (Fam_size h) (tg_size (Fam_node h))

/-- 引数・添字・目標が標準形の節点（それ自身は標準形でなくてよい） -/
structure Vl (V : Tm) : Prop where
  n : Node V
  a : WNF (ar V)
  i : WNF (ix V)
  t : WNF (tg V)

theorem _root_.CompactOCF.W.Nd.vl (h : Nd V) (hV : Node V) : Vl V := ⟨hV, h.wa, h.wξ, h.wπ⟩

theorem pr_trans (h1 : Vl x) (h2 : Vl y) (h3 : Vl z) (h : pr x y) (h' : pr y z) : pr x z := by
  obtain h | ⟨h, k⟩ := h <;> obtain h' | ⟨h', k'⟩ := h'
  · exact .inl (lt_transY h1.a h2.a h3.a h h')
  · exact .inl (h' ▸ h)
  · exact .inl (h ▸ h')
  · exact .inr ⟨h.trans h', lt_transY h1.i h2.i h3.i k k'⟩

theorem Fam_tg (h : Fam V z) (h' : Fam (tg z) w) : Fam V w := by
  induction V with
  | Xi n b => rw [h.1] at h'; exact h'.elim
  | Psi ξ π b _ ih _ =>
    obtain h | h := h
    · exact .inr (h.1 ▸ h')
    · exact .inr (ih h)
  | _ => exact h.elim

theorem Fam_trans (hV : Vl V) (hz : Vl z) (hw : Vl w) (h : Fam V z) (h' : Fam z w) : Fam V w := by
  obtain ⟨e, h'⟩ | h' := (Fam_iff hz.n).1 h'
  · induction V with
    | Xi n b => exact ⟨e.trans h.1, pr_trans hw hz hV h' h.2⟩
    | Psi ξ π b _ ih _ =>
      obtain h | h := h
      · exact .inl ⟨e.trans h.1, pr_trans hw hz hV h' h.2⟩
      · exact .inr (ih ((nd (Fam_node h) hV.t).vl (Fam_node h)) h)
    | _ => exact h.elim
  · exact Fam_tg h h'

/-- 目標の列に沿って引数は減る -/
theorem ar_tg (hy : Node y) (wy : WNF y) (h : Node (tg y)) : Lt (ar (tg y)) (ar y) := by
  have Y := nd hy wy
  have := inC_le Y.wπ Y.wa Y.wa wy Y.wπ Y.Cπ (.inl rfl) (.inr Y.lt_tg)
  exact (((h.inC _ _).1 this).resolve_left (Lt.irrefl _)).2.2.2

theorem Ch.arle (hx : WNF x) (h : Ch x y) (hy : Node y) : Le (ar y) (ar x) := by
  induction h with
  | refl => exact .inl rfl
  | next h hy' ih =>
    have wy := (h.wnf hx).1
    obtain h' | ⟨hn, _⟩ := h.cases
    · subst h'; exact .inr (ar_tg hy' wy hy)
    · exact .inr (lt_of_lt_of_leY (nd hy (nd hy' wy).wπ).wa (nd hy' wy).wa (nd hn hx).wa (ar_tg hy' wy hy) (ih hy'))

theorem Fam_ar (hV : Node V) (wV : WNF V) (hz : WNF (ar z)) (h : Fam V z) : Le (ar z) (ar V) := by
  induction V with
  | Xi n b => exact h.2.elim .inr fun h => .inl h.1
  | Psi ξ π b _ ih _ =>
    obtain h | h := h
    · exact h.2.elim .inr fun h => .inl h.1
    · have hn := Fam_node h
      have wπ := wV.psi.piF
      exact .inr (lt_of_le_of_ltY hz (nd hn wπ).wa wV.psi.aF (ih hn wπ h) (ar_tg hV wV hn))
  | _ => exact h.elim

/-! ### 列の要素の部品 -/

/-- 目標の列の要素 `y` の部品は `C(ar y, x)` に入る -/
theorem Ch.parts (hx : WNF x) (h : Ch x y) (hy : Node y) :
    inC (ix y) (ar y) x = true ∧ inC (tg y) (ar y) x = true ∧ inC (ar y) (ar y) x = true ∧ inC (ix y) (ix y) x = true := by
  have wy := (h.wnf hx).1
  have Y := nd hy wy
  have key {p g : Tm} (hp : ∀ w, w ∈ fr y p → w ∈ fr y y) (hC : inC p g y = true) : inC p g x = true :=
    inC_of_fr p hC (fun _ _ h => h) fun w hw => inC_of_lt_node (fr_node hw) (fr_spec (h.leaf hx (hp w hw))).2
  have H := fun w => (mem_fr_node (w := w) hy (Lt.irrefl _)).2
  refine ⟨key (fun w h => H w (.inl h)) ?_, key (fun w h => H w (.inr (.inl h))) Y.Cπ, key (fun w h => H w (.inr (.inr h))) Y.Ca,
    key (fun w h => H w (.inl h)) Y.Cξ⟩
  exact inC_le Y.wξ Y.wξ Y.wa wy wy Y.Cξ Y.le (.inl rfl)

/-- `Ω_c` は列の一番目の目標にしか現れない -/
theorem Ch.om (hx : WNF x) (hn : Node x) (h : Ch x (.Om c)) : tg x = .Om c := by
  generalize e : Tm.Om c = y at h
  cases h with
  | refl => subst e; exact (not_node_Om hn).elim
  | @next v h hv =>
    obtain rfl | ⟨_, _⟩ := h.cases
    · rfl
    · exfalso
      have wv := (h.wnf hx).1
      have hv' := node_Om hv wv e.symm
      cases h with
      | refl => rename_i h1 h2; exact absurd h2.size (Nat.not_le_of_lt (tg_size hn))
      | @next v' h' hn' =>
        have w' := (h'.wnf hx).1
        obtain ⟨_, _, rfl⟩ | ⟨ζ, π, b, rfl⟩ := hn'
        · exact not_node_K hv
        · obtain ⟨_, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h, h0⟩ := w'.shape
          · exact not_node_Om (c := _) (h ▸ hv : Node _)
          · rw [show tg (.Psi ζ π b) = π from rfl, h] at hv'; cases hv'
          · rw [show tg (.Psi ζ π b) = π from rfl, h] at hv'; cases hv'; exact h0 rfl

theorem Ch.mem (hx : WNF x) (hn : Node x) (h : Ch x y) (hne : y ≠ x) (hq : WNF q) (H : Node y → Lt (ar y) q) : inC y q x = true := by
  have wy := (h.wnf hx).1
  by_cases hy : Node y
  · have Y := nd hy wy
    have ⟨h1, h2, h3, _⟩ := h.parts hx hy
    have up {p : Tm} (wp : WNF p) (k : inC p (ar y) x = true) := inC_le wp Y.wa hq hx hx k (.inr (H hy)) (.inl rfl)
    exact (hy.inC _ _).2 (.inr ⟨up Y.wπ h2, up Y.wξ h1, up Y.wa h3, H hy⟩)
  · obtain e | ⟨_, h'⟩ := h.cases
    · exact (hne e).elim
    cases h with
    | refl => exact (hne rfl).elim
    | @next v h hv =>
      have wv := (h.wnf hx).1
      obtain ⟨n, a, rfl⟩ | ⟨ξ, π, a, rfl⟩ := hv
      · exact inC_K _ _ _
      · obtain ⟨c, h1, _⟩ | ⟨_, _, h1⟩ | ⟨_, _, _, h1, _⟩ := wv.shape
        · have e := (Ch.om (c := c) hx hn (h1 ▸ h.next (.inr ⟨ξ, π, a, rfl⟩)))
          have e' := node_Om hn hx e
          rw [show tg (.Psi ξ π a) = π from rfl, h1, inC_om]
          rw [e'] at hx ⊢
          exact inC_of_lt hx hx.psiOm.1 (FWOrder.cx hx)
        · exact (hy (.inl ⟨_, _, h1⟩)).elim
        · exact (hy (.inr ⟨_, _, _, h1⟩)).elim

/-! ### 節点どうしの比較 -/

/-- `Ω_c` をまたぐ節点 `w` は、`Ω_c` の中に見える -/
theorem leaf_om (hw : Node w) (ww : WNF w) (hc : WNF (.Om c)) (h : ¬ Lt (.Om c) w) (h1 : Lt (.Om c) (tg w)) : Seen (.Om c) w := by
  have W := nd hw ww
  obtain ⟨l, h2, h3⟩ := leaf_ge hw ww W.wπ hc h h1 h1
  refine ⟨l, ?_, h3⟩
  rw [fr] at h2 ⊢
  rwa [fr_eq W.wπ hc (.inr h1) hc.om.1 fun v hv => lt_of_le_of_ltY (wnf_fr hc.om.1 hv) hc.om.1 hc (fr_leY W.wπ hc.om.1 hv) hc.om.2.2]

theorem Seen.of_tg (hz : Node z) (wz : WNF z) (h : Seen (tg z) w) : Seen z w :=
  h.imp fun _ h => ⟨(mem_fr_self hz wz).2 (.inr (.inl h.1)), h.2⟩

/-- 要の補題 -/
theorem FL : ∀ {z}, Node z → WNF z → ∀ {w}, Node w → WNF w → Lt w z → Le (tg w) z ∨ Seen z w ∨ Fam z w := by
  intro z
  induction z using size_induction with
  | h z ih =>
  intro hz wz w hw ww h
  have Z := nd hz wz
  have W := nd hw ww
  have wit {p g g' : Tm} (hp : ∀ w, w ∈ fr z p → w ∈ fr z z) (wp : WNF p) (wg : WNF g) (wg' : WNF g') (hC : inC p g z = true) (hg : Le g g') (hn : inC p g' w = false) : Seen z w := by
    obtain ⟨l, h1, h2⟩ := wit_of_not_inC hC (fun v hv k => lt_of_lt_of_leY (wp.of_mem_subs hv) wg wg' k hg) hn
    exact ⟨l, hp l h1, h2⟩
  have H := fun w => (mem_fr_node (w := w) hz (Lt.irrefl _)).2
  obtain h1 | ⟨h1, h2, h3⟩ := (lt_iff_E hw hz W Z h.ne).1 h
  · exact .inl (le_of_not_ltY wz W.wπ h1)
  refine .inr ?_
  obtain ⟨h3, h4, h5, h6⟩ | ⟨h3, h4⟩ | ⟨h3, h4, h5, _⟩ | ⟨h3, h4⟩ := h3
  · -- 引数が小さい
    obtain k | k | k := triY W.wπ Z.wπ
    · exact (Lt.asymmY wz W.wπ h1 (Z.coll _ W.wπ h6 k)).elim
    · exact .inr ((Fam_iff hz).2 (.inl ⟨k, .inl h3⟩))
    · by_cases ht : Node (tg z)
      · obtain k' | k' | k' := ih _ (tg_size hz) ht Z.wπ hw ww h2
        · exact (not_lt_of_leY W.wπ Z.wπ k' k).elim
        · exact .inl (k'.of_tg hz wz)
        · exact .inr ((Fam_iff hz).2 (.inr k'))
      · -- `tg z` は `K_n` か `Ω_c`
        obtain ⟨n, a, rfl⟩ | ⟨ξ, π, a, rfl⟩ := hz
        · have := (lt_K_iffY ww wz.xi.1).1 h2
          have h7 : Lt (.K n) (.K (lev w)) := lt_of_lt_of_leY Z.wπ W.wπ (.K' (lev_pos hw ww)) k W.tg_leK
          have := (lt_K_iffY Z.wπ (lev_pos hw ww)).1 h7
          exfalso; simp only [lev, tg] at this; omega
        · obtain ⟨c, rfl, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl, _⟩ := wz.shape
          · exact .inl (.of_tg (.inr ⟨_, _, _, rfl⟩) wz (leaf_om hw ww wz.psi.piF (Lt.asymmY ww wz.psi.piF h2) k))
          · exact (ht (.inl ⟨_, _, rfl⟩)).elim
          · exact (ht (.inr ⟨_, _, _, rfl⟩)).elim
  · -- 引数が大きいか等しい
    have h5 := le_of_ne_gtY Z.wa W.wa h3
    refine .inl ?_
    cases e1 : inC (ar z) (ar w) w with
    | false => exact wit (fun w h => H w (.inr (.inr h))) Z.wa Z.wa W.wa Z.Ca h5 e1
    | true =>
      cases e2 : inC (ix z) (ar w) w with
      | false => exact wit (fun w h => H w (.inl h)) Z.wξ Z.wξ W.wa Z.Cξ (le_transY Z.wξ Z.wa W.wa Z.le h5) e2
      | true => cases e3 : inC (tg z) (ar w) w with
        | false => exact wit (fun w h => H w (.inr (.inl h))) Z.wπ Z.wa W.wa Z.Cπ h5 e3
        | true => exact (h4 ⟨e1, e2, e3⟩).elim
  · exact .inr ((Fam_iff hz).2 (.inl ⟨h4.symm, .inr ⟨FWOrder.eq W.wa Z.wa h3, h5⟩⟩))
  · exact .inl (wit (fun w h => H w (.inl h)) Z.wξ Z.wξ W.wξ Z.Cξ (.inr h3) h4)

/-! ### `u` 未満の最後の目標 -/

theorem st_eq (hz : Node z) : st u z = if isNd (tg z) ∧ Lt (tg z) u then st u (tg z) else z := by
  obtain ⟨n, a, rfl⟩ | ⟨ξ, π, a, rfl⟩ := hz
  · rfl
  · rw [st]; rfl

theorem st_spec (hz : Node z) (wz : WNF z) : Ch z (st u z) ∧ Node (st u z) ∧ (Lt z u → Lt (st u z) u) ∧ (¬ Lt (rt z) u → ¬ Lt (tg (st u z)) u) := by
  induction z using size_induction with
  | h z ih =>
  rw [st_eq hz]
  split <;> rename_i h
  · have ⟨h1, h2, h3, h4⟩ := ih _ (tg_size hz) (isNd_iff.1 h.1) (nd hz wz).wπ
    exact ⟨h1.head hz, h2, fun _ => h3 h.2, fun k => h4 (rt_node hz ▸ k)⟩
  · refine ⟨.refl, hz, id, fun k k' => h ⟨?_, k'⟩⟩
    cases h : isNd (tg z) with
    | true => rfl
    | false => exact (k (by rwa [rt_node hz, rt_not fun hn => Bool.false_ne_true (h ▸ isNd_iff.2 hn)])).elim

theorem st_tg (hz : Node z) (h : Node (tg z)) (hl : Lt (tg z) u) : st u z = st u (tg z) := by
  rw [st_eq hz, ite_eq_left ⟨isNd_iff.2 h, hl⟩]

theorem Fam_st (wu : WNF u) (hf : Node f) (wf : WNF f) (hz : Node z) (h : Fam f z) : st u z = st u f ∨ Fam (st u f) (st u z) := by
  induction f using size_induction with
  | h f ih =>
  have F := nd hf wf
  obtain ⟨e, h'⟩ | h' := (Fam_iff hf).1 h
  · rw [st_eq hf, st_eq hz, e]; split
    · exact .inl rfl
    · exact .inr h
  · have hn := Fam_node h'
    by_cases k : Lt (tg f) u
    · rw [st_tg hf hn k]; exact ih _ (tg_size hf) hn F.wπ h'
    · have h1 := (Fam_ch h').wnf F.wπ
      rw [st_eq hf, st_eq hz, ite_eq_right fun k' => k (lt_of_le_of_ltY F.wπ h1.1 wu h1.2 k'.2), ite_eq_right fun k' => k k'.2]
      exact .inr h

/-- `u` 以上の目標の列の終わりを持つ節点の目標が `u` 未満なら、それも節点 -/
theorem tg_node (hz : Node z) (hr : ¬ Lt (rt z) u) (h : Lt (tg z) u) : Node (tg z) :=
  isNd_iff.1 <| by
    cases e : isNd (tg z) with
    | true => rfl
    | false => exact (hr (by rwa [rt_node hz, rt_not fun hn => Bool.false_ne_true (e ▸ isNd_iff.2 hn)])).elim

theorem Seen.mono (hw : WNF w) (hx : WNF x) (hv : WNF v) (h : Le w v) (k : Seen x v) : Seen x w :=
  k.imp fun _ k => ⟨k.1, fun k' => k.2 (lt_of_lt_of_leY (wnf_fr hx k.1) hw hv k' h)⟩

/-- `FL` を `u` 未満の最後の目標について述べたもの -/
theorem CL (hf : Node f) (wf : WNF f) (fu : Lt f u) (wu : WNF u) : ∀ {z}, Node z → WNF z → Lt z f → ¬ Lt (rt z) u →
    Seen f z ∨ st u z = st u f ∨ Fam (st u f) (st u z) := by
  intro z
  induction z using size_induction with
  | h z ih =>
  intro hz wz h hr
  have Z := nd hz wz
  obtain h1 | h1 | h1 := FL hf wf hz wz h
  · have hl := lt_of_le_of_ltY Z.wπ wf wu h1 fu
    have hn := tg_node hz hr hl
    rw [st_tg hz hn hl]
    obtain h1 | h1 := h1
    · rw [h1]; exact .inr (.inl rfl)
    · exact (ih _ (tg_size hz) hn Z.wπ h1 (rt_node hz ▸ hr)).imp (.mono wz wf Z.wπ (.inr Z.lt_tg)) id
  · exact .inl h1
  · exact .inr (Fam_st wu hf wf hz h1)

theorem CL_om (wc : WNF (.Om c)) (cu : Lt (.Om c) u) (wu : WNF u) : ∀ {z}, Node z → WNF z → Lt z (.Om c) → ¬ Lt (rt z) u → Seen (.Om c) z := by
  intro z
  induction z using size_induction with
  | h z ih =>
  intro hz wz h hr
  have Z := nd hz wz
  obtain k | k | k := triY Z.wπ wc
  · have hn := tg_node hz hr (lt_transY Z.wπ wc wu k cu)
    exact (ih _ (tg_size hz) hn Z.wπ k (rt_node hz ▸ hr)).mono wz wc Z.wπ (.inr Z.lt_tg)
  · exact (hr (by rw [rt_node hz, k]; exact cu)).elim
  · exact leaf_om hz wz wc (Lt.asymmY wz wc h) k

theorem CL_K (wi : WNF (.K i)) (iu : Lt (.K i) u) (wu : WNF u) : ∀ {z}, Node z → WNF z → Lt z (.K i) → Lt (rt z) u := by
  intro z
  induction z using size_induction with
  | h z ih =>
  intro hz wz h
  refine Decidable.byContradiction fun hr => ?_
  have Z := nd hz wz
  have hle : Le (tg z) (.K i) := le_transY Z.wπ (.K' (lev_pos hz wz)) wi Z.tg_leK (le_of_not_ltY wi (.K' (lev_pos hz wz)) fun k => by
    have := (lt_K_iffY wi (lev_pos hz wz)).1 k; have := (lt_K_iffY wz wi.k).1 h; simp only [lev] at *; omega)
  have hn := tg_node hz hr (lt_of_le_of_ltY Z.wπ wi wu hle iu)
  obtain e | hl := hle
  · rw [e] at hn; exact not_node_K hn
  · exact hr (rt_node hz ▸ ih _ (tg_size hz) hn Z.wπ hl)

end CompactOCF.FS
