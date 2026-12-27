import CompactV2.Mahlo.Upper
import CompactV2.FS.Main

/-! # `cut` 未満の項の形（逆向きの写像の準備）

`cut` 未満に現れる項は `Ok` を満たし、その節点の添字は `0`・`1`・`2` のどれか。添字 `0` の節点（`P`）の実質の目標を
`etg` とする（目標の添字が `2` 以上のときは、同じ引数の添字 `1` の節点）。`FS/Rel.lean` の `FL` から次が出る。

* `FL'`：`l < z` なら、`etg l ≤ z` か、`z` の中に `l` 以上の節点が見えるか、`etg l = etg z` で引数が小さい。
* `lam_le`：`v < l < etg v` なら `etg l ≤ etg v`。 -/

namespace CompactOCF.Bk

open Tm W
open FS (par mx Seen Fam Fam_iff Ch FL wnf_fr mx_mem wnf_mx le_mx mem_fr_self mem_fr_node leaf_lt size_leaf isNd isNd_iff inC_le inC_of_lt)

variable {a b c d f g h l r t u v w x y z : Tm} {i j k n : Nat}

abbrev two : Tm := ones 1

/-- `cut` 未満に現れる項の形 -/
def Ok : Tm → Prop
  | .zero | .one => True
  | .K _ => False
  | .plus a b => Ok a ∧ Ok b
  | .Om c => Ok c
  | .Xi n a => n = 1 ∧ (a = .one ∨ a = two)
  | .Psi ξ π a => (ξ = .zero ∨ ξ = .one ∨ ξ = two) ∧ Ok a ∧ (Ok π ∨ (π = X3 ∧ ∃ k, a = ones (k + 3)))

structure D (t : Tm) : Prop where
  w : WNF t
  o : Ok t

theorem D.zero : D .zero := ⟨.zero, trivial⟩
theorem D.one : D .one := ⟨.one, trivial⟩
theorem D.plus (h : D (.plus a b)) : D a ∧ D b := ⟨⟨h.w.plus.1, h.o.1⟩, ⟨h.w.plus.2.1, h.o.2⟩⟩
theorem D.om (h : D (.Om c)) : D c := ⟨h.w.om.1, h.o⟩
theorem ok_ones : ∀ k, Ok (ones k)
  | 0 => trivial
  | k + 1 => ⟨trivial, ok_ones k⟩
theorem D.fin (k : Nat) : D (ones k) := ⟨.ones k, ok_ones k⟩

theorem lt_two (hx : WNF x) (h : Lt x two) : x = .zero ∨ x = .one := by
  by_cases h0 : x = .zero
  · exact .inl h0
  · rcases one_leY hx h0 with e | e
    · exact .inr e.symm
    · have : Le (succT .one) x := succT_leY .one hx e
      exact absurd h (not_lt_of_leY (.ones 1) hx this)

/-- 節点の形 -/
inductive Kd : Tm → Prop
  | o : ∀ c a, Kd (.Psi .zero (.Om c) a)
  | c : ∀ π a, Node π → ix π = .one → Kd (.Psi .zero π a)
  | i : ∀ ξ π a, (ξ = .zero ∨ ξ = .one) → Node π → ix π = two → Kd (.Psi ξ π a)
  | x : ∀ ξ k, (ξ = .zero ∨ ξ = .one ∨ ξ = two) → Kd (.Psi ξ X3 (ones (k + 3)))
  | m1 : Kd (.Xi 1 .one)
  | m2 : Kd (.Xi 1 two)

theorem D.kd (h : D w) (hn : Node w) : Kd w := by
  obtain ⟨n, a, rfl⟩ | ⟨ξ, π, a, rfl⟩ := hn
  · obtain ⟨rfl, rfl | rfl⟩ := h.o
    · exact .m1
    · exact .m2
  · obtain ⟨h1, h2, h3 | ⟨rfl, k, rfl⟩⟩ := h.o
    · have hP := h.w.psi
      have hm := hP.mlt
      obtain ⟨c, rfl, hc⟩ | ⟨m, q, rfl⟩ | ⟨ζ, κ, b, rfl, hz⟩ := hP.tgt
      · rw [lt_oneY hP.xiF hm]; exact .o c a
      · obtain ⟨_, rfl | rfl⟩ := h3
        · rw [lt_oneY hP.xiF hm]; exact .c _ _ (.inl ⟨_, _, rfl⟩) rfl
        · exact .i _ _ _ (lt_two hP.xiF hm) (.inl ⟨_, _, rfl⟩) rfl
      · obtain ⟨rfl | rfl | rfl, _⟩ := h3
        · exact absurd rfl hz
        · rw [lt_oneY hP.xiF hm]; exact .c _ _ (.inr ⟨_, _, _, rfl⟩) rfl
        · exact .i _ _ _ (lt_two hP.xiF hm) (.inr ⟨_, _, _, rfl⟩) rfl
    · exact .x _ _ h1

theorem D.ar (h : D w) (hn : Node w) : D (ar w) := by
  have N := nd hn h.w
  refine ⟨N.wa, ?_⟩
  obtain ⟨n, a, rfl⟩ | ⟨ξ, π, a, rfl⟩ := hn
  · obtain ⟨_, rfl | rfl⟩ := h.o
    · exact ok_ones 0
    · exact ok_ones 1
  · exact h.o.2.1

/-- `Ok` な項はどれも `X` より小さい -/
theorem D.lt_X3 : ∀ {t}, D t → Lt t X3
  | .zero, _ => zero_lt (by intro e; cases e)
  | .one, _ => by
    rcases one_leY WNF.X3 (by intro e; cases e) with e | e
    · cases e
    · exact e
  | .K _, h => h.o.elim
  | .plus a b, h => (lt_plus_prin_iffY h.w rfl).2 h.plus.1.lt_X3
  | .Om c, h => (lt_om_OFG (.inl ⟨_, _, rfl⟩)).2 h.om.lt_X3
  | .Xi n a, h => by
    have key : ∀ k, k < 2 → D (.Xi 1 (ones k)) → Lt (.Xi 1 (ones k)) X3 := fun k hk h =>
      (lt_iff_E (.inl ⟨_, _, rfl⟩) (.inl ⟨_, _, rfl⟩) (nd (.inl ⟨_, _, rfl⟩) h.w) (nd (.inl ⟨_, _, rfl⟩) .X3) (fun e => by
        injection e with _ e
        have := lt_ones hk
        rw [e] at this; exact Lt.irrefl _ this)).2
        (.inr ⟨(nd (.inl ⟨_, _, rfl⟩) WNF.X3).lt_tg, (nd (.inl ⟨_, _, rfl⟩) h.w).lt_tg,
          .inl ⟨lt_ones hk, inC_ones _ _ _, inC_ones _ _ _, inC_K _ _ _⟩⟩)
    obtain ⟨rfl, rfl | rfl⟩ := h.o
    · exact key 0 (by omega) h
    · exact key 1 (by omega) h
  | .Psi ξ π a, h => by
    have N := nd (.psi _ _ _) h.w
    obtain h3 | ⟨rfl, _⟩ := h.o.2.2
    · exact lt_transY h.w N.wπ .X3 N.lt_tg (D.lt_X3 ⟨N.wπ, h3⟩)
    · exact N.lt_tg

/-- 見える節点も `Ok` -/
theorem ok_fr (hR : ¬ Lt X3 l) : ∀ {t}, Ok t → h ∈ fr l t → Ok h
  | .zero, _, h | .one, _, h | .K _, _, h => by cases h
  | .plus a b, o, h => by
    rw [fr] at h
    exact (List.mem_append.1 h).elim (ok_fr hR o.1) (ok_fr hR o.2)
  | .Om c, o, h => by rw [fr] at h; exact ok_fr hR (t := c) o h
  | .Xi n a, o, h => by
    by_cases k : Lt (.Xi n a) l
    · rw [fr, ite_eq_left k, List.mem_singleton] at h; exact h ▸ o
    · rw [fr, ite_eq_right k] at h
      obtain ⟨_, rfl | rfl⟩ := o
      · cases h
      · simp [fr, ones] at h
  | .Psi ξ π a, o, h => by
    by_cases k : Lt (.Psi ξ π a) l
    · rw [fr, ite_eq_left k, List.mem_singleton] at h; exact h ▸ o
    · rw [fr, ite_eq_right k] at h
      simp only [List.mem_append] at h
      obtain (h | h) | h := h
      · obtain rfl | rfl | rfl := o.1 <;> simp [fr, ones] at h
      · obtain o | ⟨rfl, _⟩ := o.2.2
        · exact ok_fr hR o h
        · rw [X3, fr, ite_eq_right (show ¬ Lt (.Xi 1 (ones 2)) l from hR)] at h; simp [fr, ones] at h
      · exact ok_fr hR o.2.1 h

theorem D.leaf (hD : D z) (h : l ∈ fr z z) : D l :=
  ⟨wnf_fr hD.w h, ok_fr (Lt.asymmY hD.w .X3 hD.lt_X3) hD.o h⟩

/-- 添字 `0` の節点 -/
def P (w : Tm) : Prop := ∃ π a, w = .Psi .zero π a

theorem P.node (h : P w) : Node w := by obtain ⟨π, a, rfl⟩ := h; exact .psi _ _ _
theorem P.ix (h : P w) : ix w = .zero := by obtain ⟨π, a, rfl⟩ := h; rfl

def isP : Tm → Bool
  | .Psi .zero _ _ => true
  | _ => false

theorem isP_iff : isP w = true ↔ P w := by
  constructor
  · intro h
    cases w with
    | Psi x p a => cases x <;> first | exact ⟨_, _, rfl⟩ | cases h
    | _ => cases h
  · rintro ⟨π, a, rfl⟩; rfl

instance : Decidable (P w) := decidable_of_iff _ isP_iff

def isOm : Tm → Bool
  | .Om _ => true
  | _ => false

/-- 実質の目標 -/
def etg : Tm → Tm
  | .Psi _ π a => if isOm π = true ∨ ix π = .one then π else .Psi .one π a
  | _ => .zero

theorem ne_ones (h : i ≠ k) : ones i ≠ ones k := fun e => by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have := lt_ones h; rw [e] at this; exact Lt.irrefl _ this
  · have := lt_ones h; rw [e] at this; exact Lt.irrefl _ this

theorem not_node_om : ¬ Node (.Om c) := FS.not_node_Om

/-- `etg w` は、目標そのものか、同じ引数の添字 `1` の節点 -/
theorem etg_spec (h : D w) (hP : P w) :
    (etg w = tg w ∧ D (tg w) ∧ ((∃ c, tg w = .Om c) ∨ Node (tg w) ∧ ix (tg w) = .one)) ∨
    (etg w = .Psi .one (tg w) (ar w) ∧ Node (tg w) ∧ D (etg w)) := by
  have N := nd hP.node h.w
  have key : ∀ {π a}, D (.Psi .zero π a) → isOm π = false → ix π ≠ .one → Node π → isRegTerm π = true → (∃ j, mOf π = some j ∧ Lt .one j) →
      etg (.Psi .zero π a) = .Psi .one π a ∧ Node π ∧ D (etg (.Psi .zero π a)) := by
    intro π a h h1 h2 h3 h4 ⟨j, h5, h6⟩
    have e : etg (.Psi .zero π a) = .Psi .one π a := by simp [etg, h1, h2]
    have hp := h.w.psi
    exact ⟨e, h3, by rw [e]; exact ⟨WNF.mk_psi .one hp.piF hp.aF h4 hp.Ca hp.Cpi (inC_one _ _) h5 h6, .inr (.inl rfl), h.o.2.1, h.o.2.2⟩⟩
  have h12 : Lt .one two := lt_ones (m := 0) (n := 1) (by omega)
  cases hk : h.kd hP.node with
  | o c a =>
    refine .inl ⟨rfl, ?_, .inl ⟨c, rfl⟩⟩
    exact ⟨N.wπ, h.o.2.2.resolve_right fun h => by cases h.1⟩
  | c π a h1 h2 =>
    refine .inl ⟨by simp [etg, h2, tg], ⟨N.wπ, h.o.2.2.resolve_right ?_⟩, .inr ⟨h1, h2⟩⟩
    rintro ⟨rfl, _⟩; cases h2
  | i ξ π a h0 h1 h2 =>
    obtain ⟨_, _, e⟩ := hP
    cases e
    refine .inr (key h ?_ (by rw [h2]; intro e; cases e) h1 ?_ ⟨two, ?_, h12⟩)
    · obtain ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ := h1 <;> rfl
    · obtain ⟨_, _, rfl⟩ | ⟨ζ, _, _, rfl⟩ := h1
      · rfl
      · show (ζ != .zero) = true
        rw [show ζ = two from h2]; rfl
    · obtain ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ := h1 <;> exact congrArg some h2
  | x ξ k h0 =>
    obtain ⟨_, _, e⟩ := hP
    cases e
    exact .inr (key h rfl (ne_ones (i := 2) (k := 0) (by omega)) (.inl ⟨_, _, rfl⟩) rfl ⟨_, rfl, lt_ones (m := 0) (by omega)⟩)
  | m1 => obtain ⟨_, _, e⟩ := hP; cases e
  | m2 => obtain ⟨_, _, e⟩ := hP; cases e

/-- `etg` の性質のまとめ -/
structure ET (w : Tm) : Prop where
  d : D (etg w)
  lt : Lt w (etg w)
  sz : (etg w).size ≤ w.size
  leaf : ∀ l, l ∈ fr (etg w) (etg w) → l ∈ fr w w
  reg : (∃ c, etg w = .Om c) ∨ Node (etg w) ∧ ix (etg w) = .one
  le : Le (etg w) (tg w)

theorem et (h : D w) (hP : P w) : ET w := by
  have N := nd hP.node h.w
  have hs := hP.node.size
  obtain ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩ := etg_spec h hP
  · rw [← e] at h1 h2
    exact ⟨h1, e ▸ N.lt_tg, by rw [e]; omega, fun l hl => (mem_fr_self hP.node h.w).2 (.inr (.inl (e ▸ hl))), h2, .inl e⟩
  · obtain ⟨π, a, rfl⟩ := hP
    have R := nd (.psi _ _ _) (e ▸ h2.w)
    refine ⟨h2, ?_, by rw [e]; exact Nat.le_refl _, fun l hl => ?_, .inr ⟨e ▸ .psi _ _ _, by rw [e]; rfl⟩, e ▸ .inr R.lt_tg⟩
    · rw [e]
      exact lt_case3 (.psi _ _ _) (.psi _ _ _) N R rfl rfl (zero_lt (by intro e; cases e)) (inC_zero _ _)
    · rw [e] at hl
      refine (mem_fr_self (.psi _ _ _) h.w).2 (((mem_fr_self (.psi _ _ _) (e ▸ h2.w)).1 hl).imp (fun h => ?_) id)
      cases h

/-- 目標の列の節点は、最初のもの以外は添字が `0` でない -/
theorem ch_ix (h : D z) (hz : Node z) (hc : Ch (tg z) y) (hy : Node y) : ix y ≠ .zero := by
  have wy := (hc.wnf (nd hz h.w).wπ).1
  have key : ∀ {v}, Node v → WNF v → Node (tg v) → ix (tg v) ≠ .zero := by
    rintro v (⟨n, a, rfl⟩ | ⟨ξ, π, a, rfl⟩) wv hn e
    · exact FS.not_node_K hn
    · obtain ⟨c, h1, _⟩ | ⟨_, _, h1⟩ | ⟨_, _, _, h1, h2⟩ := wv.shape
      · subst h1; exact not_node_om hn
      · subst h1; exact wv.psi.piF.xi.2.2.1 e
      · subst h1; exact h2 e
  cases hc with
  | refl => exact key hz h.w hy
  | next hc hv => exact key hv (hc.wnf (nd hz h.w).wπ).1 hy

/-- 目標の添字は、節点の添字より大きい -/
theorem ix_lt (hv : Node v) (wv : WNF v) (hn : Node (tg v)) : Lt (ix v) (ix (tg v)) := by
  obtain ⟨n, a, rfl⟩ | ⟨ξ, π, a, rfl⟩ := hv
  · exact (FS.not_node_K hn).elim
  · have := wv.psi.mlt
    obtain ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ := hn <;> exact this

theorem P_of (hz : Node z) (wz : WNF z) (h : ix z = .zero) : P z := by
  obtain ⟨n, a, rfl⟩ | ⟨ξ, π, a, rfl⟩ := hz
  · exact (wz.xi.2.2.1 h).elim
  · subst h; exact ⟨π, a, rfl⟩

theorem etg_eq (hz : Node z) (hP : P z) (h : ix (tg z) = .one) : etg z = tg z := by
  obtain ⟨π, a, rfl⟩ := hP; simp [etg, show ix π = .one from h, tg]

theorem etg_om (hP : P z) (h : tg z = .Om c) : etg z = tg z := by
  obtain ⟨π, a, rfl⟩ := hP; subst h; rfl

/-- 要の補題（`FL` の `etg` 版） -/
theorem FL' (hl : D l) (Pl : P l) (hz : D z) (nz : Node z) (h : Lt l z) :
    Le (etg l) z ∨ Seen z l ∨ (P z ∧ etg l = etg z ∧ Lt (ar l) (ar z)) := by
  have L := nd Pl.node hl.w
  have T := et hl Pl
  -- 家族の場合
  have fam : ∀ {z}, D z → Node z → Lt l z → Fam z l → Le (etg l) z ∨ (P z ∧ etg l = etg z ∧ Lt (ar l) (ar z)) := by
    intro z
    induction z using size_induction with
    | h z ih =>
    intro hz nz h hF
    have Z := nd nz hz.w
    have hc := FS.Fam_ch hF
    obtain ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩ := etg_spec hl Pl
    · -- 目標そのもの
      have ⟨hz1, hz2⟩ : tg l = tg z ∧ FS.pr l z := by
        refine ((Fam_iff nz).1 hF).resolve_right fun hF' => ?_
        obtain ⟨c, e1⟩ | ⟨n1, e1⟩ := h2
        · have := Ch.om hz.w nz (e1 ▸ hc)
          rw [this] at hF'; exact hF'
        · have hc' := FS.Fam_ch hF'
          have n' := FS.Fam_node hF'
          generalize hy : tg l = y at hc'
          cases hc' with
          | refl =>
            have := FS.Fam_size hF'
            have := FS.tg_size n'
            rw [hy] at *; omega
          | next hc' hv =>
            have wv := (hc'.wnf Z.wπ).1
            have := ix_lt hv wv (hy ▸ n1)
            rw [← hy, e1] at this
            exact ch_ix hz nz hc' hv (lt_oneY (nd hv wv).wξ this)
      have hz3 : ix z = .zero ∧ etg l = etg z := by
        obtain ⟨c, e1⟩ | ⟨n1, e1⟩ := h2
        · rw [hz1] at e1
          have e2 := FS.node_Om nz hz.w e1
          have hP : P z := ⟨_, _, e2⟩
          exact ⟨hP.ix, by rw [e, hz1, etg_om hP e1]⟩
        · rw [hz1] at e1 n1
          have := ix_lt nz hz.w n1
          rw [e1] at this
          have h0 := lt_oneY Z.wξ this
          exact ⟨h0, by rw [e, hz1, etg_eq nz (P_of nz hz.w h0) e1]⟩
      refine .inr ⟨P_of nz hz.w hz3.1, hz3.2, hz2.resolve_right fun k => ?_⟩
      rw [hz3.1] at k; exact not_lt_zero _ k.2
    · -- 添字 `1` の節点
      have nr : Node (etg l) := e ▸ .psi _ _ _
      have R := nd nr h2.w
      have r1 : tg (etg l) = tg l := by rw [e]; rfl
      have r2 : ar (etg l) = ar l := by rw [e]; rfl
      have r3 : ix (etg l) = .one := by rw [e]; rfl
      obtain ⟨k1, k2⟩ | k := (Fam_iff nz).1 hF
      · refine .inl ?_
        obtain k2 | ⟨k2, k3⟩ := k2
        · refine .inr ((lt_iff_E nr nz R Z fun e => ?_).2 (.inr ⟨by rw [r1, k1]; exact Z.lt_tg, by rw [← k1, ← r1]; exact R.lt_tg, .inl ⟨by rw [r2]; exact k2, ?_, ?_, ?_⟩⟩))
          · rw [e] at r2; rw [r2] at k2; exact Lt.irrefl _ k2
          · rw [r2]; exact inC_le L.wa L.wa Z.wa hl.w hz.w L.Ca (.inr k2) (.inr h)
          · rw [r3]; exact inC_one _ _
          · rw [r1, k1]; exact Z.Cπ
        · have h0 : ix z ≠ .zero := fun e => by rw [e] at k3; exact not_lt_zero _ k3
          rcases one_leY Z.wξ h0 with e1 | e1
          · exact .inl (node_ext nr nz h2.w hz.w (by rw [r1, k1]) (by rw [r3, e1]) (by rw [r2, k2]))
          · exact .inr (lt_case3 nr nz R Z (by rw [r2, k2]) (by rw [r1, k1]) (by rw [r3]; exact e1) (by rw [r3]; exact inC_one _ _))
      · have nt := FS.Fam_node k
        have ht : D (tg z) := by
          refine ⟨Z.wπ, ?_⟩
          obtain ⟨_, _, rfl⟩ | ⟨ξ, π, a, rfl⟩ := nz
          · exact (FS.not_node_K nt).elim
          · refine hz.o.2.2.resolve_right ?_
            rintro ⟨rfl, _⟩
            obtain ⟨π', a', rfl⟩ := Pl
            exact tg_ne_K hl.w 1 k.1
        have hlt := lt_transY hl.w hz.w Z.wπ h Z.lt_tg
        have k1 := FS.ar_tg nz hz.w nt
        have k2 : Lt (ar l) (ar z) := lt_of_le_of_ltY L.wa (nd nt Z.wπ).wa Z.wa (FS.Fam_ar nt Z.wπ L.wa k) k1
        obtain (k3 | k3) | ⟨k3, _⟩ := ih _ (FS.tg_size nz) ht nt hlt k
        · rw [k3] at r3
          have := ix_lt nz hz.w nt
          rw [r3] at this
          have h0 := P_of nz hz.w (lt_oneY Z.wξ this)
          exact .inr ⟨h0, by rw [k3, etg_eq nz h0 r3], k2⟩
        · refine .inl (.inr (Z.coll _ h2.w ?_ k3))
          rw [e]
          refine inC_psi_iff.2 (.inr ⟨?_, inC_one _ _, inC_le L.wa L.wa Z.wa hl.w hz.w L.Ca (.inr k2) (.inr h), k2⟩)
          refine Ch.mem hz.w nz hc (fun e' => ?_) Z.wa fun hn => lt_transY (nd hn L.wπ).wa L.wa Z.wa (FS.ar_tg Pl.node hl.w hn) k2
          have := ((FS.Fam_ch k).wnf Z.wπ).2
          rw [e'] at this
          exact not_lt_of_leY Z.wπ hz.w this Z.lt_tg
        · exact (ch_ix hz nz .refl nt k3.ix).elim
  rcases FL nz hz.w Pl.node hl.w h with k | k | k
  · exact .inl (le_transY T.d.w L.wπ hz.w T.le k)
  · exact .inr (.inl k)
  · exact (fam hz nz h k).imp id .inr

/-- `v < l < etg v` なら `etg l ≤ etg v` -/
theorem lam_le (hv : D v) (Pv : P v) (hl : D l) (Pl : P l) (h : Lt v l) (h1 : Lt l (etg v)) : Le (etg l) (etg v) := by
  have T := et hv Pv
  have L := et hl Pl
  refine le_of_not_ltY T.d.w L.d.w fun k => ?_
  have contra : ¬ Seen (etg v) l := fun ⟨w, h2, h3⟩ => by
    have h4 := T.leaf w h2
    have h5 := (fr_spec h4).2
    exact h3 (lt_transY (wnf_fr hv.w h4) hv.w hl.w h5 h)
  obtain ⟨c, e⟩ | ⟨n1, e1⟩ := T.reg
  · rw [e] at h1 k contra
    exact contra (FS.leaf_om Pl.node hl.w (e ▸ T.d.w) (Lt.asymmY hl.w (e ▸ T.d.w) h1)
      (lt_of_lt_of_leY (e ▸ T.d.w) L.d.w (nd Pl.node hl.w).wπ k L.le))
  · obtain h2 | h2 | ⟨h2, _⟩ := FL' hl Pl T.d n1 h1
    · exact not_lt_of_leY L.d.w T.d.w h2 k
    · exact contra h2
    · rw [h2.ix] at e1; cases e1

/-! ### 見える節点の列 -/

theorem par_mem (z : Tm) : par z = .zero ∨ par z ∈ fr z z := mx_mem

theorem size_par (h : Node f) : (par f).size < f.size := by
  obtain e | h1 := par_mem f
  · have := h.size
    have := (ar f).size_pos
    rw [e]; simp only [Tm.size]; omega
  · exact size_leaf h h1

/-- `f`、`par f`、… のうち、添字が `0` で実質の目標が `z` より大きい最初のもの（なければ `0`） -/
def up (z f : Tm) : Tm :=
  if _h : isNd f = true then if P f ∧ Lt z (etg f) then f else up z (par f) else .zero
termination_by f.size
decreasing_by exact size_par (isNd_iff.1 _h)

theorem D.par (h : D f) : D (par f) := by
  obtain e | h1 := par_mem f
  · rw [e]; exact .zero
  · exact h.leaf h1

theorem par_lt (h1 : par f ≠ .zero) : Node (par f) ∧ Lt (par f) f := by
  have h1 := (par_mem f).resolve_left h1
  exact ⟨fr_node h1, (fr_spec h1).2⟩

/-- `up z f` の性質 -/
theorem up_spec (hf : D f) : up z f = .zero ∨ (D (up z f) ∧ P (up z f) ∧ Le (up z f) f ∧ Lt z (etg (up z f)) ∧ (up z f).size ≤ f.size) := by
  induction f using size_induction with
  | h f ih =>
  rw [up]
  split <;> rename_i h1
  · split <;> rename_i h2
    · exact .inr ⟨hf, h2.1, .inl rfl, h2.2, Nat.le_refl _⟩
    · have hs := size_par (isNd_iff.1 h1)
      refine (ih _ hs hf.par).imp id fun ⟨h3, h4, h5, h6, h7⟩ => ⟨h3, h4, .inr ?_, h6, by omega⟩
      have h0 : par f ≠ .zero := fun e => by
        rw [e] at h4; obtain ⟨_, _, h4⟩ := h4; rw [up] at h4; simp [isNd] at h4
      exact lt_of_le_of_ltY h3.w hf.par.w hf.w h5 (par_lt h0).2
  · exact .inl rfl

/-- `f` が `C(g, l)` に入れば、`par f` も入る -/
theorem par_inC (hf : D f) (nf : Node f) (wl : WNF l) (h : inC f g l = true) : inC (par f) g l = true := by
  obtain e | hm := par_mem f
  · rw [e]; exact inC_zero _ _
  · have hlt := (fr_spec hm).2
    by_cases k : Lt f l
    · exact inC_of_lt wl (wnf_fr hf.w hm) (lt_transY (wnf_fr hf.w hm) hf.w wl hlt k)
    · obtain ⟨h2, h3, h4, _⟩ := ((nf.inC _ _).1 h).resolve_left k
      have F := nd nf hf.w
      have key : ∀ {p}, WNF p → inC p g l = true → par f ∈ fr f p → inC (par f) g l = true := fun wp hp h =>
        fr_of_inC _ (fun w hw k1 k2 => k1 (lt_of_lt_of_leY (wp.of_mem_subs hw) wl hf.w k2 (le_of_not_ltY hf.w wl k))) hp _ h
      obtain h | h | h := (mem_fr_node nf (Lt.irrefl _)).1 hm
      · exact key F.wξ h3 h
      · exact key F.wπ h2 h
      · exact key F.wa h4 h

/-- `f` が `C(g, l)` に入れば、`up z f` も入る -/
theorem up_mem (hf : D f) (wl : WNF l) (h : inC f g l = true) : inC (up z f) g l = true := by
  induction f using size_induction with
  | h f ih =>
  rw [up]
  split <;> rename_i h1
  · split
    · exact h
    · exact ih _ (size_par (isNd_iff.1 h1)) hf.par (par_inC hf (isNd_iff.1 h1) wl h)
  · exact inC_zero _ _

/-! ### 有限の項 -/

/-- `1` でない和でない項は `ω` 以上 -/
theorem w0_le {x : Tm} (hx : WNF x) (hp : isPrincipal x = true) (h1 : x ≠ .one) : Le w0 x := by
  have h2 : Lt w0 (.Om .one) := lt_psi_om_self _ _
  have w := WNF.w0
  have node : Node x → Le w0 x := fun hn => by
    refine le_of_not_ltY hx w fun k => ?_
    have X := nd hn hx
    have h3 : Lt x (.Om .one) := lt_transY hx w .om_one k h2
    have h4 : Lt w0 (tg x) := lt_of_lt_of_leY w .om_one X.wπ h2 (le_of_not_ltY X.wπ .om_one (FS.tg_unc hn hx))
    rcases (lt_iff_E hn (.psi _ _ _) X (nd (.psi _ _ _) w) (fun e => Lt.irrefl _ (e ▸ k))).1 k with k1 | ⟨_, _, k1 | k1 | k1 | k1⟩
    · exact k1 h4
    · exact not_lt_zero _ k1.1
    · exact k1.2 ⟨inC_zero _ _, inC_zero _ _, by show inC (.Om .one) _ _ = true; rw [inC_om, inC_one]⟩
    · exact not_lt_zero _ k1.2.2.1
    · have := k1.2; change inC .zero _ _ = false at this; rw [inC_zero] at this; cases this
  cases x with
  | zero => cases hp
  | plus _ _ => cases hp
  | one => exact (h1 rfl).elim
  | K n => exact .inr (lt_transY w .om_one hx h2 (lt_of_lev_lt' (by have := hx.k; simp only [lev]; omega)))
  | Om c => exact .inr (lt_of_lt_of_leY w .om_one hx h2 (le_om_of_leY .one hx.om.1 (one_leY hx.om.1 hx.om.2.1)))
  | Xi _ _ => exact node (.inl ⟨_, _, rfl⟩)
  | Psi _ _ _ => exact node (.psi _ _ _)

theorem fin_of_lt : ∀ {t}, WNF t → Lt t w0 → t = .zero ∨ ∃ k, t = ones k := by
  intro t
  have prin : ∀ {t}, WNF t → isPrincipal t = true → Lt t w0 → t = .one := fun h hp hl =>
    Decidable.byContradiction fun h1 => not_lt_of_leY WNF.w0 h (w0_le h hp h1) hl
  induction t with
  | zero => exact fun _ _ => .inl rfl
  | plus a b _ ih =>
    intro h hl
    have ⟨ha, hb, hp, h0⟩ := h.plus
    have e := prin ha hp ((lt_plus_prin_iffY h rfl).1 hl)
    obtain e' | ⟨k, e'⟩ := ih hb (lt_transY hb h WNF.w0 (lt_plus_rightY h) hl)
    · exact (h0 e').elim
    · exact .inr ⟨k + 1, by rw [e, e']; rfl⟩
  | _ => exact fun h hl => .inr ⟨0, prin h rfl hl⟩

end CompactOCF.Bk
