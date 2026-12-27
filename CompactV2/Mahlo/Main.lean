import CompactV2.Mahlo.Back

/-! # MahloV2 との比較のまとめ

`cut` は `K_1` しか使わない可算な標準形（`Upper.lean`）、`Cut` はそれより小さい標準形全体、`MahloNF` は MahloV2 の
可算な標準形全体。`toCut`・`ofCut` は順序を保ち、反映する（`toCut_lt_iff`・`ofCut_lt_iff`）。
「写像は無い」のほうは、順序を保つだけの写像も含めて無いことを言う。

1. 全体の比較：`toCut : MahloNF → Cut` があり、`cut` 以下の部分から `MahloNF` への狭義単調な写像は無い。
   よってこの体系全体は MahloV2 より真に強い。
2. ちょうど並ぶ所：`ofCut : Cut → MahloNF` もある。`Cut` と MahloV2 全体は両向きに埋め込める。
3. Mahlo 基数の個数：`M_1, …, M_N` だけを使う部分には、どの `N` についても `Cut` からの狭義単調な写像が無い。
   `Cut` を MahloV2 に埋め込むには、任意有限個の Mahlo 基数が要る。 -/

namespace CompactOCF

open Tm W

/-- `cut` 未満の標準形から、MahloV2 の可算な標準形への写像 -/
def ofCut (x : Cut) : MahloNF :=
  have h : Bk.D x.1 := Bk.ok_of_lt_cut x.2.1 (lt_iff_Lt.1 x.2.2)
  ⟨Bk.rho x.1, Bk.wnf_rho h, by
    have h1 : Lt x.1 (.Om .one) := lt_transY x.2.1 .cut .om_one (lt_iff_Lt.1 x.2.2) cut_countable
    have h2 := Bk.rho_lt h ⟨.om_one, trivial⟩ h1
    rw [show Bk.rho (.Om .one) = .Om .zero by rw [Bk.rho, Bk.rho_one, MahloOCF.V.tau_one]] at h2
    exact mlt_iff.2 h2⟩

theorem ofCut_lt {x y : Cut} (h : lt x.1 y.1 = true) : MahloOCF.lt (ofCut x).1 (ofCut y).1 = true :=
  mlt_iff.2 (Bk.rho_lt (Bk.ok_of_lt_cut x.2.1 (lt_iff_Lt.1 x.2.2)) (Bk.ok_of_lt_cut y.2.1 (lt_iff_Lt.1 y.2.2)) (lt_iff_Lt.1 h))

theorem toCut_lt_iff {x y : MahloNF} : lt (toCut x).1 (toCut y).1 = true ↔ MahloOCF.lt x.1 y.1 = true := by
  refine ⟨fun h => ?_, toCut_lt⟩
  obtain k | k | k := MahloOCF.triY x.2.1 y.2.1
  · exact mlt_iff.2 k
  · rw [show x = y from Subtype.ext k] at h; exact (Lt.irrefl _ (lt_iff_Lt.1 h)).elim
  · exact (Lt.asymmY (toCut x).2.1 (toCut y).2.1 (lt_iff_Lt.1 h) (lt_iff_Lt.1 (toCut_lt (mlt_iff.2 k)))).elim

theorem ofCut_lt_iff {x y : Cut} : MahloOCF.lt (ofCut x).1 (ofCut y).1 = true ↔ lt x.1 y.1 = true := by
  refine ⟨fun h => ?_, ofCut_lt⟩
  obtain k | k | k := triY x.2.1 y.2.1
  · exact lt_iff_Lt.2 k
  · rw [show x = y from Subtype.ext k] at h; exact (MahloOCF.Lt.irrefl _ (mlt_iff.1 h)).elim
  · exact (MahloOCF.Lt.asymmY (ofCut x).2.1 (ofCut y).2.1 (mlt_iff.1 h) (mlt_iff.1 (ofCut_lt (lt_iff_Lt.2 k)))).elim

/-- `Cut` と MahloV2 の可算な標準形全体は、両向きに埋め込める（どちらも順序を保ち、反映する） -/
theorem two_way : (∃ f : MahloNF → Cut, ∀ {x y}, lt (f x).1 (f y).1 = true ↔ MahloOCF.lt x.1 y.1 = true) ∧
    ∃ g : Cut → MahloNF, ∀ {x y}, MahloOCF.lt (g x).1 (g y).1 = true ↔ lt x.1 y.1 = true :=
  ⟨⟨toCut, toCut_lt_iff⟩, ⟨ofCut, ofCut_lt_iff⟩⟩

/-- `Cut` から MahloV2 への狭義単調な写像は、どの `N` についても、番号が `N` より大きい Mahlo 基数を使う -/
theorem needs_all (g : Cut → MahloNF) (hg : ∀ {x y}, lt x.1 y.1 = true → MahloOCF.lt (g x).1 (g y).1 = true) (N : Nat) :
    ¬ ∀ x, Upto N (g x).1 := fun h =>
  no_embedding_into_finite N (fun x => ⟨g x, h x⟩) hg

end CompactOCF

/-- info: 'CompactOCF.toCut_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CompactOCF.toCut_lt

/-- info: 'CompactOCF.ofCut_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CompactOCF.ofCut_lt

/-- info: 'CompactOCF.two_way' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CompactOCF.two_way

/-- info: 'CompactOCF.no_embedding_into_mahlo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CompactOCF.no_embedding_into_mahlo

/-- info: 'CompactOCF.no_embedding_into_finite' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CompactOCF.no_embedding_into_finite

/-- info: 'CompactOCF.needs_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CompactOCF.needs_all
