import CompactV2.WF.Old

/-! # 元の体系全体を `K_1` だけの小さな範囲へ写す

元の Compact の標準形（`isNFOld`、`K_n` は全て使える）を、この体系の `K_1` だけの項へ順序を保って写す `emb`。
`A = K_1^+` とおく。

* `K_n ↦ Ξ_1(A + n + 1)`（`pin n`）。元の `Ξ_n(a)` の引数 `a` は `K_n^+` 以下なので、`M^{A+n+1}` に入る `pin n` は
  `Ξ_n` に必要な定常性を全て持つ。
* `Ξ_n(a) ↦ Ψ^{a*}_{pin n}(A + A + a')`、`Ψ^ξ_π(a) ↦ Ψ^{ξ*}_{π'}(A + A + a')`。`'` は `emb · 0`（値としての像）で、
  `*` は `emb · n`（階 `n` の Mahlo 添字としての像）。添字の中では `K_n ↦ K_1`、`K_n^+ ↦ A`、
  `Ψ^0_{K_n^+}(b) ↦ Ψ^0_A(b*)`。 -/

namespace CompactOCF

open Tm W

/-- `A = K_1^+` -/
abbrev A1 : Tm := succK 1

/-- `1 + ⋯ + 1`（`n + 1` 個） -/
def ones : Nat → Tm
  | 0 => .one
  | n + 1 => .plus .one (ones n)

/-- `K_n` の値としての像 `Ξ_1(A + n + 1)` -/
def pin (n : Nat) : Tm := .Xi 1 (.plus A1 (ones n))

/-- `A + A + t` -/
def sh : Tm → Tm
  | .zero => .plus A1 A1
  | t => .plus A1 (.plus A1 t)

/-- `emb t 0` は `t` の値としての像。`emb t n`（`n ≥ 1`）は階 `n` の Mahlo 添字としての像 -/
def emb : Tm → Nat → Tm
  | .zero, _ => .zero
  | .one, _ => .one
  | .K m, n => if m = n then .K 1 else pin m
  | .plus a b, n => .plus (emb a n) (emb b n)
  | .Om c, n => if c = .plus (.K n) .one then A1 else .Om (emb c n)
  | .Xi m a, _ => .Psi (emb a m) (pin m) (sh (emb a 0))
  | .Psi x p a, n =>
    if p = succK n then .Psi .zero A1 (emb a n) else .Psi (emb x (lev p)) (emb p 0) (sh (emb a 0))

namespace W

/-- 元の標準形 -/
def D (t : Tm) : Prop := isNFOld t = true

/-- 階 `n` の Mahlo 添字に現れる項：`K_n` 未満の項と `K_n`・`K_n^+`・`Ψ^0_{K_n^+}(b)`（`b < K_n^+` も同じ形）の和 -/
def Idx (n : Nat) : Tm → Prop
  | .plus a b => Idx n a ∧ Idx n b
  | .K m => m ≤ n
  | .Om c => c = .plus (.K n) .one ∨ lev c ≤ n
  | .Xi m _ => m ≤ n
  | .Psi x p b => lev p ≤ n ∨ (x = .zero ∧ p = succK n ∧ Lt b (succK n) ∧ Idx n b)
  | _ => True

/-! ### 元の標準形の分解 -/

theorem D.wnf {t : Tm} (h : D t) : WNF t := isNF_of_old t h

theorem D.plus {a b : Tm} (h : D (.plus a b)) : D a ∧ D b := by
  simp only [D, isNFOld, Bool.and_eq_true] at h
  exact ⟨h.1.1.2, h.1.2⟩

theorem D.om {a : Tm} (h : D (.Om a)) : D a := by
  simp only [D, isNFOld, Bool.and_eq_true] at h
  exact h.1.1

theorem D.xi {n : Nat} {a : Tm} (h : D (.Xi n a)) : D a ∧ Le a (succK n) := by
  have hw := h.wnf
  simp only [D, isNFOld, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  exact ⟨h.1.1.1.2, le_of_ne_gtY hw.xi.2.1 (wnf_succK hw.xi.1) h.1.2⟩

theorem D.psi {x p a : Tm} (h : D (.Psi x p a)) : D x ∧ D p ∧ D a := by
  simp only [D, isNFOld, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2⟩

theorem D.K {n : Nat} (h : 1 ≤ n) : D (.K n) := by simpa [D, isNFOld] using h

theorem D.of_mem_subs : ∀ {t s : Tm}, D t → s ∈ subs t → D s
  | .zero, s, ht, h | .one, s, ht, h | .K _, s, ht, h => by
    simp only [subs, List.mem_singleton] at h
    rw [h]
    exact ht
  | .plus a b, s, ht, h => by
    simp only [subs, List.mem_cons, List.mem_append] at h
    rcases h with h | h | h
    · rw [h]; exact ht
    · exact D.of_mem_subs ht.plus.1 h
    · exact D.of_mem_subs ht.plus.2 h
  | .Om a, s, ht, h => by
    simp only [subs, List.mem_cons] at h
    rcases h with h | h
    · rw [h]; exact ht
    · exact D.of_mem_subs ht.om h
  | .Xi _ a, s, ht, h => by
    simp only [subs, List.mem_cons] at h
    rcases h with h | h
    · rw [h]; exact ht
    · exact D.of_mem_subs ht.xi.1 h
  | .Psi x p a, s, ht, h => by
    simp only [subs, List.mem_cons, List.mem_append] at h
    rcases h with h | (h | h) | h
    · rw [h]; exact ht
    · exact D.of_mem_subs ht.psi.1 h
    · exact D.of_mem_subs ht.psi.2.1 h
    · exact D.of_mem_subs ht.psi.2.2 h

theorem lev_succK (n : Nat) : lev (succK n) = n + 1 := rfl

theorem lev_plus_le {a b : Tm} (h : WNF (.plus a b)) : lev b ≤ lev a :=
  lev_le_of_lt_gen (y := .plus a b) (lt_plus_rightY h)

/-! ### `sh` と `ones` -/

theorem summands_sh (t : Tm) : summands (sh t) = A1 :: A1 :: summands t := by
  cases t <;> rfl

theorem inC_A1 (n : Nat) (g d : Tm) : inC (succK n) g d = true := by
  simp [succK, inC_om, inC_plus, inC_K, inC_one]

theorem inC_sh (t g d : Tm) : inC (sh t) g d = inC t g d := by
  cases t <;> simp [sh, inC_plus, inC_A1, inC_zero]

theorem cmp_sh (a b : Tm) : cmp (sh a) (sh b) = cmp a b := by
  rw [cmp_eq, summands_sh, summands_sh, cmpList_cons_cons_eq _ _ (cmpP_self _),
    cmpList_cons_cons_eq _ _ (cmpP_self _), ← cmp_eq]

theorem summands_ones : ∀ n, summands (ones n) = List.replicate (n + 1) .one
  | 0 => rfl
  | n + 1 => by rw [ones, summands_plus, summands_ones n]; rfl

theorem inC_ones : ∀ (n : Nat) (g d : Tm), inC (ones n) g d = true
  | 0, g, d => inC_one g d
  | n + 1, g, d => by rw [ones, inC_plus, inC_one, inC_ones n, Bool.and_self]

theorem inC_pinArg (n : Nat) (g d : Tm) : inC (.plus A1 (ones n)) g d = true := by
  rw [inC_plus, inC_A1, inC_ones, Bool.and_self]

theorem cmpList_replicate_one : ∀ m n : Nat,
    cmpList (List.replicate m .one) (List.replicate n .one) = compare m n
  | 0, 0 => by rw [List.replicate_zero, cmpList_nil_nil]; rfl
  | 0, n + 1 => by rw [List.replicate_zero, List.replicate_succ, cmpList_nil_cons]; rfl
  | m + 1, 0 => by rw [List.replicate_zero, List.replicate_succ, cmpList_cons_nil]; rfl
  | m + 1, n + 1 => by
    rw [List.replicate_succ, List.replicate_succ, cmpList_cons_cons_eq _ _ (cmpP_self _),
      cmpList_replicate_one m n, Nat.compare_eq_ite_lt, Nat.compare_eq_ite_lt]
    simp

theorem cmp_pinArg (m n : Nat) : cmp (.plus A1 (ones m)) (.plus A1 (ones n)) = compare m n := by
  rw [cmp_eq, summands_plus, summands_plus, cmpList_cons_cons_eq _ _ (cmpP_self _), summands_ones,
    summands_ones, cmpList_replicate_one, Nat.compare_eq_ite_lt, Nat.compare_eq_ite_lt]
  simp

theorem cmpP_pin (m n : Nat) : cmpP (pin m) (pin n) = compare m n := by
  unfold pin
  rw [cmpP_xi_xi, xiLtXi_eq, cmp_pinArg, cmp_pinArg, inC_pinArg, inC_pinArg]
  rcases Nat.lt_trichotomy m n with h | h | h
  · have h1 : compare m n = .lt := Nat.compare_eq_lt.mpr h
    have h2 : (Tm.plus A1 (ones m)) ≠ .plus A1 (ones n) := by
      intro e
      have := cmp_pinArg m n
      rw [e, cmp_self, h1] at this
      cases this
    rw [h1]
    simp [h2]
  · subst h
    rw [ite_eq_left rfl]; exact (Nat.compare_eq_eq.mpr rfl).symm
  · have h1 : compare m n = .gt := Nat.compare_eq_gt.mpr h
    have h2 : (Tm.plus A1 (ones m)) ≠ .plus A1 (ones n) := by
      intro e
      have := cmp_pinArg m n
      rw [e, cmp_self, h1] at this
      cases this
    rw [h1]
    simp [h2]

/-- 引数 `A + n + 1` は `sh t` 未満 -/
theorem pinArg_lt_sh (n : Nat) (t : Tm) : Lt (.plus A1 (ones n)) (sh t) := by
  unfold Lt
  have h : cmpP .one A1 = .lt := cmpP_of_lev_lt (by decide)
  rw [cmp_eq, summands_plus, summands_sh, cmpList_cons_cons_eq _ _ (cmpP_self _), summands_ones,
    List.replicate_succ, cmpList_cons_cons_ne _ _ (by rw [h]; decide), h]

theorem inC_pin (n : Nat) (g d : Tm) : inC (pin n) (sh g) d = true :=
  inC_xi_iff.mpr (Or.inr ⟨inC_pinArg n _ _, pinArg_lt_sh n g⟩)

end W

end CompactOCF
