import RatherGraphBounds

open Polynomial Finset RatherGraphFormula RatherExpansion RatherChain RatherGraphBounds

namespace RatherSolution

private def fastCoeff (p q h k : ℕ) : ℤ :=
  Nat.fast_choose (A p q h) k +
    (∑ j ∈ range (low h), ((Nat.fast_choose (M p q h j) k : ℤ) -
      Nat.fast_choose (L p q h j) k)) +
    if k=0 then 0 else ∑ j ∈ (range h).filter (fun j => h ≤ 2*j),
      (B p h j : ℤ) * Nat.fast_choose (E p q h j) (k-1)

private theorem finite_coefficient (p q h k : ℕ) :
    formulaCoeff p q h k = fastCoeff p q h k := by
  simp only [formulaCoeff, fastCoeff, Nat.choose_eq_fast_choose]

private def finiteComparison (q h : ℕ) (k : Fin 51) : Prop :=
  fastCoeff 2 q h (k.val-1) * fastCoeff 2 q h (k.val+1) ≤ fastCoeff 2 q h k.val ^ 2

private instance (q h : ℕ) (k : Fin 51) : Decidable (finiteComparison q h k) := by
  unfold finiteComparison
  infer_instance

private theorem finite_cases {q h : ℕ}
    (hq : q=3 ∨ q=5 ∨ q=7) (hh : h=3 ∨ h=4) :
    ∀ k : Fin 51, 1 ≤ k.val → finiteComparison q h k := by
  rcases hq with (rfl | rfl | rfl) <;> rcases hh with (rfl | rfl) <;> decide

private theorem finite_degree_bound {q h d : ℕ}
    (hq : q=3 ∨ q=5 ∨ q=7) (hh : h=3 ∨ h=4)
    (hd : d = A 2 q h ∨ ∃ j < low h, d = M 2 q h j) : d ≤ 50 := by
  rcases hd with rfl | ⟨j,hj,rfl⟩
  · rcases hq with (rfl | rfl | rfl) <;> rcases hh with (rfl | rfl) <;> decide
  · have hj' : j < 2 := by rcases hh with rfl | rfl <;> exact hj
    interval_cases j <;>
      rcases hq with (rfl | rfl | rfl) <;> rcases hh with (rfl | rfl) <;> decide

theorem strict_unless_small {p q h : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hh : 3 ≤ h) (k : ℕ) (hk : 1 ≤ k) (hkd : k < (formula p q h).natDegree) :
    (formula p q h).coeff (k-1) * (formula p q h).coeff (k+1) ≤
      (formula p q h).coeff k ^ 2 := by
  obtain ⟨d,hA,hM,hsource,hspan⟩ := formula_expansion (h := h) hp.one_lt hq.one_lt
  have hkD : k < d := hkd.trans_le (natDegree_le_of_expansion hspan)
  by_cases hp3 : 3 ≤ p
  · have hm : 0 < low h := by unfold low; omega
    exact (strict_log_concavity hspan (large_prime hp hq hpq hp3 hh (hM _ hm)) hk hkD).le
  have hp2 : p = 2 := by have := hp.two_le; omega
  subst p
  by_cases h5 : 5 ≤ h
  · have hm : 1 < low h := by unfold low; omega
    exact (strict_log_concavity hspan (large_height hpq h5 (hM _ hm)) hk hkD).le
  by_cases hq9 : 9 ≤ q
  · exact (strict_log_concavity hspan (large_second_prime hq9 (by omega) hA) hk hkD).le
  have ho := hq.eq_two_or_odd.resolve_left (by omega)
  have hqsmall : q = 3 ∨ q = 5 ∨ q = 7 := by omega
  have hhsmall : h = 3 ∨ h = 4 := by omega
  have hlarge := finite_degree_bound hqsmall hhsmall hsource
  have hf := finite_cases hqsmall hhsmall ⟨k, by omega⟩ hk
  simpa only [finiteComparison, coeff_formula, finite_coefficient] using hf

end RatherSolution
