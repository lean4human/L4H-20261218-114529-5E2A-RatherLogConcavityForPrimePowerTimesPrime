-- trureturing-ref: 2cbbba09adc325846b4cd66b53dc96992094a15b
import Target
import RatherFiniteCases

open scoped Classical
open Polynomial Finset
open D5.S3.Combinatorics.Graph.ZeroDivisor
open D5.S3.StatisticalMechanics.HardCore.IndependentPartitionDeletion

private theorem RatherSolution.graph_eq_native (n : ℕ) [NeZero n] :
    RatherLogConcavityTarget.graphPolynomial n =
      independencePolynomial (Support.graph (ZMod n)) univ := by
  classical
  unfold RatherLogConcavityTarget.graphPolynomial independencePolynomial partition configurations
  simp only [Finset.prod_const]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext S
  simp only [mem_filter, mem_powerset, subset_univ, true_and]
  rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro p q h hp hq hpq hh
  let : NeZero (p^h*q) := ⟨Nat.mul_ne_zero (pow_ne_zero _ hp.ne_zero) hq.ne_zero⟩
  change ∀ k : ℕ, 1 ≤ k → k < (RatherLogConcavityTarget.graphPolynomial (p^h*q)).natDegree → _
  rw [RatherSolution.graph_eq_native,
    RatherGraphFormula.nativePolynomial_eq_formula hp hq hpq (by omega)]
  intro k hk hkD
  exact RatherSolution.strict_unless_small hp hq hpq hh k hk hkD
