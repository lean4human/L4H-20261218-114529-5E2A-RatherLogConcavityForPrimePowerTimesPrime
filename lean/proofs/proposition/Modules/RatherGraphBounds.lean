import RatherGraphFormula

open Polynomial Finset RatherExpansion RatherGraphFormula
open RatherCurvatureArithmetic

namespace RatherGraphBounds

private theorem coeff_one_as_rat {p q h : ℕ} (hp : 1 ≤ p) (hh : 1 ≤ h) :
    ((formula p q h).coeff 1 : ℚ) =
      (((q-1 : ℕ) : ℚ) + p) * ((p^(h-1) : ℕ) : ℚ) - 1 := by
  rw [coeff_one_formula hp]
  have he : p^h = p * p^(h-1) := by
    nth_rw 1 [← Nat.sub_add_cancel hh]
    exact pow_succ' _ _
  have hp1 : 1 ≤ p^h := Nat.one_le_pow _ _ hp
  push_cast [Nat.cast_sub hp1, A]
  have heQ : (p : ℚ)^h = (p : ℚ) * (p : ℚ)^(h-1) := by exact_mod_cast he
  rw [heQ]
  ring

theorem large_prime {p q h d : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hp3 : 3 ≤ p) (hh3 : 3 ≤ h) (hd : M p q h 0 ≤ d) :
    4*(formula p q h).coeff 1 ≤ 5*(d : ℤ) := by
  have hpodd := hp.eq_two_or_odd.resolve_left (by omega)
  have hqodd := hq.eq_two_or_odd.resolve_left (by omega)
  have hr : p+1 ≤ q-1 := by omega
  have hx : 9 ≤ p^(h-1) := calc
    9 = 3^2 := by decide
    _ ≤ p^2 := Nat.pow_le_pow_left hp3 _
    _ ≤ p^(h-1) := Nat.pow_le_pow_right hp.one_le (by omega)
  have he : p^h = p * p^(h-1) := by
    nth_rw 1 [← Nat.sub_add_cancel (by omega : 1 ≤ h)]
    exact pow_succ' _ _
  have hU : U p h 1 = (p-1) * p^(h-1) := by
    rw [U, he, Nat.sub_mul, one_mul]
  have hM : (M p q h 0 : ℚ) =
      (((q-1 : ℕ) : ℚ) + p - 1) * ((p^(h-1) : ℕ) : ℚ) - ((q-1 : ℕ) : ℚ) := by
    rw [M, hU, T, pow_zero]
    push_cast [Nat.cast_sub (show 1 ≤ p^(h-1) by omega), Nat.cast_sub hp.one_le]
    ring
  have hdQ : (M p q h 0 : ℚ) ≤ d := by exact_mod_cast hd
  rw [hM] at hdQ
  have hprime := minimum_degree_large_prime (p : ℚ) ((q-1 : ℕ) : ℚ) ((p^(h-1) : ℕ) : ℚ)
    (d : ℚ) (by exact_mod_cast hp3) (by exact_mod_cast hr) (by exact_mod_cast hx) hdQ
  rw [← coeff_one_as_rat hp.one_le (by omega : 1 ≤ h)] at hprime
  exact_mod_cast hprime

theorem large_height {q h d : ℕ} (hq : 2 < q) (hh : 5 ≤ h) (hd : M 2 q h 1 ≤ d) :
    4*(formula 2 q h).coeff 1 ≤ 5*(d : ℤ) := by
  have hz : 8 ≤ (2:ℕ)^(h-2) := calc
    8 = 2^3 := by decide
    _ ≤ 2^(h-2) := Nat.pow_le_pow_right (by decide) (by omega)
  have hx : (2:ℕ)^(h-1) = 2 * (2:ℕ)^(h-2) := by
    rw [show h-1 = h-2+1 by omega, pow_succ']
  have hy : (2:ℕ)^h = 4 * (2:ℕ)^(h-2) := by
    nth_rw 1 [show h=h-2+2 by omega]
    rw [pow_add, mul_comm]
    norm_num
  have hU : U 2 h 2 = 3 * (2:ℕ)^(h-2) := by
    rw [U, hy, show (3:ℕ)=4-1 by decide, Nat.sub_mul, one_mul]
  have hM : (M 2 q h 1 : ℚ) =
      (((q-1 : ℕ) : ℚ) + 3/2) * (((2:ℕ)^(h-1) : ℕ) : ℚ) - 2*((q-1 : ℕ) : ℚ) := by
    rw [M, hU, T, pow_one, hx]
    have hm : 2 ≤ 2 * (2:ℕ)^(h-2) := by omega
    push_cast [Nat.cast_sub hm]
    ring
  have hdQ : (M 2 q h 1 : ℚ) ≤ d := by exact_mod_cast hd
  rw [hM] at hdQ
  have hp : (16:ℕ) ≤ (2:ℕ)^(h-1) := by omega
  have hsize := minimum_degree_large_height ((q-1 : ℕ) : ℚ) (((2:ℕ)^(h-1) : ℕ) : ℚ)
    (d : ℚ) (by exact_mod_cast (show 2 ≤ q-1 by omega)) (by exact_mod_cast hp) hdQ
  have hc := coeff_one_as_rat (p := 2) (q := q) (h := h) (by decide) (by omega)
  change ((formula 2 q h).coeff 1 : ℚ) =
    (((q-1 : ℕ) : ℚ) + 2) * (((2:ℕ)^(h-1) : ℕ) : ℚ) - 1 at hc
  rw [← hc] at hsize
  exact_mod_cast hsize

theorem large_second_prime {q h d : ℕ} (hq : 9 ≤ q) (hh : 1 ≤ h) (hd : A 2 q h ≤ d) :
    4*(formula 2 q h).coeff 1 ≤ 5*(d : ℤ) := by
  have hdQ : (A 2 q h : ℚ) ≤ d := by exact_mod_cast hd
  simp only [A, Nat.cast_mul] at hdQ
  have hsize := minimum_degree_large_second_prime ((q-1 : ℕ) : ℚ) (((2:ℕ)^(h-1) : ℕ) : ℚ)
    (d : ℚ) (by exact_mod_cast (show 8 ≤ q-1 by omega)) (by positivity) hdQ
  have hc := coeff_one_as_rat (p := 2) (q := q) (h := h) (by decide) hh
  change ((formula 2 q h).coeff 1 : ℚ) =
    (((q-1 : ℕ) : ℚ) + 2) * (((2:ℕ)^(h-1) : ℕ) : ℚ) - 1 at hc
  rw [← hc] at hsize
  exact_mod_cast hsize

end RatherGraphBounds
