import Mathlib

namespace RatherCurvatureArithmetic

theorem product_bound (k a b u : ℚ)
    (hk : 1 ≤ k) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 1 ≤ u)
    (hcurvature : a - 2 * u + b ≤ 1 / (k + 1)) :
    k * (a * b) < (k + 1) * u ^ 2 := by
  let e := 1 / (2 * (k + 1))
  have hk' : 0 < k + 1 := by linarith
  have he : 0 < e := by dsimp [e]; positivity
  have heq : 2 * e * (k + 1) = 1 := by
    dsimp [e]
    field_simp
  have hs : (a + b) / 2 ≤ u + e := by
    calc
      (a + b) / 2 ≤ u + (1 / (k + 1)) / 2 := by linarith
      _ = u + e := by dsimp [e]; field_simp
  have qab : a * b ≤ (u + e) ^ 2 := by
    have hh := mul_nonneg
      (show 0 ≤ u + e - (a + b) / 2 by linarith)
      (show 0 ≤ u + e + (a + b) / 2 by linarith)
    nlinarith [sq_nonneg (a - b)]
  have ht : k * (2 * e) = 1 - 2 * e := by linarith only [heq]
  have hse : 0 < e * (2 * u - (1 / 2 : ℚ)) := by
    exact mul_pos he (by linarith)
  have hu' : 0 ≤ u * (u - 1) := mul_nonneg (by linarith) (by linarith)
  have hsq : k * (u + e)^2 < (k + 1) * u^2 := by
    have ht1 := congrArg (fun z : ℚ => z * u) ht
    have ht2 := congrArg (fun z : ℚ => z * e / 2) ht
    nlinarith [sq_nonneg e]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left qab (by linarith)) hsq

theorem rank_two_bound (d r t b : ℚ)
    (hd : 3 ≤ d) (hsize : 4 * r ≤ d)
    (ht : 0 ≤ t) (hb : 0 ≤ b) (hthird : b ≤ d*(d-1)*(d-2)/6 + (d-2)*t/2) :
    (d + r) * b < (d*(d-1)/2 + t)^2 := by
  have hd1 : 0 < d - 1 := by linarith
  have hd2 : 0 ≤ d - 2 := by linarith
  calc
    (d + r) * b ≤ (5*d/4) * b :=
      mul_le_mul_of_nonneg_right (by linarith) hb
    _ ≤ (5*d/4) * (d*(d-1)*(d-2)/6 + (d-2)*t/2) :=
      mul_le_mul_of_nonneg_left hthird (by linarith)
    _ < (d*(d-1)/2 + t)^2 := by
      have hconstant : 0 < d^2 * (d-1) * (d+4) :=
        mul_pos (mul_pos (by positivity) hd1) (by linarith)
      have hlinear : 0 ≤ d * (3*d+2) * t :=
        mul_nonneg (mul_nonneg (by positivity) (by positivity)) ht
      nlinarith [sq_nonneg t]

theorem minimum_degree_large_prime (p r power d : ℚ)
    (hp : 3 ≤ p) (hr : p + 1 ≤ r) (hpower : 9 ≤ power)
    (hmax : (r+p-1)*power-r ≤ d) :
    4*((r+p)*power-1) ≤ 5*d := by
  have h0 := mul_nonneg (show 0 ≤ r - p - 1 by linarith)
    (show 0 ≤ power - 5 by linarith)
  have h1 := mul_nonneg (show 0 ≤ 2*p - 4 by linarith)
    (show 0 ≤ power - 9 by linarith)
  nlinarith

theorem minimum_degree_large_height (r power d : ℚ)
    (hr : 2 ≤ r) (hpower : 16 ≤ power)
    (hmax : (r+3/2)*power-2*r ≤ d) :
    4*((r+2)*power-1) ≤ 5*d := by
  have h0 := mul_nonneg (show 0 ≤ r - 2 by linarith)
    (show 0 ≤ power - 10 by linarith)
  nlinarith

theorem minimum_degree_large_second_prime (r power d : ℚ)
    (hr : 8 ≤ r) (hpower : 0 ≤ power) (hmax : r*power ≤ d) :
    4*((r+2)*power-1) ≤ 5*d := by
  have h0 := mul_nonneg (show 0 ≤ r - 8 by linarith) hpower
  nlinarith

end RatherCurvatureArithmetic
