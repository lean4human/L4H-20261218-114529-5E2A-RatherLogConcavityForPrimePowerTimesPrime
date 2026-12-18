import RatherCurvatureArithmetic
import D5.S3.Combinatorics.Graph.ZeroDivisor.RatherProblemOne

open Finset
open D5.S3.Combinatorics.Graph.ZeroDivisor.NormalizedCurvature

namespace RatherBinomial

def chooseQ (n k : ℕ) : ℚ := n.choose k

private theorem c_pos {n k : ℕ} (hk : k ≤ n) : 0 < chooseQ n k := by
  unfold chooseQ
  exact_mod_cast Nat.choose_pos hk

private theorem c_nonneg (n k : ℕ) : 0 ≤ chooseQ n k := by unfold chooseQ; positivity

private theorem choose_step (n j : ℕ) :
    chooseQ n (j+1) * (j+1) = chooseQ n j * ((n : ℚ)-j) := by
  by_cases hj : j ≤ n
  · have h := congrArg (fun t : ℕ => (t : ℚ)) (Nat.choose_succ_right_eq n j)
    simpa only [chooseQ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hj] using h
  · simp [chooseQ, Nat.choose_eq_zero_of_lt (by omega : n < j),
      Nat.choose_eq_zero_of_lt (by omega : n < j+1)]

private def g (n m j : ℕ) : ℚ := chooseQ m j / chooseQ n j

private theorem g_step_le {n m j : ℕ} (hm : m ≤ n) (hj : j < n) :
    g n m (j+1) ≤ g n m j := by
  have h1 := c_pos (show j ≤ n by omega)
  have h2 := c_pos (show j+1 ≤ n by omega)
  have hsub : (m : ℚ) - j ≤ (n : ℚ) - j := by
    have : (m : ℚ) ≤ n := by exact_mod_cast hm
    linarith
  unfold g
  rw [div_le_div_iff₀ h2 h1]
  have h := mul_le_mul_of_nonneg_left hsub (mul_nonneg (c_nonneg m j) h1.le)
  have hn := choose_step n j
  have hm' := choose_step m j
  refine le_of_mul_le_mul_right ?_ (show (0 : ℚ) < j + 1 by positivity)
  nlinarith [congrArg (fun t : ℚ => t * chooseQ m j) hn,
    congrArg (fun t : ℚ => t * chooseQ n j) hm']

private theorem g_curvature_le {n m j : ℕ} (hm : m ≤ n) (hj : 1 ≤ j) (hjn : j < n) :
    g n m (j-1) - 2*g n m j + g n m (j+1) ≤ 1 / chooseQ (j+1) 2 := by
  unfold g chooseQ
  rw [normalized_second_difference n m j hm hj hjn]
  have hv := Nat.add_choose_eq m (n-m) (j+1)
  rw [Nat.add_sub_of_le hm, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hv
  have hterm : m.choose (j-1) * (n-m).choose 2 ≤ n.choose (j+1) := by
    rw [hv]
    have h := Finset.single_le_sum (f := fun l => m.choose l * (n-m).choose (j+1-l))
      (s := range (j+1+1)) (fun l _ => Nat.zero_le _) (mem_range.mpr (by omega : j-1 < j+1+1))
    simpa only [show j+1-(j-1)=2 by omega] using h
  have h1 : 0 < (n.choose (j+1) : ℚ) := c_pos (by omega)
  have h2 : 0 < ((j+1).choose 2 : ℚ) := c_pos (by omega)
  have hterm' : (m.choose (j-1) : ℚ) * ((n-m).choose 2 : ℚ) ≤ n.choose (j+1) := by
    exact_mod_cast hterm
  calc
    _ ≤ (n.choose (j+1) : ℚ) / ((n.choose (j+1) : ℚ) * ((j+1).choose 2 : ℚ)) :=
      div_le_div_of_nonneg_right hterm' (mul_nonneg h1.le h2.le)
    _ = _ := by field_simp

private def increment (d m k : ℕ) : ℚ := chooseQ m (k-1) / chooseQ d k

private theorem increment_formula {d m k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) :
    increment d m k = (k : ℚ) / d * g (d-1) m (k-1) := by
  have hd : 1 ≤ d := by omega
  have hdQ : (d : ℚ) ≠ 0 := (show 0 < (d : ℚ) by exact_mod_cast hd).ne'
  have h1 := c_pos (show k ≤ d by omega)
  have h2 := c_pos (show k-1 ≤ d-1 by omega)
  have hChoose := congrArg (fun t : ℕ => (t : ℚ)) (Nat.choose_succ_succ' (d-1) (k-1))
  have hStep := congrArg (fun t : ℕ => (t : ℚ)) (Nat.choose_succ_right_eq (d-1) (k-1))
  have hE : (d-1)-(k-1) = d-k := by omega
  simp only [Nat.sub_add_cancel hd, Nat.sub_add_cancel hk, Nat.cast_add] at hChoose
  simp only [Nat.sub_add_cancel hk, Nat.cast_mul, hE, Nat.cast_sub hkd] at hStep
  have hScale : (k : ℚ) * chooseQ d k = (d : ℚ) * chooseQ (d-1) (k-1) := by
    change (chooseQ d k : ℚ) = chooseQ (d-1) (k-1) + chooseQ (d-1) k at hChoose
    change chooseQ (d-1) k * (k : ℚ) = chooseQ (d-1) (k-1) * ((d : ℚ)-k) at hStep
    nlinarith [congrArg (fun u : ℚ => u * (k : ℚ)) hChoose]
  unfold increment g
  field_simp [hdQ, h1.ne', h2.ne']
  nlinarith [congrArg (fun u : ℚ => u * chooseQ m (k-1)) hScale]

theorem increment_curvature {d m k : ℕ} (hm : m < d) (hk : 3 ≤ k) (hkd : k < d) :
    increment d m (k-1) - 2*increment d m k + increment d m (k+1) ≤
      2 / ((d : ℚ) * ((k : ℚ)-1)) := by
  have hdQ : (0 : ℚ) < d := by exact_mod_cast (show 0 < d by omega)
  have hkQ : (3 : ℚ) ≤ k := by exact_mod_cast hk
  have hkm : (0 : ℚ) < (k : ℚ)-1 := by linarith
  have hc := g_curvature_le (n := d-1) (m := m) (j := k-1)
    (by omega) (by omega) (by omega)
  have htop := g_step_le (n := d-1) (m := m) (j := k-1) (by omega) (by omega)
  have hbase := g_step_le (n := d-1) (m := m) (j := k-2) (by omega) (by omega)
  rw [show k-1+1 = k by omega] at htop
  rw [show k-2+1 = k-1 by omega] at hbase
  have hmono := htop.trans hbase
  rw [show k-1+1 = k by omega, show k-1-1 = k-2 by omega] at hc
  have hb : chooseQ k 2 = (k : ℚ) * ((k : ℚ)-1) / 2 := by
    exact Nat.cast_choose_two ℚ k
  rw [hb] at hc
  have hk0 : (0 : ℚ) < k := by linarith
  have hc' := mul_le_mul_of_nonneg_left hc (show (0 : ℚ) ≤ (k : ℚ) / d by positivity)
  have heq : (k : ℚ) / d * (1 / ((k : ℚ) * ((k : ℚ)-1) / 2)) =
      2 / ((d : ℚ) * ((k : ℚ)-1)) := by field_simp
  rw [heq] at hc'
  rw [increment_formula (m := m) (k := k-1) (by omega) (by omega),
    increment_formula (m := m) (k := k) (by omega) (by omega),
    increment_formula (m := m) (k := k+1) (by omega) (by omega)]
  simp only [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one, Nat.cast_add,
    show k-1-1 = k-2 by omega, Nat.add_sub_cancel]
  calc
    _ = (k : ℚ) / d * (g (d-1) m (k-2) - 2*g (d-1) m (k-1) + g (d-1) m k) +
        (g (d-1) m k - g (d-1) m (k-2)) / d := by ring
    _ ≤ _ := by
      have ht := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hmono) hdQ.le
      linarith only [hc', ht]


variable {ι : Type*}

def coefficient (d : ℕ) (family : Finset ι) (value : ι → ℕ) (k : ℕ) : ℚ :=
  chooseQ d k + if k = 0 then 0 else ∑ i ∈ family, chooseQ (value i) (k-1)

private def normalized (d : ℕ) (family : Finset ι) (value : ι → ℕ) (k : ℕ) : ℚ :=
  coefficient d family value k / chooseQ d k

private theorem normalized_formula (d : ℕ) (family : Finset ι) (value : ι → ℕ)
    {k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) :
    normalized d family value k = 1 + ∑ i ∈ family, increment d (value i) k := by
  unfold normalized coefficient
  rw [ite_eq_right (by omega : k ≠ 0), add_div, div_self (c_pos hkd).ne', Finset.sum_div]
  rfl

private theorem normalized_curvature {d k : ℕ} (family : Finset ι) (value : ι → ℕ)
    (hvalue : ∀ i ∈ family, value i < d) (hsize : 4*family.card ≤ d)
    (hk : 3 ≤ k) (hkd : k < d) :
    normalized d family value (k-1) - 2 * normalized d family value k +
      normalized d family value (k+1) ≤ 1 / ((k : ℚ)+1) := by
  rw [normalized_formula d family value (by omega) (by omega),
    normalized_formula d family value (by omega) (by omega),
    normalized_formula d family value (by omega) (by omega)]
  have hsum := Finset.sum_le_sum (s := family) fun i hi =>
    increment_curvature (hvalue i hi) hk hkd
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul] at hsum
  have hd : (0 : ℚ) < d := by exact_mod_cast (show 0 < d by omega)
  have hkQ : (3 : ℚ) ≤ k := by exact_mod_cast hk
  have hsizeQ : 4 * (family.card : ℚ) ≤ d := by exact_mod_cast hsize
  have hupper : (family.card : ℚ) * (2 / ((d : ℚ) * ((k : ℚ)-1))) ≤ 1 / ((k : ℚ)+1) := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (mul_pos hd (by linarith)) (by linarith)).mpr
    have h := mul_le_mul_of_nonneg_right hsizeQ (show (0 : ℚ) ≤ (k : ℚ)-1 by linarith)
    have h' := mul_nonneg (show 0 ≤ (family.card : ℚ) by positivity) (show 0 ≤ (k : ℚ)-3 by linarith)
    nlinarith only [h,h']
  linarith only [hsum, hupper]

private theorem binomial_product_bound {d k : ℕ} (hk : 1 ≤ k) :
    ((k : ℚ)+1) * (chooseQ d (k-1) * chooseQ d (k+1)) ≤ (k : ℚ) * chooseQ d k ^ 2 := by
  have hl := choose_step d (k-1)
  have hr := choose_step d k
  have he : (k-1)+1 = k := by omega
  simp only [he, Nat.cast_sub hk, Nat.cast_one] at hl
  have hprod : 0 ≤ chooseQ d (k-1) * chooseQ d k := mul_nonneg (c_nonneg ..) (c_nonneg ..)
  calc
    _ = chooseQ d (k-1) * chooseQ d k * ((d : ℚ)-k) := by linear_combination chooseQ d (k-1) * hr
    _ ≤ chooseQ d (k-1) * chooseQ d k * ((d : ℚ)-k+1) :=
      mul_le_mul_of_nonneg_left (by linarith) hprod
    _ = _ := by linear_combination -chooseQ d k * hl

theorem interior_from_three {d k : ℕ} (family : Finset ι) (value : ι → ℕ)
    (hvalue : ∀ i ∈ family, value i < d) (hsize : 4*family.card ≤ d)
    (hk : 3 ≤ k) (hkd : k < d) :
    coefficient d family value (k-1) * coefficient d family value (k+1) <
      coefficient d family value k ^ 2 := by
  let F := normalized d family value
  have hF (j : ℕ) (hj : 1 ≤ j) (hjd : j ≤ d) : 1 ≤ F j := by
    change 1 ≤ normalized d family value j
    rw [normalized_formula d family value hj hjd]
    have hsum : 0 ≤ ∑ i ∈ family, increment d (value i) j := Finset.sum_nonneg
      (fun i _ => div_nonneg (c_nonneg (value i) (j-1)) (c_nonneg d j))
    linarith only [hsum]
  have hs := normalized_curvature family value hvalue hsize hk hkd
  have hn := RatherCurvatureArithmetic.product_bound (k : ℚ) (F (k-1)) (F (k+1)) (F k)
    (by exact_mod_cast (show 1 ≤ k by omega))
    (by linarith [hF (k-1) (by omega) (by omega)])
    (by linarith [hF (k+1) (by omega) (by omega)])
    (hF k (by omega) (by omega)) hs
  have hb := binomial_product_bound (d := d) (by omega : 1 ≤ k)
  have hrepl (j : ℕ) (hj : j ≤ d) : F j * chooseQ d j = coefficient d family value j := by
    exact div_mul_cancel₀ _ (c_pos hj).ne'
  have hp : 0 ≤ F (k-1) * F (k+1) :=
    mul_nonneg (by linarith [hF (k-1) (by omega) (by omega)])
      (by linarith [hF (k+1) (by omega) (by omega)])
  have hpos : 0 < chooseQ d k ^ 2 := by positivity [c_pos hkd.le]
  have hl := mul_le_mul_of_nonneg_left hb hp
  have hr := mul_lt_mul_of_pos_right hn hpos
  have hf : ((k : ℚ)+1) * ((F (k-1)*chooseQ d (k-1)) * (F (k+1)*chooseQ d (k+1))) <
      ((k : ℚ)+1) * (F k * chooseQ d k)^2 := by nlinarith only [hl, hr]
  rw [hrepl _ (by omega), hrepl _ (by omega), hrepl _ (by omega)] at hf
  exact lt_of_mul_lt_mul_left hf (by positivity)


private theorem coefficient_zero (d : ℕ) (family : Finset ι) (value : ι → ℕ) :
    coefficient d family value 0 = 1 := by simp [coefficient, chooseQ]

private theorem coefficient_one (d : ℕ) (family : Finset ι) (value : ι → ℕ) :
    coefficient d family value 1 = (d : ℚ) + family.card := by
  simp [coefficient, chooseQ]

private theorem coefficient_two (d : ℕ) (family : Finset ι) (value : ι → ℕ) :
    coefficient d family value 2 = (d : ℚ) * ((d : ℚ)-1) / 2 + ∑ i ∈ family, (value i : ℚ) := by
  simp [coefficient, chooseQ, Nat.cast_choose_two]

private theorem c_three (d : ℕ) :
    chooseQ d 3 = (d : ℚ) * ((d : ℚ)-1) * ((d : ℚ)-2) / 6 := by
  have h := choose_step d 2
  norm_num at h
  have h2 : chooseQ d 2 = (d : ℚ) * ((d : ℚ)-1) / 2 := Nat.cast_choose_two ℚ d
  rw [h2] at h
  linarith only [h]

private theorem interior_one {d : ℕ} (family : Finset ι) (value : ι → ℕ)
    (hvalue : ∀ i ∈ family, value i < d) (hd : 2 ≤ d) :
    coefficient d family value 0 * coefficient d family value 2 <
      coefficient d family value 1 ^ 2 := by
  rw [coefficient_zero, coefficient_one, coefficient_two, one_mul]
  have hsum := Finset.sum_le_sum (s := family)
    (fun i hi => (show (value i : ℚ) ≤ (d : ℚ) by exact_mod_cast (hvalue i hi).le))
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  have hdQ : (2 : ℚ) ≤ d := by exact_mod_cast hd
  have hh : 0 ≤ (d : ℚ) * (family.card : ℚ) := by positivity
  nlinarith only [hsum, hh, sq_nonneg (family.card : ℚ), mul_pos
    (show (0 : ℚ) < d by linarith) (show (0 : ℚ) < (d : ℚ)+1 by linarith)]

private theorem interior_two {d : ℕ} (family : Finset ι) (value : ι → ℕ)
    (hvalue : ∀ i ∈ family, value i < d) (hsize : 4*family.card ≤ d) (hd : 3 ≤ d) :
    coefficient d family value 1 * coefficient d family value 3 <
      coefficient d family value 2 ^ 2 := by
  rw [coefficient_one, coefficient_two]
  have hdQ : (3 : ℚ) ≤ d := by exact_mod_cast hd
  have hs : 4 * (family.card : ℚ) ≤ d := by exact_mod_cast hsize
  have hn : 0 ≤ (∑ i ∈ family, (value i : ℚ)) := Finset.sum_nonneg fun i _ => by positivity
  have hb : 0 ≤ coefficient d family value 3 := by
    unfold coefficient
    rw [ite_eq_right (by decide : (3:ℕ) ≠ 0)]
    exact add_nonneg (c_nonneg ..) (Finset.sum_nonneg fun i _ => c_nonneg ..)
  apply RatherCurvatureArithmetic.rank_two_bound _ _ _ _ hdQ hs hn hb
  have hsum := Finset.sum_le_sum (s := family) (fun i hi => show
      chooseQ (value i) 2 ≤ (((d : ℚ)-2)/2) * (value i : ℚ) from by
    have hbound : (value i : ℚ) ≤ (d : ℚ)-1 := by
      have hi' : value i + 1 ≤ d := hvalue i hi
      have hc : (value i : ℚ) + 1 ≤ d := by exact_mod_cast hi'
      linarith
    have h2 : chooseQ (value i) 2 = (value i : ℚ) * ((value i : ℚ)-1)/2 := Nat.cast_choose_two ℚ _
    rw [h2]
    have hm := mul_le_mul_of_nonneg_left
      (show (value i : ℚ)-1 ≤ (d : ℚ)-2 by linarith) (show 0 ≤ (value i : ℚ) by positivity)
    linarith only [hm])
  rw [← Finset.mul_sum] at hsum
  simp only [coefficient, show (3 : ℕ) ≠ 0 by decide, ite_false, show 3-1=2 by decide, c_three]
  nlinarith only [hsum]

theorem strictly_log_concave {d k : ℕ} (family : Finset ι) (value : ι → ℕ)
    (hvalue : ∀ i ∈ family, value i < d) (hsize : 4*family.card ≤ d)
    (hk : 1 ≤ k) (hkd : k < d) :
    coefficient d family value (k-1) * coefficient d family value (k+1) <
      coefficient d family value k ^ 2 := by
  rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with (rfl | rfl | hk')
  · exact interior_one family value hvalue (by omega)
  · exact interior_two family value hvalue hsize (by omega)
  · exact interior_from_three family value hvalue hsize hk' hkd

end RatherBinomial
