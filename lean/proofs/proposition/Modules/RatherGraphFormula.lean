import RatherChain
import D5.S3.Combinatorics.Graph.ZeroDivisor.Rather.PrimePowerGraph

open Polynomial Finset RatherExpansion RatherChain
open D5.S3.Combinatorics.Graph.ZeroDivisor
open D5.S3.StatisticalMechanics.HardCore.IndependentPartitionDeletion

open scoped Classical

namespace RatherGraphFormula

def A (p q h : ℕ) := (q-1) * p^(h-1)
def T (p q h j : ℕ) := (q-1) * (p^(h-1) - p^j)
def U (p h j : ℕ) := p^h - p^(h-j)
def B (p h j : ℕ) := (p-1) * p^(h-j-1)
def low (h : ℕ) := (h+1)/2
def L (p q h j : ℕ) := T p q h j + U p h j
def M (p q h j : ℕ) := T p q h j + U p h (j+1)
def E (p q h j : ℕ) := T p q h j + U p h (h-j)

private theorem low_mem {h j : ℕ} :
    j ∈ (range h).filter (fun j => 2*j<h) ↔ j ∈ range (low h) := by
  simp only [low, mem_filter, mem_range]
  omega

private theorem U_step {p h j : ℕ} (hp : 1 ≤ p) (hj : j < h) :
    U p h j + B p h j = U p h (j+1) := by
  have he : h-j-1+1 = h-j := by omega
  have hpow : p^(h-j) ≤ p^h := Nat.pow_le_pow_right hp (by omega)
  have hpow' : p^(h-j-1) ≤ p^(h-j) := Nat.pow_le_pow_right hp (by omega)
  have hb : B p h j = p^(h-j) - p^(h-j-1) := by
    rw [B, Nat.sub_mul, one_mul, ← pow_succ', he]
  simp only [U, hb, show h-(j+1)=h-j-1 by omega]
  omega

private theorem L_add_B {p q h j : ℕ} (hp : 1 ≤ p) (hj : j < h) :
    L p q h j + B p h j = M p q h j := by
  simp only [L, M, Nat.add_assoc, U_step hp hj]

private theorem T_le_of_le {p q h i j : ℕ} (hp : 1 ≤ p) (hij : i ≤ j) :
    T p q h j ≤ T p q h i := by
  exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (Nat.pow_le_pow_right hp hij) _)

private theorem T_lt_of_lt {p q h i j : ℕ} (hp : 1 < p) (hq : 1 < q)
    (hij : i < j) (hj : j < h) : T p q h j < T p q h i := by
  have h1 : p^i < p^j := Nat.pow_lt_pow_right hp hij
  have h2 : p^j ≤ p^(h-1) := Nat.pow_le_pow_right hp.le (by omega)
  unfold T
  exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)

private theorem chain_link {p q h j : ℕ} (hp : 1 ≤ p) :
    L p q h j ≤ if j=0 then A p q h else M p q h (j-1) := by
  by_cases hj : j=0
  · subst j
    simp only [L, U, T, A, ite_true, Nat.sub_zero, Nat.sub_self, add_zero]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  · rw [ite_eq_right hj]
    simp only [L, M, Nat.sub_add_cancel (by omega : 1 ≤ j)]
    exact Nat.add_le_add_right (T_le_of_le hp (by omega)) _

private theorem high_below_low {p q h j : ℕ} (hp : 1 < p) (hq : 1 < q)
    (hj : j < h) (hhigh : h ≤ 2*j) :
    E p q h j < M p q h (h-j-1) ∧ h-j-1 < low h := by
  have hi : h-j-1 < j := by omega
  have ht := T_lt_of_lt (h := h) hp hq hi hj
  refine ⟨?_, by unfold low; omega⟩
  simp only [E, M, show h-j-1+1=h-j by omega]
  exact Nat.add_lt_add_right ht _

noncomputable def formula (p q h : ℕ) : Polynomial ℤ :=
  y^(A p q h) + (∑ j ∈ range (low h), (y^(M p q h j) - y^(L p q h j))) +
    ∑ j ∈ (range h).filter (fun j => h ≤ 2*j), (B p h j : Polynomial ℤ) * (X * y^(E p q h j))

theorem nativePolynomial_eq_formula {p q h : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hh : 0 < h) [NeZero (p^h*q)] :
    independencePolynomial (Support.graph (ZMod (p^h*q))) univ = formula p q h := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  rw [RatherCRT.independencePolynomial_primePower_mul_prime (p := p) (h := h) (q := q) hpq.ne hh]
  unfold formula A y
  congr 1
  · congr 1
    have hset : (range h).filter (fun j => 2*j<h) = range (low h) := by ext j; exact low_mem
    rw [hset]
    apply sum_congr rfl
    intro j hj
    have hj' : 2*j<h := (mem_filter.mp (low_mem.mpr hj)).2
    have hjh : j<h := by omega
    rw [show min j (h-j)=j by omega]
    change ((1+X)^(B p h j)-1) * (1+X)^(L p q h j) =
      (1+X)^(M p q h j) - (1+X)^(L p q h j)
    rw [sub_mul, one_mul, ← pow_add, Nat.add_comm, L_add_B hp.one_le hjh]
  · apply sum_congr rfl
    intro j hj
    have hhigh := (mem_filter.mp hj).2
    rw [show min j (h-j)=h-j by omega]
    unfold E T U B
    rw [mul_assoc]

theorem formula_expansion {p q h : ℕ} (hp : 1 < p) (hq : 1 < q) :
    ∃ d : ℕ, A p q h ≤ d ∧ (∀ j < low h, M p q h j ≤ d) ∧
      (d = A p q h ∨ ∃ j < low h, d = M p q h j) ∧ increments d (formula p q h - y^d) := by
  have hlocal (j : ℕ) (hj : j < low h) : L p q h j ≤ M p q h j := by
    have hj' : j<h := mem_range.mp (mem_filter.mp (low_mem.mpr (mem_range.mpr hj))).1
    rw [← L_add_B hp.le hj']
    omega
  obtain ⟨d,hA,hM,hsource,hchain⟩ := expanding_chain (A p q h) (low h) (L p q h) (M p q h)
    hlocal (fun j _ => chain_link hp.le)
  refine ⟨d,hA,hM,hsource,?_⟩
  have hhigh := increments_sum (d := d) ((range h).filter (fun j => h ≤ 2*j))
    (fun j => (B p h j : Polynomial ℤ) * (X * y^(E p q h j))) (by
    intro j hj
    obtain ⟨hj0,hj1⟩ := mem_filter.mp hj
    obtain ⟨hlt,hindex⟩ := high_below_low hp hq (mem_range.mp hj0) hj1
    exact increments_multiple (hlt.trans_le (hM _ hindex)) _)
  convert increments_add hchain hhigh using 1
  unfold formula
  ring


def formulaCoeff (p q h k : ℕ) : ℤ :=
  (A p q h).choose k +
    (∑ j ∈ range (low h), (((M p q h j).choose k : ℤ) - (L p q h j).choose k)) +
    if k=0 then 0 else ∑ j ∈ (range h).filter (fun j => h ≤ 2*j),
      (B p h j : ℤ) * (E p q h j).choose (k-1)

theorem coeff_formula (p q h k : ℕ) : (formula p q h).coeff k = formulaCoeff p q h k := by
  simp only [formula, formulaCoeff, coeff_add, finsetSum_coeff, coeff_sub, y,
    coeff_one_add_X_pow]
  cases k with
  | zero => simp
  | succ k => simp [coeff_natCast_mul, coeff_one_add_X_pow]

private theorem sum_B {p h : ℕ} (hp : 1 ≤ p) :
    (∑ j ∈ range h, B p h j) = p^h-1 := by
  have hpref (s : ℕ) (hs : s ≤ h) : (∑ j ∈ range s, B p h j) = U p h s := by
    induction s with
    | zero => simp [U]
    | succ s ih =>
      rw [sum_range_succ, ih (by omega), U_step hp (by omega)]
  simpa [U] using hpref h le_rfl

theorem coeff_one_formula {p q h : ℕ} (hp : 1 ≤ p) :
    (formula p q h).coeff 1 = ((A p q h : ℕ) : ℤ) + ((p^h-1 : ℕ) : ℤ) := by
  rw [coeff_formula]
  simp only [formulaCoeff, Nat.choose_one_right, Nat.one_ne_zero, ite_false, Nat.sub_self,
    Nat.choose_zero_right, Nat.cast_one, mul_one]
  have hlocal :
      (∑ j ∈ range (low h), ((M p q h j : ℤ) - (L p q h j : ℤ))) =
      ∑ j ∈ (range h).filter (fun j => 2*j<h), (B p h j : ℤ) := by
    have hset : (range h).filter (fun j => 2*j<h) = range (low h) := by ext j; exact low_mem
    rw [hset]
    apply sum_congr rfl
    intro j hj
    have hjh : j<h := mem_range.mp (mem_filter.mp (low_mem.mpr hj)).1
    have hs := congrArg (fun n : ℕ => (n : ℤ)) (L_add_B (q := q) hp hjh)
    push_cast at hs
    linarith only [hs]
  rw [hlocal, add_assoc]
  have hf := sum_filter_add_sum_filter_not (range h) (fun j => 2*j<h) (fun j => (B p h j : ℤ))
  simp only [not_lt] at hf
  rw [hf, ← Nat.cast_sum, sum_B hp]

end RatherGraphFormula
