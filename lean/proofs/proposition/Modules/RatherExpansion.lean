import RatherBinomial

open Polynomial Finset

namespace RatherExpansion

noncomputable def y : Polynomial ℤ := 1 + X

def increments (d : ℕ) (P : Polynomial ℤ) : Prop :=
  ∃ bins : List ℕ, (∀ m ∈ bins, m < d) ∧
    P = (bins.map fun m => X * y^m).sum

theorem increments_zero (d : ℕ) : increments d 0 := ⟨[], by simp, by simp⟩

theorem increments_add {d : ℕ} {P Q : Polynomial ℤ}
    (hP : increments d P) (hQ : increments d Q) : increments d (P + Q) := by
  obtain ⟨p, hp, rfl⟩ := hP
  obtain ⟨q, hq, rfl⟩ := hQ
  refine ⟨p ++ q, ?_, by simp⟩
  intro m hm
  rw [List.mem_append] at hm
  exact hm.elim (hp m) (hq m)

theorem increments_sum {α : Type*} {d : ℕ} (S : Finset α) (F : α → Polynomial ℤ)
    (h : ∀ i ∈ S, increments d (F i)) : increments d (∑ i ∈ S, F i) := by
  classical
  induction S using Finset.induction with
  | empty => simpa using increments_zero d
  | insert a S ha ih =>
    rw [sum_insert ha]
    exact increments_add (h a (mem_insert_self _ _))
      (ih fun i hi => h i (mem_insert_of_mem hi))

theorem increments_single {d m : ℕ} (hm : m < d) : increments d (X * y^m) := by
  refine ⟨[m], ?_, by simp⟩
  intro n hn
  simpa using (List.mem_singleton.mp hn ▸ hm)

theorem increments_multiple {d m : ℕ} (hm : m < d) (r : ℕ) :
    increments d ((r : Polynomial ℤ) * (X * y^m)) := by
  induction r with
  | zero => simpa using increments_zero d
  | succ r ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    exact increments_add ih (increments_single hm)

theorem increments_difference {d lo hi : ℕ} (hle : lo ≤ hi) (hd : hi ≤ d) :
    increments d (y^hi - y^lo) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction r with
  | zero => simpa using increments_zero d
  | succ r ih =>
    have hm : lo+r < d := by omega
    rw [show y^(lo+(r+1)) - y^lo = (y^(lo+r) - y^lo) + X * y^(lo+r) by
      rw [← Nat.add_assoc, pow_succ, y]
      ring]
    exact increments_add (ih (by omega) (by omega)) (increments_single hm)

private theorem coeff_expanded (d : ℕ) (bins : List ℕ) (k : ℕ) :
    (((y^d + (bins.map fun m => X*y^m).sum).coeff k : ℤ) : ℚ) =
      RatherBinomial.coefficient d (Finset.univ : Finset (Fin bins.length)) bins.get k := by
  have hsum :
      (bins.map fun m => X*y^m).sum = ∑ i : Fin bins.length, X*y^(bins.get i) := by
    rw [← List.sum_ofFn]
    have he := congrArg (List.map (fun m => X*y^m)) (List.ofFn_get bins)
    rw [List.map_ofFn] at he
    exact congrArg List.sum he.symm
  rw [hsum, coeff_add, finsetSum_coeff]
  push_cast
  cases k with
  | zero =>
    simp [RatherBinomial.coefficient, RatherBinomial.chooseQ, y, coeff_one_add_X_pow]
  | succ k =>
    simp [RatherBinomial.coefficient, RatherBinomial.chooseQ, y, coeff_one_add_X_pow]

theorem strict_log_concavity {P : Polynomial ℤ} {d k : ℕ}
    (hexp : increments d (P - y^d)) (hsize : 4 * P.coeff 1 ≤ 5 * (d : ℤ))
    (hk : 1 ≤ k) (hkd : k < d) :
    P.coeff (k-1) * P.coeff (k+1) < P.coeff k ^ 2 := by
  obtain ⟨bins, hbins, hP⟩ := hexp
  have heq : P = y^d + (bins.map fun m => X*y^m).sum := by
    linear_combination hP
  have hcoeff (j : ℕ) : (P.coeff j : ℚ) =
      RatherBinomial.coefficient d (Finset.univ : Finset (Fin bins.length)) bins.get j := by
    rw [heq]
    exact coeff_expanded d bins j
  have hfirst : (P.coeff 1 : ℚ) = (d : ℚ) + bins.length := by
    rw [hcoeff]
    simp [RatherBinomial.coefficient, RatherBinomial.chooseQ]
  have hsizeQ : 4 * (P.coeff 1 : ℚ) ≤ 5 * (d : ℚ) := by exact_mod_cast hsize
  rw [hfirst] at hsizeQ
  have hvalid : 4 * (Finset.univ : Finset (Fin bins.length)).card ≤ d := by
    simp only [Finset.card_univ, Fintype.card_fin]
    have ht : 4 * (bins.length : ℚ) ≤ d := by linarith
    exact_mod_cast ht
  have h := RatherBinomial.strictly_log_concave
    (Finset.univ : Finset (Fin bins.length)) bins.get
    (fun i _ => hbins (bins.get i) (List.get_mem _ _)) hvalid hk hkd
  simp only [← hcoeff] at h
  exact_mod_cast h

end RatherExpansion
