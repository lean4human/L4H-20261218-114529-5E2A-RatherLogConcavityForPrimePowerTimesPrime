import RatherExpansion

open Polynomial Finset RatherExpansion

namespace RatherChain

theorem increments_mono {d e : ℕ} {P : Polynomial ℤ}
    (h : increments d P) (hle : d ≤ e) : increments e P := by
  obtain ⟨bins,hbins,hP⟩ := h
  exact ⟨bins, fun m hm => (hbins m hm).trans_le hle, hP⟩

theorem natDegree_le_of_expansion {d : ℕ} {P : Polynomial ℤ}
    (h : increments d (P - y^d)) : P.natDegree ≤ d := by
  obtain ⟨bins,hbins,hP⟩ := h
  have hs (j : ℕ) (hj : d < j) :
      ((bins.map fun m => X * y^m).sum : Polynomial ℤ).coeff j = 0 := by
    rw [show j = j-1+1 by omega]
    clear hP
    induction bins with
    | nil => simp
    | cons m bins ih =>
      have hm := hbins m List.mem_cons_self
      simp only [List.map_cons, List.sum_cons, coeff_add, coeff_X_mul]
      have hz : (y^m).coeff (j-1) = 0 := by
        rw [y, coeff_one_add_X_pow, Nat.choose_eq_zero_of_lt (by omega)]
        simp
      rw [hz, ih (fun v hv => hbins v (List.mem_cons_of_mem _ hv)), zero_add]
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  have hh := congrArg (fun Q : Polynomial ℤ => Q.coeff j) hP
  rw [hs j hj] at hh
  simp only [coeff_sub, y, coeff_one_add_X_pow, Nat.choose_eq_zero_of_lt hj,
    Nat.cast_zero, sub_zero] at hh
  exact hh

/-- Adjacent intervals can exchange their lower endpoints when a larger base
power appears. This yields a single highest binomial term. -/
theorem expanding_chain (A count : ℕ) (lower upper : ℕ → ℕ)
    (hlocal : ∀ j < count, lower j ≤ upper j)
    (hlink : ∀ j < count, lower j ≤ if j=0 then A else upper (j-1)) :
    ∃ d : ℕ, A ≤ d ∧ (∀ j < count, upper j ≤ d) ∧
      (d = A ∨ ∃ j < count, d = upper j) ∧
      increments d (y^A + ∑ j ∈ range count, (y^(upper j) - y^(lower j)) - y^d) := by
  induction count with
  | zero =>
    refine ⟨A, le_rfl, fun _ hj => by omega, Or.inl rfl, ?_⟩
    simpa using increments_zero A
  | succ n ih =>
    obtain ⟨d, hA, hupper, hsource, hincr⟩ := ih
      (fun j hj => hlocal j (by omega)) (fun j hj => hlink j (by omega))
    let bulk := y^A + ∑ j ∈ range n, (y^(upper j) - y^(lower j))
    by_cases hnew : upper n ≤ d
    · refine ⟨d, hA, ?_, ?_, ?_⟩
      · intro j hj
        rcases (show j<n ∨ j=n by omega) with hjn | rfl
        · exact hupper j hjn
        · exact hnew
      · exact hsource.imp_right (fun ⟨j,hj,h⟩ => ⟨j,by omega,h⟩)
      · rw [sum_range_succ]
        have hexact : increments d ((bulk - y^d) + (y^(upper n) - y^(lower n))) :=
          increments_add hincr (increments_difference (hlocal n (by omega)) hnew)
        convert hexact using 1
        dsimp [bulk]
        ring
    · have hnd : d ≤ upper n := (Nat.lt_of_not_ge hnew).le
      have hlower : lower n ≤ d := by
        have h := hlink n (by omega)
        by_cases hn0 : n = 0
        · exact (by simpa [hn0] using h : lower n ≤ A).trans hA
        · exact (by simpa [hn0] using h : lower n ≤ upper (n-1)).trans
            (hupper _ (by omega))
      refine ⟨upper n, hA.trans hnd, ?_, Or.inr ⟨n, Nat.lt_succ_self _, rfl⟩, ?_⟩
      · intro j hj
        rcases (show j<n ∨ j=n by omega) with hjn | rfl
        · exact (hupper j hjn).trans hnd
        · rfl
      · rw [sum_range_succ]
        have hexact : increments (upper n) ((bulk - y^d) + (y^d - y^(lower n))) :=
          increments_add (increments_mono hincr hnd) (increments_difference hlower hnd)
        convert hexact using 1
        dsimp [bulk]
        ring

end RatherChain
