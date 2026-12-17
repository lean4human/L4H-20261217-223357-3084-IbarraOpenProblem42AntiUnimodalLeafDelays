-- trureturing-ref: f756fd7a6fd9869b09ad875b9114a42b6a8d663d
import Target

/-
Adapted from The Omega Institute's Trureturing (Apache-2.0).
https://github.com/the-omega-institute/trureturing/blob/f756fd7a6fd9869b09ad875b9114a42b6a8d663d/D5/S3/Combinatorics/PluckingPolynomial/IbarraOpenProblem42.lean
Lines 104–112 give the coefficient lemma, 144–165 give the witness and its
checks, and 167–180 give the strict-dip argument. The frozen target supplies
the corresponding forest, delay, plucking, and unimodality definitions.
-/

private theorem coeff_weightPolynomial (weights : List ℕ) (k : ℕ) :
    (Ibarra42WeightPolynomial weights).coeff k = weights.count k := by
  induction weights with
  | nil => simp [Ibarra42WeightPolynomial]
  | cons power rest ih =>
      by_cases h : power = k
      · subst power
        simp [Ibarra42WeightPolynomial, ih, Nat.add_comm]
      · simp [Ibarra42WeightPolynomial, ih, Polynomial.coeff_monomial, h]

private def branch (children : Ibarra42Forest Unit)
    (siblings : Ibarra42Forest Unit := .nil) : Ibarra42Forest Unit :=
  .cons () children siblings

private def leaf (siblings : Ibarra42Forest Unit := .nil) : Ibarra42Forest Unit :=
  branch .nil siblings

/-- The root branches are r-x-a and r-y-z. The branches below z are z-u-b and z-v-c. -/
private def witness : Ibarra42PlaneTree :=
  ⟨branch leaf (branch (branch (branch leaf (branch leaf))))⟩

private def witnessDelay : Ibarra42Delay witness := fun i =>
  ⟨if i.val = 2 then 3 else 1, by split <;> decide⟩

private theorem witness_antiUnimodal : Ibarra42AntiUnimodal witnessDelay := by
  right
  refine ⟨⟨0, by decide⟩, ?_⟩
  decide

private theorem witness_coefficients :
    (Ibarra42Plucking witness witnessDelay).coeff 10 = 8 ∧
    (Ibarra42Plucking witness witnessDelay).coeff 11 = 7 ∧
    (Ibarra42Plucking witness witnessDelay).coeff 12 = 8 := by
  simp only [Ibarra42Plucking, coeff_weightPolynomial]
  decide

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro claim
  obtain ⟨peak, _, increasing, decreasing⟩ := claim witness witnessDelay witness_antiUnimodal
  obtain ⟨h10, h11, h12⟩ := witness_coefficients
  have bound : 12 ≤ (Ibarra42Plucking witness witnessDelay).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [h12]; decide)
  by_cases h : 11 ≤ peak
  · have contra := increasing 10 11 (by decide) h
    rw [h10, h11] at contra
    omega
  · have contra := decreasing 11 12 (by omega) (by decide) bound
    rw [h11, h12] at contra
    omega
