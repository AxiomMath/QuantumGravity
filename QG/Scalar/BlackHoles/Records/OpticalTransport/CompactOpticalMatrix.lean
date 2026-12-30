import QG.Scalar.BlackHoles.Records.OpticalTransport.ArmedOpticalLift

/-! The exact capped optical operator is a finite sum of installed matrix units. -/

noncomputable section
open scoped Classical InnerProductSpace
namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Recognition Witness
open QG.Canonical.RelayBank

open private occupationTotal occupations mem_occupations columnMap columnMap_adjoint
  occupationColumns_total from QG.Scalar.BlackHoles.Records.OpticalTransport.CappedOccupationLift

variable {c : Constants} {x : Realized c} {ι : Type} [Fintype ι]

private theorem compactMatrix_apply (A : Columns x.H (ι → ℕ)) (a b n : ι → ℕ)
    (v : A.rem.E) :
    Canonical.CompactModes.matrix A a b (A.V n v) = if b = n then A.V a v else 0 := by
  change columnMap A a ((columnMap A b).adjoint (A.V n v)) = _
  rw [columnMap_adjoint]
  split <;> simp [columnMap]

/-- The exact cap is imposed on the input of each matrix unit. A vacant
annihilation index has zero coefficient, including on the cap boundary. -/
theorem cappedOccupationLift_eq_compactMatrix (A : Columns x.H (ι → ℕ)) (cap : ℕ)
    (S : Op (Register ι)) :
    cappedOccupationLift A cap S =
      ∑ n ∈ occupations cap, ∑ j, ∑ i,
        let a := changeNumber n j (n j - 1)
        let z := ⟪ket i, S (ket j)⟫_ℂ * Real.sqrt (n j) * Real.sqrt ((a i : ℝ) + 1)
        z • Canonical.CompactModes.matrix A (changeNumber a i (a i + 1)) n := by
  apply onTotal (occupationColumns_total A)
  rintro ⟨n, v⟩
  let D (m : ι → ℕ) : Op x.H :=
    ∑ j, ∑ i,
      let a := changeNumber m j (m j - 1)
      let z := ⟪ket i, S (ket j)⟫_ℂ * Real.sqrt (m j) * Real.sqrt ((a i : ℝ) + 1)
      z • Canonical.CompactModes.matrix A (changeNumber a i (a i + 1)) m
  have h (m : ι → ℕ) : D m (A.V n v) =
      if m = n then QG.Canonical.RelayBank.lifted A (fun i j => ⟪ket i, S (ket j)⟫_ℂ) n v else 0 := by
    by_cases hm : m = n
    · subst m
      simp only [D, sum_apply, smul_apply, compactMatrix_apply, ite_true, QG.Canonical.RelayBank.lifted]
    · simp only [D, sum_apply, smul_apply, compactMatrix_apply, hm, ite_false, smul_zero,
        Finset.sum_const_zero]
  change cappedOccupationLift A cap S (A.V n v) = (∑ m ∈ occupations cap, D m) (A.V n v)
  rw [cappedOccupationLift_apply, sum_apply]
  simp only [h, Finset.sum_ite_eq', mem_occupations]

theorem cappedOccupationLift_mem_generated_of_matrix (A : Columns x.H (ι → ℕ)) (cap : ℕ)
    (S : Op (Register ι)) (G : Algebra x.H)
    (hA : ∀ a b, Canonical.CompactModes.matrix A a b ∈ generated G) :
    cappedOccupationLift A cap S ∈ generated G := by
  intro U hU
  rw [cappedOccupationLift_eq_compactMatrix]
  refine Commute.sum_left _ _ _ fun n _ =>
    Commute.sum_left _ _ _ fun j _ => Commute.sum_left _ _ _ fun i _ => ?_
  exact (hA _ _ U hU).smul_left _

variable {d : Mesh} {R : ℝ} {F : Barrier} {s₀ : ℕ} {t : Schedule F d R s₀}
variable {L : Route t} {H : ScalarModel.Null.Harmonics} {δ : ℝ}

theorem cappedBeltGenerator_mem_supportedLabels (B : Belt x H L δ) (q : ℝ) :
    cappedBeltGenerator B q ∈
      supportedLabels x {p | Lw d R*c.length/4 ≤ ‖p‖ ∧ ‖p‖ ≤ 8*Lw d R*c.length} :=
  cappedOccupationLift_mem_generated_of_matrix B.frame _ _ _ B.installed.localized

end QG.Scalar.Records
