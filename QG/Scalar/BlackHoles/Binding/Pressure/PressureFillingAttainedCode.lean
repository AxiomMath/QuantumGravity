import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingDiagonalAttainment

/-! Finite codes on a retained physical isometry at a prescribed log rank. -/

noncomputable section

open Set QG.ScalarModel

namespace QG.Scalar.Binding.PressureFillingAttainedCode

open QG.Scalar.Binding.PressureFillingDiagonalAttainment (floor_exp_log_window restrictCode)
open QG.Scalar.Records (labelIso labelIso_ket)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {H : Hilbert} {d : ℕ}

/-- Include the first `d` orthonormal coordinates into the original
retained coefficient space, with exact preservation of the input norm. -/
def attainedCoefficients (hFit : d ≤ Module.finrank ℂ E) : (Dits d).E →ₗᵢ[ℂ] E :=
  (stdOrthonormalBasis ℂ E).repr.symm.toLinearIsometry.comp (labelIso (Fin.castLEEmb hFit))

@[simp] theorem attainedCoefficients_ket (hFit : d ≤ Module.finrank ℂ E) (j : Fin d) :
    attainedCoefficients hFit (ket j) = stdOrthonormalBasis ℂ E (Fin.castLE hFit j) := by
  change (stdOrthonormalBasis ℂ E).repr.symm (labelIso (Fin.castLEEmb hFit) (ket j)) = _
  rw [labelIso_ket, ket, EuclideanSpace.basisFun_apply]
  exact (stdOrthonormalBasis ℂ E).repr_symm_single (Fin.castLE hFit j)

/-- The code uses the original retained isometry on the included
coordinates. -/
def attainedCode (V : E →ₗᵢ[ℂ] H.E) (hFit : d ≤ Module.finrank ℂ E) : Iso (Dits d) H :=
  restrictCode (V.comp (stdOrthonormalBasis ℂ E).repr.symm.toLinearIsometry) hFit

theorem attainedCode_apply (V : E →ₗᵢ[ℂ] H.E) (hFit : d ≤ Module.finrank ℂ E) (u : (Dits d).E) :
    attainedCode V hFit u = V (attainedCoefficients hFit u) :=
  rfl

@[simp] theorem attainedCode_ket (V : E →ₗᵢ[ℂ] H.E) (hFit : d ≤ Module.finrank ℂ E) (j : Fin d) :
    attainedCode V hFit (ket j) = V (stdOrthonormalBasis ℂ E (Fin.castLE hFit j)) := by
  rw [attainedCode_apply, attainedCoefficients_ket]

/-- Every point in the trimmed code range is an exact point in the
original retained range. -/
theorem attainedCode_range (V : E →ₗᵢ[ℂ] H.E) (hFit : d ≤ Module.finrank ℂ E) :
    range (attainedCode V hFit) ⊆ range V := by
  rintro _ ⟨u, rfl⟩
  exact ⟨attainedCoefficients hFit u, rfl⟩

/-- The actual physical code range has the selected dimension. -/
theorem attainedCode_finrank (V : E →ₗᵢ[ℂ] H.E) (hFit : d ≤ Module.finrank ℂ E) :
    Module.finrank ℂ (attainedCode V hFit).toLinearMap.range = d := by
  rw [LinearMap.finrank_range_of_inj (attainedCode V hFit).injective]
  simp

/-- Any full-range defect estimate relative to the input norm survives
coefficient restriction with the same constant. -/
theorem attainedCode_defect_le (V : E →ₗᵢ[ℂ] H.E) (hFit : d ≤ Module.finrank ℂ E)
    {defect : H.E → ℝ} {δ : ℝ} (hDefect : ∀ u, defect (V u) ≤ δ * ‖u‖) (u : (Dits d).E) :
    defect (attainedCode V hFit u) ≤ δ * ‖u‖ := by
  rw [attainedCode_apply]
  simpa only [LinearIsometry.norm_map] using hDefect (attainedCoefficients hFit u)

/-- Rounding the requested logarithm supplies an explicit positive `Dits`
code with the required log-rank window and literal range inclusion. -/
theorem exists_attained_code (V : E →ₗᵢ[ℂ] H.E) (hd : 0 < Module.finrank ℂ E) {y : ℝ}
    (hy : 0 ≤ y) (hTarget : y ≤ Real.log (Module.finrank ℂ E : ℝ)) :
    ∃ (d : ℕ) (hFit : d ≤ Module.finrank ℂ E),
      1 ≤ d ∧ Real.log (d : ℝ) ∈ Icc (y - Real.log 2) y ∧ range (attainedCode V hFit) ⊆ range V := by
  obtain ⟨hOne, hFit, hLog⟩ := floor_exp_log_window hd hy hTarget
  exact ⟨⌊Real.exp y⌋₊, hFit, hOne, hLog, attainedCode_range V hFit⟩

end QG.Scalar.Binding.PressureFillingAttainedCode
