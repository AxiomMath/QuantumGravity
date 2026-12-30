import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderEnergy

/-! The energy identity for a variable symmetric time matrix. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Geometry.AuxiliaryPrice

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The real energy has one contribution from the rate of the time
matrix and two equal contributions from the rate of the state. -/
theorem hasDerivAt_symmetric_time_energy (M : ℝ → H →L[ℂ] H)
    (M' : H →L[ℂ] H) (u : ℝ → H) (t : ℝ) (v : H)
    (hM : HasDerivAt M M' t) (hu : HasDerivAt u v t)
    (hsymm : ∀ x y, ⟪M t x, y⟫_ℂ = ⟪x, M t y⟫_ℂ) :
    HasDerivAt (fun τ => (⟪u τ, M τ (u τ)⟫_ℂ).re)
      ((⟪u t, M' (u t)⟫_ℂ).re + 2 * (⟪u t, M t v⟫_ℂ).re) t := by
  let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  let R := ContinuousLinearMap.restrictScalarsL ℂ H H ℝ ℝ
  have hMR : HasDerivAt (fun τ => (M τ).restrictScalars ℝ) (M'.restrictScalars ℝ) t :=
    R.hasFDerivAt.comp_hasDerivAt t hM
  have hv : HasDerivAt (fun τ => M τ (u τ)) (M' (u t) + M t v) t :=
    hMR.clm_apply hu
  refine (hu.inner ℝ hv).congr_deriv ?_
  change (⟪u t, M' (u t) + M t v⟫_ℂ).re + (⟪v, M t (u t)⟫_ℂ).re = _
  have hcross : (⟪v, M t (u t)⟫_ℂ).re = (⟪u t, M t v⟫_ℂ).re := by
    calc
      _ = (⟪M t (u t), v⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) v (M t (u t))
      _ = _ := congrArg Complex.re (hsymm (u t) v)
  rw [inner_add_right, Complex.add_re, hcross]
  ring

/-- The signed energy rate for the symmetrized projected equation uses only
the time-coefficient rate, the principal commutators and the forcing. -/
theorem abs_deriv_symmetric_time_energy_le {ι : Type*} [Fintype ι]
    (P : H →L[ℂ] H) (A D : ι → H →L[ℂ] H)
    (hP : ∀ x y, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ)
    (hA : ∀ i x y, ⟪A i x, y⟫_ℂ = ⟪x, A i y⟫_ℂ)
    (hD : ∀ i x y, ⟪D i x, y⟫_ℂ = -⟪x, D i y⟫_ℂ)
    (hPc : ‖P‖ ≤ 1) (M : ℝ → H →L[ℂ] H) (M' : H →L[ℂ] H)
    (u : ℝ → H) (t : ℝ) (v f : H)
    (hM : HasDerivAt M M' t) (hu : HasDerivAt u v t)
    (hsymm : ∀ x y, ⟪M t x, y⟫_ℂ = ⟪x, M t y⟫_ℂ)
    (hflow : M t v = (∑ i, P (A i (D i (P (u t))))) + f) :
    |deriv (fun τ => (⟪u τ, M τ (u τ)⟫_ℂ).re) t| ≤
      (‖M'‖ + ∑ i, ‖(A i).comp (D i) - (D i).comp (A i)‖) * ‖u t‖ ^ 2 +
        2 * ‖u t‖ * ‖f‖ := by
  let w := u t
  let Z (i : ι) := P (A i (D i (P w)))
  have hsum : (⟪w, ∑ i, Z i⟫_ℂ).re = ∑ i, (⟪w, Z i⟫_ℂ).re := by
    rw [inner_sum]
    exact map_sum Complex.reCLM _ _
  have hnorm (B : H →L[ℂ] H) : |(⟪w, B w⟫_ℂ).re| ≤ ‖B‖ * ‖w‖ ^ 2 := by
    calc
      _ ≤ ‖⟪w, B w⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖w‖ * ‖B w‖ := norm_inner_le_norm _ _
      _ ≤ ‖w‖ * (‖B‖ * ‖w‖) := mul_le_mul_of_nonneg_left (B.le_opNorm _) (norm_nonneg _)
      _ = _ := by ring
  have hf : |2 * (⟪w, f⟫_ℂ).re| ≤ 2 * ‖w‖ * ‖f‖ := by
    rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)) (by norm_num)
  rw [(hasDerivAt_symmetric_time_energy M M' u t v hM hu hsymm).deriv, hflow]
  change |(⟪w, M' w⟫_ℂ).re + 2 * (⟪w, (∑ i, Z i) + f⟫_ℂ).re| ≤ _
  rw [inner_add_right, Complex.add_re, hsum, mul_add, Finset.mul_sum]
  calc
    _ ≤ |(⟪w, M' w⟫_ℂ).re| + (|∑ i, 2 * (⟪w, Z i⟫_ℂ).re| + |2 * (⟪w, f⟫_ℂ).re|) :=
      (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
    _ ≤ ‖M'‖ * ‖w‖ ^ 2 +
        ((∑ i, ‖(A i).comp (D i) - (D i).comp (A i)‖ * ‖w‖ ^ 2) + 2 * ‖w‖ * ‖f‖) := by
      exact add_le_add (hnorm M') (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => abs_sandwich_principal_energy_le P (A i) (D i)
          hP (hA i) (hD i) hPc w)) hf)
    _ = _ := by rw [← Finset.sum_mul, add_mul, add_assoc]

end QG.Scalar.Geometry.AuxiliaryPrice
