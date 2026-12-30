import QG.Scalar.Fields.Newton.Readings.NewtonReadLine
import QG.Scalar.Dynamics.Radiation.Profiles.BroadProfileHessian
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadDifferentialAlgebra

/-! Separation of the free and remaining terms of the linear Newton reading. -/

noncomputable section

open scoped BigOperators ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Spectral QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- Summation of the first reading layer collects the common free direction
with its directional derivative as coefficient. -/
theorem high_read_first_variation (c : Constants) {d : ℕ} (g : (Fin d → ℝ) → ℝ)
    (x ρ : Fin d → ℝ) (R : Fin d → ValidAmp → Amp)
    (A : Fin d → Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy c.hbar 1)))
    (h : ∀ i, BroadHessianAt c
      (fun v => ρ i • (Complex.I • weightAmp (fun k => c.hbar * ‖k‖) v.val) + R i v) (A i)) :
    BroadHessianAt c
      (fun v => (fderiv ℝ g x ρ) • (Complex.I • weightAmp (fun k => c.hbar * ‖k‖) v.val) +
        newtonReadDirection g x (fun i => R i v))
      (newtonReadLayer g x A 1) := by
  rw [newton_read_layer_one]
  intro v hv
  let p : Amp := Complex.I • weightAmp (fun k => c.hbar * ‖k‖) v.val
  let coeff (i : Fin d) := fderiv ℝ g x (Pi.single i 1)
  have hBasis : (∑ i, ρ i • (Pi.single i 1 : Fin d → ℝ)) = ρ := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  have hApply : fderiv ℝ g x ρ = ∑ i, coeff i * ρ i := by
    conv_lhs => rw [← hBasis]
    simp only [map_sum, map_smul, smul_eq_mul, coeff]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  have hSum : (∑ i, coeff i • (ρ i • p + R i v)) =
      (fderiv ℝ g x ρ) • p + newtonReadDirection g x (fun i => R i v) := by
    rw [newtonReadDirection, hApply]
    simp only [smul_add, smul_smul, Finset.sum_add_distrib, Finset.sum_smul, coeff]
  change BroadHessian c v.val
    ((fderiv ℝ g x ρ) • p + newtonReadDirection g x (fun i => R i v))
    (∑ i, (coeff i : ℂ) • A i)
  rw [← hSum]
  let e : Fin d ↪ ℕ := Fin.valEmbedding
  let J := Finset.univ.map e
  let F := Function.extend e (fun i => coeff i • (ρ i • p + R i v)) 0
  let Q := Function.extend e (fun i => (coeff i : ℂ) • A i) 0
  have hTerm (j : ℕ) (hj : j ∈ J) : BroadHessian c v.val (F j) (Q j) := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
    simpa only [F, Q, e.injective.extend_apply, p] using ((h i).smul (coeff i)) v hv
  simpa only [J, F, Q, Finset.sum_map, e.injective.extend_apply] using
    BroadHessian.sum v.2 J hTerm

/-- The remaining first-layer direction varies continuously in every
required amplitude norm and has symmetric imaginary pairing. -/
theorem high_read_first_differential {d : ℕ} {I : Set ℝ} {g : (Fin d → ℝ) → ℝ}
    {x : ℝ → Fin d → ℝ} {R : Fin d → ValidAmp → Amp}
    (hg : ContDiff ℝ ∞ g) (hx : ContinuousOn x I)
    (hR : ∀ i, BroadDifferential I (fun _ => R i)) :
    BroadDifferential I (fun s v => newtonReadDirection g (x s) (fun i => R i v)) := by
  let e : Fin d ↪ ℕ := Fin.valEmbedding
  let J := Finset.univ.map e
  let term (i : Fin d) (s : ℝ) (v : ValidAmp) :=
    fderiv ℝ g (x s) (Pi.single i 1) • R i v
  let F := Function.extend e term 0
  have hTerm (j : ℕ) (hj : j ∈ J) : BroadDifferential I (F j) := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
    have hCoeff : Continuous (fun y => fderiv ℝ g y (Pi.single i 1)) :=
      (hg.continuous_fderiv (by simp)).clm_apply continuous_const
    simpa only [F, e.injective.extend_apply, term, Function.comp_apply] using
      (hR i).smul (hCoeff.comp_continuousOn hx)
  simpa only [J, F, Finset.sum_map, e.injective.extend_apply, term, newtonReadDirection] using
    BroadDifferential.sum J hTerm

end QG.Scalar.Fields
