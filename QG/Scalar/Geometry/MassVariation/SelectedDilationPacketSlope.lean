import QG.Scalar.Geometry.Dirichlet.SelectedDilationGerm
import QG.Scalar.Geometry.MassVariation.SelectedMassSlopeChart
import QG.Scalar.Geometry.Flow.WeightedDilationRay
import QG.Scalar.Geometry.MassVariation.MixedSelectedRemainders

/-! Classical scale slopes for the literal continuation solve. -/

noncomputable section
open Filter Set
open scoped Topology
namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Composite QG.Boson QG.Canonical
open QG.Canonical.BH.Calibration QG.Canonical.BH.RegularFlow

open private toEnergy_real_smul from QG.Scalar.Geometry.MassVariation.MassRayScale

/-- The selected affine packet has the derivative of the exact physical
dilation, multiplied by the entire signed load. -/
theorem continuation_selected_massSlope_of_scaleGen
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (a : ℝ) {v : Amp}
    (M : Branch (A.y a) (A.a a)) (hLift : M.lift = A.solve a)
    (hScale : scaleGen (toAmp units (A.y a)) v)
    (hv : SmoothEnergy (toEnergy units v)) (c : ℝ) :
    HasDerivAt (M.energy ∘ packet (A.y a) (c • v)) (c * M.energy (A.y a)) 0 := by
  have hOrbit := selectedScaleOrbit_hasDerivAt_six (A.lift a).2.1 (A.lift a).2.2.1 hScale hv
  exact continuation_selected_massSlope_of_dilationGerm A a M hLift hv hOrbit
    (continuation_selected_dilationGerm A a hOrbit.continuousAt) c

/-- At one stage, a bounded signed load and a bounded order-six scaling
direction give the compact-date classical receiver slope. Membership
in the tested subset can encode the nonblank condition. -/
theorem continuation_selected_scaleGen_packetSlope_uniform
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    (M : ∀ a, Branch (A.y a) (A.a a)) (v : ℝ → Amp) (c : ℝ → ℝ)
    {S : Set ℝ} {C V : ℝ} (hC : 0 ≤ C)
    (hSelected : ∀ a ∈ K, a ∈ S → (M a).lift = A.solve a)
    (hScale : ∀ a ∈ K, a ∈ S → scaleGen (toAmp units (A.y a)) (v a))
    (hSmooth : ∀ a ∈ K, a ∈ S → SmoothEnergy (toEnergy units (v a)))
    (hLoad : ∀ a ∈ K, a ∈ S → |c a| ≤ C)
    (hVelocity : ∀ a ∈ K, a ∈ S → xNorm 6 (toEnergy units (v a)) ≤ V) :
    ∀ ε > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ a ∈ K, a ∈ S →
      |R^2 * ((M a).energy (packet (A.y a) (c a • v a) (R⁻¹^2)) -
        (M a).energy (A.y a)) - c a * (M a).energy (A.y a)| ≤ ε := by
  let T : Set K := {a | (a : ℝ) ∈ S}
  have h := continuation_selected_loaded_packetSlope_eventually A hK
    (fun a : K => M a) (fun a : K => c a • v a)
    (fun a : K => c a * (M a).energy (A.y a)) (S := T) (L := 1 + C * V)
    (fun a ha => hSelected a a.2 ha) ?_ ?_ ?_
  · intro ε hε
    filter_upwards [h ε hε] with R hR a ha hS
    exact hR ⟨a, ha⟩ hS
  · intro a ha
    refine ⟨amplitude_smul (c a : ℂ) (hScale a a.2 ha).1, fun k => ?_⟩
    rw [toEnergy_real_smul]
    exact x_smul _ (hSmooth a a.2 ha k)
  · intro a ha
    rw [covarianceScale, toEnergy_real_smul, xNorm_smul _ (hSmooth a a.2 ha 6)]
    exact add_le_add (le_refl 1)
      (mul_le_mul (hLoad a a.2 ha) (hVelocity a a.2 ha) (xNorm_nonneg _ _) hC)
  · intro a ha
    exact (continuation_selected_massSlope_of_scaleGen A a (M a)
      (hSelected a a.2 ha) (hScale a a.2 ha) (hSmooth a a.2 ha) (c a)).deriv

end QG.Scalar.Geometry.Dirichlet
