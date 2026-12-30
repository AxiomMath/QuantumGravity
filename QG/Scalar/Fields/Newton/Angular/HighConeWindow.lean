import QG.Scalar.Fields.Newton.Angular.HighConeDefect
import QG.Scalar.Fields.Newton.Angular.HighConeKernel
import QG.Scalar.Fields.Newton.Angular.HighConePoint
import QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators

/-! The loss in free energy minus momentum under the first localization
is arbitrarily small uniformly over the centre and the weak input ball. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Canonical.CellRegion Canonical.CellFrame
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_X)
open private positionBump_compactSupport positionBump_abs_le_one
  edgeTaper_measurable edgePrimeTaper_measurable edgeTaper_zero
  from QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators
open private weakNorm_physical from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private taper_abs from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- The width can be fixed at a given stage before the physical scale,
the incoming field and the localization centre have been chosen. -/
theorem high_cone_window (c : Constants) {j : ℕ} (hj : 3 ≤ j)
    {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) :
    let θ := fun k => trialThetaAtLowerEdge trialProfiles j 1 (omega c 1 k)
    let θ' := fun k => trialPrimeThetaAtLowerEdge j 1 (omega c 1 k)
    ∀ᶠ A : ℝ in atTop, ∀ {y : Amp}, X 2 y → normAmp y ≤ B → ∀ b,
      trialOrderedPhysicalDefect
        (trialLocalizedWave (fun s => trialPositionBump (A⁻¹ • s)) θ θ' b y) ≤
          trialOrderedPhysicalDefect y + ε := by
  intro θ θ'
  have hLength : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  let d := Real.exp (-(j:ℝ)^4) / c.length
  have hd : 0 < d := div_pos (Real.exp_pos _) hLength
  have hLower (k : Space3) (hk : θ k ≠ 0) : d ≤ ‖k‖ := by
    have h := (trialThetaAtLowerEdge_support trialProfiles hj (q := 1) le_rfl
      (subset_closure (show omega c 1 k ∈ Function.support
        (trialThetaAtLowerEdge trialProfiles j 1) from hk))).1
    exact (div_le_iff₀ hLength).mpr (by simpa only [omega,one_mul,mul_comm ‖k‖] using h)
  have hθ : Measurable θ := edgeTaper_measurable c trialProfiles j
  have hθ' : Measurable θ' := edgePrimeTaper_measurable c j
  have hθ₁ := fun k => trialThetaAtLowerEdge_range trialProfiles j 1 (omega c 1 k)
  have hθ'₁ := fun k => trialPrimeThetaAtLowerEdge_range j 1 (omega c 1 k)
  have hR := edgeTaper_zero c trialProfiles j hj (q := 1) le_rfl
  obtain ⟨_,_,hLocal⟩ := trialEinsteinInstalledLocalizer_bounds
    (trialPositionBump_contDiff 2) positionBump_compactSupport positionBump_abs_le_one
  obtain ⟨C,_,hKernel⟩ := trial_window_kernel_first_moment
  obtain ⟨η,hη,hDefect⟩ := high_cone_defect B ((Fintype.card Component : ℝ) * (2/d))
    ε hB (by positivity) hε
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (C/η)] with A hA hPrice y hy hSize b
  have hA₀ := zero_lt_one.trans_le hA
  obtain ⟨F,hF₀,hF,hFi,hMass,hPoint⟩ := hKernel A hA₀
  have hηF := hMass.trans ((div_le_iff₀ hA₀).mpr
    (by rw [mul_comm]; exact (div_le_iff₀ hη).mp hPrice))
  let U := trialLocalizedWave (fun s => trialPositionBump (A⁻¹ • s)) θ θ' b
  let L := newtonEdgeOperators c trialProfiles j hj (q := 1) le_rfl A hA₀
  obtain ⟨_,hBound⟩ := hLocal L hA hθ hθ₁ hR hθ' hθ'₁
  have hU (f : Amp) (hf : X 2 f) : X 2 (U f) ∧ normAmp (U f) ≤ normAmp f := by
    obtain ⟨hv,he,_⟩ := L.localize_apply b hf
    have hWeak := (hBound b).2.2 (trialStrongPoint hf)
    rw [← he,weakNorm_physical hv,weakNorm_physical hf] at hWeak
    exact ⟨hv,hWeak⟩
  refine hDefect hF hFi hF₀ hηF U hU y hy hSize fun ν hν => ?_
  have hg : Measurable (fun s : Space3 => trialPositionBump (A⁻¹ • s)) :=
    ((trialPositionBump_contDiff 0).continuous.comp (continuous_id.const_smul A⁻¹)).measurable
  exact trial_window_kernel_commutator_pointwise b hg (trialPositionBump_scaled_integrable A hA₀)
    hθ hθ' (taper_abs hθ₁) (taper_abs hθ'₁) hR
    (high_cone_angle_measurable ν) (high_cone_angle_abs_le hν) (K := 2/d) (by positivity)
    (fun p k _ hk => high_cone_angle_lipschitz ν p k hd (hLower k hk))
    hF hFi hF₀ (hPoint b) (amplitude_norm_of_X hy).1

end QG.Scalar.Fields
