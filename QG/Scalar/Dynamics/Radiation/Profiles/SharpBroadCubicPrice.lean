import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListBroadKernelDirection
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadTangentBound
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadVelocity
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadScalar

/-! The fixed-scale cubic prices in the ordinary amplitude norm. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering
open QG.Scalar.Integration.RegisteredSplitting (ramp profile profile_spec profile_edges)
open private normAmp_dilate from QG.Scalar.Fields.Operators.MarkedAmplitudeLimit
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ}

/-- The tangent kernel, signed velocity and scaled scalar use the same
annular factor and successive powers of the comoving centre norm. -/
theorem broad_cubic_price (C : WickVertexCubeFamily N) (w : SplittingWindows N c) :
    ∃ K ≥ (1:ℝ), ∀ {l : ℝ} (hl : 1 ≤ l) (i : ℕ) {f : Amp} (hf : Amplitude f),
      let s := idealColourCutRadius w i
      let u := wickVertexDyadicStageLength (w.J i)
      let d := normAmp (idealColourLocalCenter w i (dilate l (l • f)))
      let D := d/l
      let P := K*u^122*(d/s)
      let V := (-c.hbar/l) • newtonCubicVelocity C w i hl hf
      BroadTangentBound (fun v => broadKernelDirection C w i hl hf v.2) P ∧
        Amplitude V ∧ normAmp V ≤ P*D ∧ |newtonCubicScalar C w i l f/l^2| ≤ P*D^2 := by
  obtain ⟨K₁,_,hKernel⟩ := broad_kernel_direction_bound C w
  obtain ⟨K₂,_,hContact⟩ := idealColourContact_physical_norm C (ramp c) (profile_spec c).1
    (profile_edges c).1 (profile_edges c).2 w completedSectors
  obtain ⟨K₃,_,hScalar⟩ := broad_scalar_local C w
  let K := max 1 (max K₁ (max (4*K₂) K₃))
  have hK : 1 ≤ K := le_max_left ..
  have hK₁ : K₁ ≤ K := (le_max_left ..).trans (le_max_right ..)
  have hK₂' : 4*K₂ ≤ K := ((le_max_left ..).trans (le_max_right ..)).trans (le_max_right ..)
  have hK₃ : K₃ ≤ K := ((le_max_right ..).trans (le_max_right ..)).trans (le_max_right ..)
  refine ⟨K,hK,?_⟩
  intro l hl i f hf s u d D P V
  have hl₀ := zero_lt_one.trans_le hl
  have hs : 0 < s := zero_lt_one.trans_le (idealColourCut_radius_one w i)
  have hu : 0 ≤ u := zero_le_one.trans (idealColourCut_stage w i).1
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hD : 0 ≤ D := div_nonneg hd hl₀.le
  let coeff (k : ℝ) := k*u^122*(d/s)
  have hP : 0 ≤ P :=
    mul_nonneg (mul_nonneg (zero_le_one.trans hK) (pow_nonneg hu _)) (div_nonneg hd hs.le)
  have hCoeff {k : ℝ} (hk : k ≤ K) : coeff k ≤ P :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk (pow_nonneg hu _))
      (div_nonneg hd hs.le)
  have hTan : BroadTangentBound (fun v => broadKernelDirection C w i hl hf v.2) P := by
    apply BroadTangentBound.of_norm hP
    intro v
    obtain ⟨hv,_,hSize⟩ := hKernel hl i hf v.2
    refine ⟨hv,hSize.trans ?_⟩
    calc
      (K₁*u^122/s*d)*normAmp v.1 = coeff K₁ * normAmp v.1 := by dsimp only [coeff]; ring
      _ ≤ P*normAmp v.1 := mul_le_mul_of_nonneg_right (hCoeff hK₁) (Real.sqrt_nonneg _)
  let hX := dilate_valid hl₀ (line_valid hf l)
  let b := idealColourVelocity completedSectors c (newtonCubicBlock C w i) hX
  have hb : Amplitude b := idealColourVelocity_amplitude completedSectors c _ hX
  have hVelocity : Amplitude (newtonCubicVelocity C w i hl hf) :=
    dilate_valid (inv_pos.mpr hl₀) hb
  have hLocal := (idealColourVelocity_shell_local C (ramp c) (profile c)
    (profile_edges c).1 (profile_edges c).2 w completedSectors i (newtonCubicContact C w i)
    (newton_cubic_contacts C w i) hX).2.2
  have hPhysical : normAmp b ≤ (4/c.hbar)*(K₂*u^122/s)*d^2 :=
    hLocal.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hContact i (newtonCubicContact C w i) (newton_cubic_contacts C w i))
      (by positivity [c.quantum])) (sq_nonneg d))
  refine ⟨hTan,line_valid hVelocity _,?_,?_⟩
  · have hScale : normAmp V = (c.hbar/l)*normAmp b := by
      change normAmp ((-c.hbar/l) • newtonCubicVelocity C w i hl hf) = _
      rw [normAmp_real_smul _ hVelocity, neg_div, abs_neg,
        abs_of_nonneg (div_nonneg c.quantum.le hl₀.le)]
      change (c.hbar/l)*normAmp (dilate l⁻¹ b) = _
      rw [normAmp_dilate (inv_pos.mpr hl₀)]
    calc
      _ = (c.hbar/l)*normAmp b := hScale
      _ ≤ (c.hbar/l)*((4/c.hbar)*(K₂*u^122/s)*d^2) :=
        mul_le_mul_of_nonneg_left hPhysical (div_nonneg c.quantum.le hl₀.le)
      _ = coeff (4*K₂)*D := by
        dsimp only [coeff,D]
        field_simp [c.quantum.ne',hl₀.ne',hs.ne']
      _ ≤ P*D := mul_le_mul_of_nonneg_right (hCoeff hK₂') hD
  · rw [abs_div, abs_of_nonneg (sq_nonneg l)]
    calc
      _ ≤ (K₃*u^122/s*d^3)/l^2 := div_le_div_of_nonneg_right (hScalar hl i hf) (sq_nonneg l)
      _ = coeff K₃ * D^2 := by dsimp only [coeff,D]; rw [div_pow]; ring
      _ ≤ P*D^2 := mul_le_mul_of_nonneg_right (hCoeff hK₃) (sq_nonneg D)

end QG.Scalar.Dynamics.Radiation
