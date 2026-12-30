import QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinCoherentCoordinates
import QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinOpticalModulation
import Mathlib.MeasureTheory.Function.Holder

/-! The joint free-time and spatial-momentum unitary in the original
Cartesian coefficient chart, acting on every polarization. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory QG.ScalarModel QG.Witness
open QG.Scalar.Microscopic
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Evaporation.ClockJoinPhysicalModulation

open ClockJoinCoherentCoordinates
open private ClockJoinOpticalModulation.phase from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinOpticalModulation
open private ampCoordinates from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinCoherentCoordinates
open private cartesianAmp from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalWaveProjection

private abbrev phaseFactor := ClockJoinOpticalModulation.phase

private theorem phase_norm (d : ℝ) (X p : Space3) : ‖phaseFactor d X p‖ = 1 := by
  simp only [phaseFactor, ClockJoinOpticalModulation.phase, norm_mul, cis,
    Complex.norm_exp_I_mul_ofReal, mul_one]

private theorem phase_zero (p : Space3) : phaseFactor 0 0 p = 1 := by
  simp [phaseFactor, ClockJoinOpticalModulation.phase, cis]

private theorem phase_add (d e : ℝ) (X Y p : Space3) :
    phaseFactor d X p * phaseFactor e Y p = phaseFactor (d + e) (X + Y) p := by
  have hCis (a b : ℝ) : cis a * cis b = cis (a + b) := by
    simp only [cis, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]
  unfold phaseFactor ClockJoinOpticalModulation.phase
  rw [mul_mul_mul_comm, hCis, hCis, inner_add_left]
  congr 2 <;> ring

private theorem phase_memLp (d : ℝ) (X : Space3) :
    MemLp (phaseFactor d X) ∞ (volume : Measure Space3) := by
  have hMeas : Measurable (phaseFactor d X) := by
    unfold phaseFactor ClockJoinOpticalModulation.phase cis
    fun_prop
  exact memLp_top_of_bound hMeas.aestronglyMeasurable 1
    (ae_of_all _ fun p => (phase_norm d X p).le)

private def modulationOperator (d : ℝ) (X : Space3) :
    CartesianCoefficients →L[ℂ] CartesianCoefficients :=
  ((ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2) ((phase_memLp d X).toLp (phaseFactor d X))

private theorem modulationOperator_ae (d : ℝ) (X : Space3) (u : CartesianCoefficients) :
    modulationOperator d X u =ᵐ[volume] fun p => phaseFactor d X p * u p :=
  ((ContinuousLinearMap.mul ℂ ℂ).coeFn_holder ((phase_memLp d X).toLp (phaseFactor d X)) u).trans
    ((phase_memLp d X).coeFn_toLp.mono fun p hp =>
      congrArg (fun z : ℂ => z * u p) hp)

private theorem modulationOperator_zero (u : CartesianCoefficients) :
    modulationOperator 0 0 u = u := by
  apply Lp.ext
  filter_upwards [modulationOperator_ae 0 0 u] with p hp
  rw [hp, phase_zero, one_mul]

private theorem modulationOperator_add (d e : ℝ) (X Y : Space3) (u : CartesianCoefficients) :
    modulationOperator d X (modulationOperator e Y u) =
      modulationOperator (d + e) (X + Y) u := by
  apply Lp.ext
  filter_upwards [modulationOperator_ae d X (modulationOperator e Y u),
    modulationOperator_ae e Y u, modulationOperator_ae (d + e) (X + Y) u] with p h₁ h₂ h₃
  rw [h₁, h₂, h₃, ← mul_assoc, phase_add]

/-- The simultaneous free-time and spatial phase on Cartesian momentum
coefficients. The inverse uses the opposite time and spatial shifts. -/
def cartesianModulation (d : ℝ) (X : Space3) :
    CartesianCoefficients ≃ₗᵢ[ℂ] CartesianCoefficients where
  toFun := modulationOperator d X
  invFun := modulationOperator (-d) (-X)
  left_inv u := by rw [modulationOperator_add, neg_add_cancel, neg_add_cancel, modulationOperator_zero]
  right_inv u := by rw [modulationOperator_add, add_neg_cancel, add_neg_cancel, modulationOperator_zero]
  map_add' := map_add _
  map_smul' := map_smul _
  norm_map' u := by
    change ‖modulationOperator d X u‖ = ‖u‖
    have hNorm : ∀ᵐ p ∂volume, ‖modulationOperator d X u p‖ = ‖u p‖ := by
      filter_upwards [modulationOperator_ae d X u] with p hp
      rw [hp, norm_mul, phase_norm, one_mul]
    exact le_antisymm (Lp.norm_le_norm_of_ae_le (hNorm.mono fun _ h => h.le))
      (Lp.norm_le_norm_of_ae_le (hNorm.mono fun _ h => h.ge))

/-- The literal multiplier hypothesis used for the optical tail identities. -/
theorem cartesianModulation_ae (d : ℝ) (X : Space3) (u : CartesianCoefficients) :
    ∀ᵐ p ∂volume, cartesianModulation d X u p =
      cis (-d * ‖p‖) * cis (-⟪X, p⟫_ℝ) * u p :=
  modulationOperator_ae d X u

theorem cartesianModulation_zero :
    cartesianModulation 0 0 = LinearIsometryEquiv.refl ℂ CartesianCoefficients :=
  LinearIsometryEquiv.ext modulationOperator_zero

theorem cartesianModulation_symm (d : ℝ) (X : Space3) :
    (cartesianModulation d X).symm = cartesianModulation (-d) (-X) :=
  LinearIsometryEquiv.ext fun _ => rfl

theorem cartesianModulation_add (d e : ℝ) (X Y : Space3) :
    (cartesianModulation e Y).trans (cartesianModulation d X) =
      cartesianModulation (d + e) (X + Y) :=
  LinearIsometryEquiv.ext (modulationOperator_add d e X Y)

/-- Apply the same Cartesian phase to every component of the installed
finite polarization carrier. -/
def physicalModulation (d : ℝ) (X : Space3) : Unitary PhysicalModes PhysicalModes :=
  LinearIsometryEquiv.piLpCongrRight 2 fun _ : Component => cartesianModulation d X

theorem physicalModulation_apply (d : ℝ) (X : Space3) (u : PhysicalModes.E) (j : Component) :
    physicalModulation d X u j = cartesianModulation d X (u j) := rfl

theorem physicalModulation_ae (d : ℝ) (X : Space3) (u : PhysicalModes.E) :
    let f : Component → CartesianCoefficients := fun j => u j
    let g : Component → CartesianCoefficients := fun j => physicalModulation d X u j
    ∀ᵐ p ∂volume, ∀ j, g j p = cis (-d * ‖p‖) * cis (-⟪X, p⟫_ℝ) * f j p :=
  ae_all_iff.mpr fun j => cartesianModulation_ae d X (u j)

theorem physicalModulation_zero :
    physicalModulation 0 0 = LinearIsometryEquiv.refl ℂ PhysicalModes.E := by
  apply LinearIsometryEquiv.ext
  intro u
  apply PiLp.ext
  exact fun j => modulationOperator_zero (u j)

theorem physicalModulation_symm (d : ℝ) (X : Space3) :
    (physicalModulation d X).symm = physicalModulation (-d) (-X) :=
  LinearIsometryEquiv.ext fun _ => rfl

theorem physicalModulation_add (d e : ℝ) (X Y : Space3) :
    (physicalModulation e Y).trans (physicalModulation d X) =
      physicalModulation (d + e) (X + Y) := by
  apply LinearIsometryEquiv.ext
  intro u
  apply PiLp.ext
  exact fun j => modulationOperator_add d e X Y (u j)

/-- The same joint phase on the original amplitude representatives. -/
def phaseAmp (d : ℝ) (X : Space3) (f : Amp) : Amp :=
  fun p j => cis (-d * ‖p‖) * cis (-⟪X, p⟫_ℝ) * f p j

/-- The joint phase preserves finite component norms and the physical screen. -/
theorem phaseAmp_valid (d : ℝ) (X : Space3) {f : Amp} (hf : Amplitude f) :
    Amplitude (phaseAmp d X f) := by
  refine ⟨fun j => (phase_memLp d X).smul (hf.1 j), ?_⟩
  exact hf.2.mono fun p h => QG.Boson.screen_smul (phaseFactor d X p) h

/-- The installed amplitude coordinates carry the literal amplitude
phase to the polarization unitary. -/
theorem ampCoordinates_phase (d : ℝ) (X : Space3) (f : {f : Amp // Amplitude f}) :
    ampCoordinates ⟨phaseAmp d X f.1, phaseAmp_valid d X f.2⟩ =
      physicalModulation d X (ampCoordinates f) := by
  apply PiLp.ext
  intro j
  change cartesianAmp (phaseAmp_valid d X f.2) j = cartesianModulation d X (cartesianAmp f.2 j)
  apply Lp.ext
  filter_upwards [((phaseAmp_valid d X f.2).1 j).coeFn_toLp,
    (f.2.1 j).coeFn_toLp, cartesianModulation_ae d X (cartesianAmp f.2 j)] with p h₁ h₂ h₃
  rw [h₁, h₃, h₂]
  rfl

end QG.Scalar.Evaporation.ClockJoinPhysicalModulation
