import QG.Scalar.Geometry.Normalization.EpochProjection
import QG.Scalar.Dynamics.Einstein.MarkedWords.CutImplementer
import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalTangent

/-! Screened real-linear maps as cut tangents on amplitude representatives. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open QG.Scalar.Geometry (amplitudeSpace amplitudePoint amplitudePoint_inner)
open private point_repr from QG.Scalar.Geometry.Normalization.EpochProjection

set_option autoImplicit false

private theorem screen_point_add {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    amplitudePoint (amplitude_add hf hg) = amplitudePoint hf + amplitudePoint hg :=
  Subtype.ext (ampLp_add hf hg)

private theorem screen_point_smul {f : Amp} (hf : Amplitude f) (s : ℝ) :
    amplitudePoint (line_valid hf s) = s • amplitudePoint hf :=
  Subtype.ext (ampLp_smul (s : ℂ) hf)

private theorem screen_point_ae {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (h : amplitudePoint hf = amplitudePoint hg) : f =ᵐ[volume] g := by
  have h' : ampLp f = ampLp g := congrArg Subtype.val h
  exact (frameRep_ampLp hf).symm.trans (h' ▸ frameRep_ampLp hg)

private def screenAction (F : amplitudeSpace →L[ℝ] amplitudeSpace) (f : Amp) : ValidAmp :=
  let rep := point_repr (F (amplitudePoint (Radiation.clockLabel f).property))
  ⟨rep.choose, rep.choose_spec.choose⟩

private theorem screenAction_point (F : amplitudeSpace →L[ℝ] amplitudeSpace) {f : Amp}
    (hf : Amplitude f) : amplitudePoint (screenAction F f).property = F (amplitudePoint hf) := by
  have h : amplitudePoint (Radiation.clockLabel f).property = amplitudePoint hf :=
    Subtype.ext (congrArg ampLp (Radiation.clockLabel_valid hf))
  exact (point_repr (F (amplitudePoint (Radiation.clockLabel f).property))).choose_spec.choose_spec.trans
    (congrArg F h)

private theorem screenAction_bound (F : amplitudeSpace →L[ℝ] amplitudeSpace) {f : Amp}
    (hf : Amplitude f) : normAmp (screenAction F f).val ≤ ‖F‖ * normAmp f := by
  have hInput : ‖amplitudePoint hf‖ = normAmp f := ampLp_norm hf
  have hOutput : ‖amplitudePoint (screenAction F f).property‖ = normAmp (screenAction F f).val :=
    ampLp_norm (screenAction F f).property
  rw [← hOutput, ← hInput, screenAction_point F hf]
  exact F.le_opNorm _

set_option maxHeartbeats 750000 in
set_option backward.isDefEq.respectTransparency false in
private theorem screenAction_bounded (F : amplitudeSpace →L[ℝ] amplitudeSpace) :
    BoundedReal (fun f => (screenAction F f).val) := by
  refine ⟨‖F‖, fun f hf => ⟨(screenAction F f).property, screenAction_bound F hf, ?_⟩⟩
  intro g hg s
  have hs : Amplitude (s • f) := line_valid hf s
  let hF := (screenAction F f).property
  let hG := (screenAction F g).property
  apply screen_point_ae (screenAction F (s • f + g)).property (amplitude_add (line_valid hF s) hG)
  rw [screenAction_point F (amplitude_add hs hg), screen_point_add hs hg,
    screen_point_add (line_valid hF s) hG, screen_point_smul hf s, screen_point_smul hF s,
    screenAction_point F hf, screenAction_point F hg, map_add, map_smul]

variable (T : amplitudeSpace ≃L[ℝ] amplitudeSpace)
  (hT : ∀ u v, (⟪T u,T v⟫_ℂ).im = (⟪u,v⟫_ℂ).im)

/-- A real symplectic equivalence of the screen determines a tangent on
amplitudes, with inverse and linearity understood Lebesgue almost everywhere. -/
def screenTangent : ScalarModel.Tangent where
  direct := fun f => (screenAction T.toContinuousLinearMap f).val
  inverse := fun f => (screenAction T.symm.toContinuousLinearMap f).val
  continuous := ⟨screenAction_bounded _, screenAction_bounded _⟩
  onto := by
    intro f hf
    let hd := (screenAction T.toContinuousLinearMap f).property
    let hi := (screenAction T.symm.toContinuousLinearMap f).property
    refine ⟨screen_point_ae (screenAction T.toContinuousLinearMap _).property hf ?_,
      screen_point_ae (screenAction T.symm.toContinuousLinearMap _).property hf ?_⟩
    · rw [screenAction_point _ hi, screenAction_point _ hf]
      exact T.apply_symm_apply _
    · rw [screenAction_point _ hd, screenAction_point _ hf]
      exact T.symm_apply_apply _
  symplectic := by
    intro f g hf hg
    rw [← amplitudePoint_inner (screenAction T.toContinuousLinearMap f).property
      (screenAction T.toContinuousLinearMap g).property,
      screenAction_point _ hf, screenAction_point _ hg, ← amplitudePoint_inner hf hg]
    exact hT _ _

theorem screenTangent_direct_amplitude (f : Amp) : Amplitude ((screenTangent T hT).direct f) :=
  (screenAction T.toContinuousLinearMap f).property

theorem screenTangent_inverse_amplitude (f : Amp) : Amplitude ((screenTangent T hT).inverse f) :=
  (screenAction T.symm.toContinuousLinearMap f).property

theorem screenTangent_direct_point {f : Amp} (hf : Amplitude f) :
    amplitudePoint (screenTangent_direct_amplitude T hT f) = T (amplitudePoint hf) :=
  screenAction_point T.toContinuousLinearMap hf

theorem screenTangent_inverse_point {f : Amp} (hf : Amplitude f) :
    amplitudePoint (screenTangent_inverse_amplitude T hT f) = T.symm (amplitudePoint hf) :=
  screenAction_point T.symm.toContinuousLinearMap hf

/-- Pointwise screened displacement covariance gives the inverse-label
covariance on every real Weyl line. -/
theorem screenTangent_implements {H : Hilbert} (S : Sectors H) (V : Unitary H H)
    (hCov : ∀ {f g : Amp} (hf : Amplitude f) (hg : Amplitude g),
      T (amplitudePoint hf) = amplitudePoint hg →
      ∀ v, S.displacement g (V v) = V (S.displacement f v)) :
    ImplementsCut S V (screenTangent T hT) := by
  intro f hf s v
  have hi := screenTangent_inverse_amplitude T hT f
  refine hCov (line_valid hi s) (line_valid hf s) ?_ v
  rw [screen_point_smul hi s, screen_point_smul hf s, screenTangent_inverse_point T hT hf,
    map_smul, T.apply_symm_apply]

section

local instance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E

private theorem screen_forward_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (U : E ≃L[ℝ] E)
    (hU : ∀ u v, (⟪U u,U v⟫_ℂ).im = (⟪u,v⟫_ℂ).im) :
    ‖U.toContinuousLinearMap‖ ≤ ‖U.symm.toContinuousLinearMap‖ := by
  let adjoint : E →L[ℝ] E := U.toContinuousLinearMap.adjoint
  have hAdjoint : ‖adjoint‖ = ‖U.toContinuousLinearMap‖ := ContinuousLinearMap.adjoint.norm_map _
  rw [← hAdjoint]
  apply adjoint.opNorm_le_bound U.symm.toContinuousLinearMap.opNorm_nonneg
  intro u
  change ‖U.toContinuousLinearMap.adjoint u‖ ≤ _
  rw [Radiation.symplectic_adjoint_apply U hU, norm_smul, norm_neg, Complex.norm_I, one_mul]
  simpa only [ContinuousLinearEquiv.coe_coe, norm_smul, Complex.norm_I, one_mul] using
    U.symm.toContinuousLinearMap.le_opNorm (Complex.I • u)

end

/-- The symplectic adjoint identity bounds the forward map by the same
operator norm bound as the inverse. -/
theorem screenTangent_bound {B : ℝ} (hB : 1 ≤ B) (hInv : ‖T.symm.toContinuousLinearMap‖ ≤ B) :
    Geometry.TangentBound B (screenTangent T hT) := by
  have hDirect : ‖T.toContinuousLinearMap‖ ≤ B := (screen_forward_norm T hT).trans hInv
  refine ⟨hB, fun f hf => ⟨?_, ?_⟩⟩
  · exact (screenAction_bound T.toContinuousLinearMap hf).trans
      (mul_le_mul_of_nonneg_right hDirect (Real.sqrt_nonneg _))
  · exact (screenAction_bound T.symm.toContinuousLinearMap hf).trans
      (mul_le_mul_of_nonneg_right hInv (Real.sqrt_nonneg _))

end QG.Scalar.Dynamics.Einstein
