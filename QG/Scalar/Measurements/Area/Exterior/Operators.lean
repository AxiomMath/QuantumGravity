import QG.Scalar.Measurements.Area.Exterior.Readout
import QG.Scalar.Measurements.Area.Exterior.ProjectionWeyl
import QG.Scalar.Measurements.Area.Synthesis.WhiteShift
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkFrame

/-! Closed exterior subspaces and the two bounded infrared corrections. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Boson QG.Recognition
open QG.Canonical.Null QG.Scalar.Laboratory QG.Scalar.Measurements.Area.Cone
open QG.Scalar.Measurements.Area.Physical QG.Scalar.Measurements.Area.Synthesis
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Measurements.Area.Exterior

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open private inverseScreen inverseScreen_rep from QG.Scalar.Measurements.Area.Synthesis.Projection
open private dialScreen_rep dialScreen_valid from QG.Scalar.Laboratory.Dials.DialOrderedSector
open private exteriorWhiteAmplitude_pair from QG.Scalar.Measurements.Area.Exterior.Commutant

/-- The literal real component of the measured white amplitude. -/
def measuredWhiteFrame (c : Constants) {I : Band} {Y : Profile} (hY : smoothList Y I.range)
    (imag : Bool) : realFrameSpace :=
  let v := inverseScreen c hY
  let f := frameRep (v : RealFrameAmbient)
  let hf := dialScreen_valid v
  if imag then whiteImag f hf else whiteReal f hf

theorem measuredWhiteScreen_eq (c : Constants) {I : Band} {Y : Profile}
    (hY : smoothList Y I.range) (imag : Bool) :
    measuredWhiteScreen c hY imag = whiteScreenInclusion (measuredWhiteFrame c hY imag) :=
  Subtype.ext (dialScreen_rep (whiteScreenInclusion (measuredWhiteFrame c hY imag)))

theorem whiteScreenInclusion_inner (u v : realFrameSpace) :
    ⟪whiteScreenInclusion u, whiteScreenInclusion v⟫_ℂ = (⟪u, v⟫_ℝ : ℂ) := by
  let fu := frameRep (u : RealFrameAmbient)
  let fv := frameRep (v : RealFrameAmbient)
  have hu : ampLp fu = (u : RealFrameAmbient) := dialScreen_rep (whiteScreenInclusion u)
  have hv : ampLp fv = (v : RealFrameAmbient) := dialScreen_rep (whiteScreenInclusion v)
  change ⟪(u : RealFrameAmbient), (v : RealFrameAmbient)⟫_ℂ = _
  rw [← hu, ← hv, ampLp_inner (frameRep_real u).1 (frameRep_real v).1]
  exact realFrame_pair_rep u v

private def measuredWhiteSpan (c : Constants) (I : Band) (imag : Bool) : Submodule ℝ realFrameSpace :=
  Submodule.span ℝ (range fun Y : {Y : Profile // smoothList Y I.range} =>
    measuredWhiteFrame c Y.property imag)

/-- Real exterior space for the marked interval. The imaginary slot is
the space of configurations orthogonal to all measured shifts. -/
def whiteExteriorSpace (c : Constants) (I : Band) (imag : Bool) : Submodule ℝ realFrameSpace :=
  (measuredWhiteSpan c I imag)ᗮ

theorem whiteExteriorSpace_closed (c : Constants) (I : Band) (imag : Bool) :
    IsClosed (whiteExteriorSpace c I imag : Set realFrameSpace) :=
  Submodule.isClosed_orthogonal _

instance whiteExteriorSpace_completeSpace (c : Constants) (I : Band) (imag : Bool) :
    CompleteSpace (whiteExteriorSpace c I imag) :=
  (whiteExteriorSpace_closed c I imag).completeSpace_coe

instance whiteExteriorSpace_hasOrthogonalProjection (c : Constants) (I : Band) (imag : Bool) :
    (whiteExteriorSpace c I imag).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace (whiteExteriorSpace c I imag)

theorem mem_whiteExteriorSpace_iff (c : Constants) (I : Band) (imag : Bool) (q : realFrameSpace) :
    q ∈ whiteExteriorSpace c I imag ↔ ∀ Y : Profile, ∀ hY : smoothList Y I.range,
      ⟪q, measuredWhiteFrame c hY imag⟫_ℝ = 0 := by
  refine (Submodule.mem_orthogonal' (measuredWhiteSpan c I imag) q).trans ?_
  constructor
  · intro h Y hY
    exact h _ (Submodule.subset_span (Set.mem_range_self
      (f := fun a : {Y : Profile // smoothList Y I.range} => measuredWhiteFrame c a.property imag)
      (⟨Y, hY⟩ : {Y : Profile // smoothList Y I.range})))
  · intro h v hv
    apply Submodule.span_induction (p := fun m _ => ⟪q,m⟫_ℝ = 0) _ _ _ _ hv
    · rintro _ ⟨Y, rfl⟩
      exact h Y.val Y.property
    · exact inner_zero_right _
    · intro _ _ _ _ h₁ h₂
      rw [inner_add_right, h₁, h₂, add_zero]
    · intro _ _ _ h₁
      rw [real_inner_smul_right, h₁, mul_zero]

theorem mem_whiteExteriorSpace_screen_iff (c : Constants) (I : Band) (imag : Bool) (q : realFrameSpace) :
    q ∈ whiteExteriorSpace c I imag ↔ ∀ Y : Profile, ∀ hY : smoothList Y I.range,
      ⟪whiteScreenInclusion q, measuredWhiteScreen c hY imag⟫_ℂ = 0 := by
  rw [mem_whiteExteriorSpace_iff]
  constructor
  · intro h Y hY
    rw [measuredWhiteScreen_eq, whiteScreenInclusion_inner, h Y hY, Complex.ofReal_zero]
  · intro h Y hY
    have hv := h Y hY
    rw [measuredWhiteScreen_eq, whiteScreenInclusion_inner, Complex.ofReal_eq_zero] at hv
    exact hv

theorem measuredWhiteFrame_shift (c : Constants) {I : Band} {Y : Profile}
    (hY : smoothList Y I.range) :
    shift ((markedModeInverse c I).inverse (transformShape Y)) =
       (2 : ℝ) • measuredWhiteFrame c hY true := by
  let v := inverseScreen c hY
  let f := frameRep (v : RealFrameAmbient)
  have hf : Amplitude f := dialScreen_valid v
  have hB : f = (markedModeInverse c I).inverse (transformShape Y) := inverseScreen_rep c hY
  change shift ((markedModeInverse c I).inverse (transformShape Y)) = (2 : ℝ) • whiteImag f hf
  rw [← hB]
  apply ext_inner_left ℝ
  intro q
  have hF : pairAmp (configuration q) f =
      pairAmp (configuration q) (configuration (whiteReal f hf) + Complex.I • configuration (whiteImag f hf)) :=
    realFrame_pair_congr EventuallyEq.rfl (whiteCoordinates_decompose hf)
  rw [shift_inner q hf, hF, pair_add_right (config_valid _) (amplitude_smul _ (config_valid _))
    (config_valid _), pair_smul_right, config_pair, config_pair,
    real_inner_smul_right q (whiteImag f hf) (2 : ℝ)]
  simp [Complex.mul_im]

theorem whiteExteriorSpace_shift {c : Constants} {I : Band} {q : realFrameSpace}
    (hq : q ∈ whiteExteriorSpace c I true) {Y : Profile} (hY : smoothList Y I.range) :
    ⟪q, shift ((markedModeInverse c I).inverse (transformShape Y))⟫_ℝ = 0 := by
  rw [measuredWhiteFrame_shift c hY, real_inner_smul_right q (measuredWhiteFrame c hY true) (2 : ℝ),
    (mem_whiteExteriorSpace_iff c I true q).mp hq Y hY, mul_zero]

theorem whiteInfraredCut_contract (β : ℝ) (q : realFrameSpace) :
    ‖whiteInfraredCut β q‖ ≤ ‖q‖ := by
  let P := areaEnclosureScreenMomentum
  have h := Events.contract ⟨P.P, P.unit, P.symm, P.inter⟩
    (measurableSet_Iic (a := β)) (whiteScreenInclusion q)
  rw [← whiteScreenInclusion.norm_map (whiteInfraredCut β q), whiteInfraredCut_screen,
    ← whiteScreenInclusion.norm_map q]
  exact h

theorem whiteInfraredResidual_contract (β : ℝ) (M : ℕ) (q : realFrameSpace) :
    ‖whiteInfraredResidual β M q‖ ≤ ‖q‖ := by
  have hOrth := whiteMomentProjection_orthogonal β M q q
  have hSum : whiteMomentProjection β M q + whiteInfraredResidual β M q = whiteInfraredCut β q := by
    simp only [whiteInfraredResidual, sub_apply]
    abel
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hOrth
  rw [hSum] at h
  exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by linarith only [h, sq_nonneg ‖whiteMomentProjection β M q‖])).trans (whiteInfraredCut_contract β q)

/-- Projection onto the chosen exterior space after removing the retained
infrared moments. Take `true` for the configuration operator U and
`false` for the shift operator V. -/
def whiteExteriorCorrection (c : Constants) (I : Band) (imag : Bool) (β : ℝ) (M : ℕ) :
    realFrameSpace →L[ℝ] realFrameSpace :=
  (whiteExteriorSpace c I imag).starProjection.comp (whiteInfraredResidual β M)

theorem whiteExteriorCorrection_norm_le (c : Constants) (I : Band) (imag : Bool) (β : ℝ) (M : ℕ) :
    ‖whiteExteriorCorrection c I imag β M‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro q
  rw [one_mul]
  exact ((whiteExteriorSpace c I imag).norm_starProjection_apply_le _).trans
    (whiteInfraredResidual_contract β M q)

theorem whiteExteriorCorrection_mem (c : Constants) (I : Band) (imag : Bool) (β : ℝ) (M : ℕ)
    (q : realFrameSpace) : whiteExteriorCorrection c I imag β M q ∈ whiteExteriorSpace c I imag :=
  (whiteExteriorSpace c I imag).starProjection_apply_mem _

theorem whiteExteriorCorrection_shift {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} {F : FlatInverse e H I}
    (hF : F.inverse = (markedModeInverse c I).inverse) (β : ℝ) (M : ℕ) (q : realFrameSpace)
    {Y : Profile} (hY : smoothList Y I.range) :
    ⟪whiteExteriorCorrection c I true β M q, shift (F.test Y)⟫_ℝ = 0 := by
  rw [QG.Canonical.Null.FlatInverse.test, hF]
  exact whiteExteriorSpace_shift (whiteExteriorCorrection_mem c I true β M q) hY

theorem whiteExteriorCorrection_rate (R : ℝ) (hR : 0 ≤ R) :
    ∃ C > 0, ∀ (c : Constants) (I : Band) (imag : Bool) (M : ℕ) (K : ℝ),
      2*I.B+|2*I.center| ≤ R → 400 ≤ K →
      let β := Real.exp (-K+2*Real.sqrt K)
      ‖whiteExteriorCorrection c I imag β M - whiteInfraredResidual β M‖ ≤
        C * Real.exp (-(9/10)*(M : ℝ)*K) := by
  obtain ⟨C, hC, hWitness⟩ := exists_infraredResidual_whiteWitness R hR
  refine ⟨C, hC, ?_⟩
  intro c I imag M K hRI hK β
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro q
  obtain ⟨v, _, hOrth, hDiff⟩ := hWitness c I imag M K hRI hK q
  let a := whiteInfraredResidual β M q
  have hv : v ∈ whiteExteriorSpace c I imag := (mem_whiteExteriorSpace_screen_iff c I imag v).2 hOrth
  have hnear : ‖a - (whiteExteriorSpace c I imag).starProjection a‖ ≤ ‖a-v‖ := by
    rw [← dist_eq_norm a, Submodule.dist_starProjection_eq_infDist, ← dist_eq_norm a v]
    exact Metric.infDist_le_dist_of_mem hv
  change ‖(whiteExteriorSpace c I imag).starProjection a-a‖ ≤ _
  calc
    _ = ‖a - (whiteExteriorSpace c I imag).starProjection a‖ := norm_sub_rev _ _
    _ ≤ ‖a-v‖ := hnear
    _ = ‖v-a‖ := norm_sub_rev _ _
    _ ≤ C * Real.exp (-(9/10)*(M : ℝ)*K) * ‖a‖ := hDiff
    _ ≤ _ := mul_le_mul_of_nonneg_left (whiteInfraredResidual_contract β M q) (by positivity)

theorem whiteExteriorSpace_pulledShift {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} (w : Field x)
    (F : FlatInverse e H I) (hF : F.inverse = (markedModeInverse c I).inverse)
    (S : Set Species) {L : ℝ} (hL : 0 < L) {q : realFrameSpace}
    (hq : q ∈ whiteExteriorSpace c I false) :
    unitaryOp (pulledWeyl w L (whiteShiftAmplitude q)) ∈
      commutant (pullOp (intervalTransport x L) '' intervalAlgebra w F S L) := by
  rw [pulledWeyl_unitaryOp, ← markPull_commutant]
  refine ⟨_, areaExteriorWeyl_mem_commutant w F S hL (whiteShiftAmplitude_valid q) ?_, rfl⟩
  intro Y _ hY
  rw [QG.Canonical.Null.FlatInverse.test, hF]
  have he : whiteShiftAmplitude q = exteriorWhiteAmplitude false (whiteScreenInclusion q) := by
    unfold whiteShiftAmplitude exteriorWhiteAmplitude
    rw [ite_eq_right (by decide : ¬ false = true), smul_smul, configuration]
    congr 1
    push_cast
    ring
  rw [he]
  exact exteriorWhiteAmplitude_pair c hY false _ (frameRep_real q)
    ((mem_whiteExteriorSpace_screen_iff c I false q).1 hq Y hY)

theorem whiteExteriorCorrection_pulledShift {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} (w : Field x)
    (F : FlatInverse e H I) (hF : F.inverse = (markedModeInverse c I).inverse)
    (S : Set Species) {L : ℝ} (hL : 0 < L) (β : ℝ) (M : ℕ) (q : realFrameSpace) :
    unitaryOp (pulledWeyl w L (whiteShiftAmplitude (whiteExteriorCorrection c I false β M q))) ∈
      commutant (pullOp (intervalTransport x L) '' intervalAlgebra w F S L) :=
  whiteExteriorSpace_pulledShift w F hF S hL (whiteExteriorCorrection_mem c I false β M q)

end QG.Scalar.Measurements.Area.Exterior
