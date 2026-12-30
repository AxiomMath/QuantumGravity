import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCappedJointSymbol
import QG.Scalar.Fields.Operators.Extension

/-! The exact Weyl and Stone conjugation for arbitrary physical
amplitudes, including weighted rows outside the active chart. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace NNReal

attribute [local instance] InnerProductSpace.complexToReal
open QG.ScalarModel (Amp Amplitude Constants Realized pairAmp Spectrum Stone Graph)
open QG.Recognition (transferGraph)
open QG.Boson QG.Spectral

namespace QG.Scalar.Laboratory

open QG.Scalar.Evaporation.TerminalSymplecticPath
open QG.Scalar.Evaporation.TerminalQuadraticGraph
open QG.Scalar.Evaporation.TerminalQuadraticCompactTransport
open QG.Scalar.Evaporation.TerminalQuadraticFrameCoordinates
open QG.Scalar.Microscopic (RemainderAmplitude)
open private near_of_log from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalQuadraticCompactTransport
open private physicalWeyl_congr physicalWeyl_mul from QG.Scalar.Geometry.Normalization.PriorGaussianFockTransfer
open private amplitudeAt_mem from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalQuadraticFrameCoordinates
open private chartEmbedding chartEmbedding_apply from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDatePhysicalCappedTransport

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1600000

variable {ι : Type*} {g : ι → Amp} (P : PhaseChart g)

private def phaseRead : RealFrameAmbient →L[ℝ] Phase P.n := by
  letI : FiniteDimensional ℂ (commonSpan g) := P.basis.toBasis.finiteDimensional_of_finite
  exact P.coordinates.toLinearIsometry.toContinuousLinearMap.comp
    ((commonSpan g).orthogonalProjectionOnto.restrictScalars ℝ)

/-- Send the active amplitude by the literal matrix, preserving its
original orthogonal complement. -/
def oneDateCappedLiftLabel (M : Phase P.n →L[ℝ] Phase P.n) (f : Amp) : Amp :=
  let z := phaseRead P (ampLp f)
  P.amplitudeAt (M z) + (f - P.amplitudeAt z)

theorem oneDateCappedLiftLabel_valid (M : Phase P.n →L[ℝ] Phase P.n) {f : Amp} (hf : Amplitude f) :
    Amplitude (oneDateCappedLiftLabel P M f) :=
  amplitude_add (P.amplitudeAt_valid _) (amplitude_sub hf (P.amplitudeAt_valid _))

private theorem labelSpectator_orth {f : Amp} (hf : Amplitude f) :
    ampLp (f - P.amplitudeAt (phaseRead P (ampLp f))) ∈ (commonSpan g)ᗮ := by
  let : FiniteDimensional ℂ (commonSpan g) := P.basis.toBasis.finiteDimensional_of_finite
  rw [ampLp_sub hf (P.amplitudeAt_valid _), P.ampLp_amplitudeAt]
  change ampLp f -
    (P.coordinates.symm (P.coordinates ((commonSpan g).orthogonalProjectionOnto (ampLp f))) :
      RealFrameAmbient) ∈ (commonSpan g)ᗮ
  rw [P.coordinates.symm_apply_apply]
  exact (commonSpan g).sub_starProjection_mem_orthogonal (ampLp f)

private theorem phaseRead_eq_adjoint : phaseRead P = (chartEmbedding P).adjoint := by
  let : FiniteDimensional ℂ (commonSpan g) := P.basis.toBasis.finiteDimensional_of_finite
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℝ
  intro y
  rw [adjoint_inner_right]
  let z : realSpan g := (commonSpan g).orthogonalProjectionOnto x
  let u := P.coordinates.symm y
  have hRead : phaseRead P x = P.coordinates z := rfl
  have hEmb : chartEmbedding P y = (u : RealFrameAmbient) := rfl
  have hCoord : ⟪y, P.coordinates z⟫_ℝ = ⟪u, z⟫_ℝ := by
    have he := P.coordinates.inner_map_map u z
    rw [P.coordinates.apply_symm_apply y] at he
    exact he
  have hSub : ⟪u, z⟫_ℝ = RCLike.re ⟪(u : RealFrameAmbient), (z : RealFrameAmbient)⟫_ℂ := by
    rw [← real_inner_eq_re_inner ℂ]
    rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
    rfl
  rw [hRead, hEmb, hCoord, hSub, real_inner_eq_re_inner ℂ]
  exact congrArg Complex.re ((commonSpan g).inner_orthogonalProjectionOnto_eq_of_mem_left u x)

/-- The full Weyl label is the identity plus the same ambient defect
used in the capped one-particle coefficients. -/
theorem oneDateCappedLiftLabel_ambient (M : Phase P.n →L[ℝ] Phase P.n) {f : Amp} (hf : Amplitude f) :
    ampLp (oneDateCappedLiftLabel P M f) = (1 + oneDateAmbientPhaseDefect P M) (ampLp f) := by
  dsimp only [oneDateCappedLiftLabel]
  rw [ampLp_add (P.amplitudeAt_valid _) (amplitude_sub hf (P.amplitudeAt_valid _)),
    ampLp_sub hf (P.amplitudeAt_valid _)]
  simp only [← chartEmbedding_apply, phaseRead_eq_adjoint, oneDateAmbientPhaseDefect, add_apply,
    comp_apply, sub_apply, map_sub]
  abel

private theorem oneDateCappedLiftLabel_line (M : Phase P.n →L[ℝ] Phase P.n)
    {f : Amp} (hf : Amplitude f) (a : ℝ) :
    ampLp (oneDateCappedLiftLabel P M (a • f)) = ampLp (a • oneDateCappedLiftLabel P M f) := by
  have hLine (k : Amp) (hk : Amplitude k) : ampLp (a • k) = a • ampLp k := by
    change ampLp ((a : ℂ) • k) = _
    exact ampLp_smul _ hk
  have haf : Amplitude (a • f) := amplitude_smul (a : ℂ) hf
  rw [oneDateCappedLiftLabel_ambient P M haf, hLine f hf, map_smul,
    hLine _ (oneDateCappedLiftLabel_valid P M hf), oneDateCappedLiftLabel_ambient P M hf]

/-- Both directions of the actual ordered lift transport all Weyl
labels, with the same orthogonal spectator term. -/
theorem oneDateCappedLift_fullWeyl {c : Constants} (x : Realized c)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {J₀ : (E →L[ℝ] E)ˣ} {A Δ : E →L[ℝ] Phase P.n}
    (T : CompactTransport (positionMomentumUnit P.n) J₀ A Δ)
    (hSmall : (transportMajorant (positionMomentumUnit P.n) J₀ A Δ : ℝ) ≤ Real.log (3 / 2))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (U : (Phase P.n →L[ℝ] Phase P.n)ˣ)
    (hU : (↑U : Phase P.n →L[ℝ] Phase P.n) = phaseMap P.n (T.classical.matrix t))
    {f : Amp} (hf : Amplitude f) :
    let V := pathLift x P.modes P.valid P.gram T.classical (near_of_log hSmall) t
    (∀ v, V (x.F.D f v) = x.F.D (oneDateCappedLiftLabel P (↑U) f) (V v)) ∧
      (∀ v, V.symm (x.F.D f v) = x.F.D (oneDateCappedLiftLabel P (↑U⁻¹) f) (V.symm v)) := by
  intro V
  let z := phaseRead P (ampLp f)
  let r := f - P.amplitudeAt z
  have hr : Amplitude r := amplitude_sub hf (P.amplitudeAt_valid _)
  have hOrth := labelSpectator_orth P hf
  have hPair (y : Phase P.n) : pairAmp (P.amplitudeAt y) r = 0 := by
    rw [← ampLp_inner (P.amplitudeAt_valid _) hr]
    exact (Submodule.mem_orthogonal _ _).mp hOrth _ (amplitudeAt_mem P y)
  let s : RemainderAmplitude P.modes := ⟨⟨r, hr⟩, fun i => by
    rw [← ampLp_inner (P.valid i) hr, P.representatives]
    exact (Submodule.mem_orthogonal _ _).mp hOrth _ (P.basis i).property⟩
  have hProduct (y : Phase P.n) (v : x.H.E) :
      x.F.D (P.amplitudeAt y) (x.F.D r v) = x.F.D (P.amplitudeAt y + r) v := by
    rw [physicalWeyl_mul x.F (P.amplitudeAt_valid _) hr, ordinaryPhase, hPair,
      Complex.zero_im, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul]
  have hSplit (v : x.H.E) : x.F.D f v = x.F.D (P.amplitudeAt z) (x.F.D r v) := by
    rw [hProduct, show P.amplitudeAt z + r = f by dsimp only [r]; abel]
  have hSpect (v : x.H.E) : V (x.F.D r v) = x.F.D r (V v) :=
    pathLift_spectator x P.modes P.valid P.gram T.classical (near_of_log hSmall) t s v
  have hSpectInv (v : x.H.E) : V.symm (x.F.D r v) = x.F.D r (V.symm v) := by
    apply V.injective
    rw [V.apply_symm_apply, hSpect, V.apply_symm_apply]
  have hActive := oneDatePhysicalCappedLift_weyl P x T hSmall ht U hU
  constructor <;> intro v <;> rw [hSplit v]
  · rw [(hActive z (x.F.D r v)).1, hSpect, hProduct]
    rfl
  · rw [(hActive z (x.F.D r v)).2, hSpectInv, hProduct]
    rfl

/-- Full maximal spectral graphs of the physical Weyl lines are carried
by the exact ordered lift. This applies to weighted amplitudes without
requiring the weights to leave the finite active chart invariant. -/
theorem oneDateCappedLift_stoneGraph {c : Constants} (x : Realized c)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {J₀ : (E →L[ℝ] E)ˣ} {A Δ : E →L[ℝ] Phase P.n}
    (T : CompactTransport (positionMomentumUnit P.n) J₀ A Δ)
    (hSmall : (transportMajorant (positionMomentumUnit P.n) J₀ A Δ : ℝ) ≤ Real.log (3 / 2))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (U : (Phase P.n →L[ℝ] Phase P.n)ˣ)
    (hU : (↑U : Phase P.n →L[ℝ] Phase P.n) = phaseMap P.n (T.classical.matrix t))
    {f : Amp} (hf : Amplitude f) {X Y : Spectrum x.H}
    (hX : Stone X (fun a : ℝ => x.F.D (a • f)))
    (hY : Stone Y (fun a : ℝ => x.F.D (a • oneDateCappedLiftLabel P (↑U) f)))
    {m : ℝ → ℂ} (hm : Measurable m) (v w : x.H.E) :
    let V := pathLift x P.modes P.valid P.gram T.classical (near_of_log hSmall) t
    Graph (X.mult m) v w ↔ Graph (Y.mult m) (V v) (V w) := by
  intro V
  apply transferGraph (U := V) _ hm v w
  apply QG.Scalar.Fields.stone_law hX hY V
  intro a y
  have haf : Amplitude (a • f) := amplitude_smul (a : ℂ) hf
  rw [(oneDateCappedLift_fullWeyl P x T hSmall ht U hU haf).1 y]
  rw [physicalWeyl_congr x.F (oneDateCappedLiftLabel_valid P (↑U) haf)
    (amplitude_smul (a : ℂ) (oneDateCappedLiftLabel_valid P (↑U) hf))
    (oneDateCappedLiftLabel_line P (↑U) hf a)]
  rfl

/-- The inverse ordered lift carries the maximal graph of the same
weighted Weyl line in the opposite direction. -/
theorem oneDateCappedLift_inverseStoneGraph {c : Constants} (x : Realized c)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {J₀ : (E →L[ℝ] E)ˣ} {A Δ : E →L[ℝ] Phase P.n}
    (T : CompactTransport (positionMomentumUnit P.n) J₀ A Δ)
    (hSmall : (transportMajorant (positionMomentumUnit P.n) J₀ A Δ : ℝ) ≤ Real.log (3 / 2))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (U : (Phase P.n →L[ℝ] Phase P.n)ˣ)
    (hU : (↑U : Phase P.n →L[ℝ] Phase P.n) = phaseMap P.n (T.classical.matrix t))
    {f : Amp} (hf : Amplitude f) {X Y : Spectrum x.H}
    (hX : Stone X (fun a : ℝ => x.F.D (a • f)))
    (hY : Stone Y (fun a : ℝ => x.F.D (a • oneDateCappedLiftLabel P (↑U⁻¹) f)))
    {m : ℝ → ℂ} (hm : Measurable m) (v w : x.H.E) :
    let V := pathLift x P.modes P.valid P.gram T.classical (near_of_log hSmall) t
    Graph (X.mult m) v w ↔ Graph (Y.mult m) (V.symm v) (V.symm w) := by
  intro V
  apply transferGraph (U := V.symm) _ hm v w
  apply QG.Scalar.Fields.stone_law hX hY V.symm
  intro a y
  have haf : Amplitude (a • f) := amplitude_smul (a : ℂ) hf
  rw [(oneDateCappedLift_fullWeyl P x T hSmall ht U hU haf).2 y]
  rw [physicalWeyl_congr x.F (oneDateCappedLiftLabel_valid P (↑U⁻¹) haf)
    (amplitude_smul (a : ℂ) (oneDateCappedLiftLabel_valid P (↑U⁻¹) hf))
    (oneDateCappedLiftLabel_line P (↑U⁻¹) hf a)]
  rfl


end QG.Scalar.Laboratory
