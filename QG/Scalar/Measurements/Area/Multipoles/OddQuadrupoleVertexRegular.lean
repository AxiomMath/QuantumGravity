import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMixedPhysical

/-! Regularity of the unreduced angular moment through the marked vertex. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology InnerProductSpace
namespace QG.Scalar.Laboratory

open private positionDensity positionDensity_cutoff positionDensity_formula flightPhase
  flightPhase_continuous from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMetricRegular
open private fourierFactor from QG.Scalar.Measurements.Area.Modular.AreaFlux
open private velocityAngular velocityAngular_continuous velocityDensity velocityDensity_zero
  freeVelocity_eq_inverseReal from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleVelocity

private theorem compactIntegral_contDiff_one {X Y E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [LocallyCompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Y} [IsLocallyFiniteMeasure μ] {K : Set Y} (hK : IsCompact K)
    (hKm : MeasurableSet K) {F : X → Y → E} {F' : X → Y → X →L[ℝ] E}
    (hF : Continuous F.uncurry) (hF' : Continuous F'.uncurry)
    (hDeriv : ∀ x y, HasFDerivAt (fun p => F p y) (F' x y) x) :
    ContDiff ℝ 1 (fun x => ∫ y in K, F x y ∂μ) := by
  let ν := μ.restrict K
  let : IsFiniteMeasure ν := ⟨(Measure.restrict_apply_univ K).trans_lt hK.measure_lt_top⟩
  have h (x : X) : HasFDerivAt (fun p => ∫ y in K, F p y ∂μ) (∫ y in K, F' x y ∂μ) x := by
    obtain ⟨A,hA,hAn⟩ := exists_compact_mem_nhds x
    obtain ⟨M,hM⟩ := (hA.prod hK).exists_bound_of_continuousOn hF'.continuousOn
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := ν) (F := F) (F' := F')
      (bound := fun _ => M) hAn
      (Eventually.of_forall fun p => (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ((hF.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hK)
      ((hF'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ((ae_restrict_mem hKm).mono fun y hy p hp => hM (x := (p,y)) ⟨hp,hy⟩)
      (integrable_const M) (ae_of_all _ fun y p _ => hDeriv p y)
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x => (h x).differentiableAt, ?_⟩
  rw [show fderiv ℝ (fun p => ∫ y in K, F p y ∂μ) =
    (fun x => ∫ y in K, F' x y ∂μ) from funext fun x => (h x).fderiv]
  exact continuous_parametric_integral_of_continuous hF' hK

private theorem annularPosition_contDiff_one (c : Constants) {z : Amp} (hz : Annular z)
    (i : Component) :
    ContDiff ℝ 1 (fun p : Four => position (freeFlight p.1 (toEnergy c z)) i p.2) := by
  obtain ⟨hf,b,_,hSupp⟩ := positionDensity_cutoff c hz i
  let f := positionDensity c z i
  let K := Metric.closedBall (0 : Space3) b
  let L (k : Space3) : Four →L[ℝ] ℂ := Complex.I • (Complex.ofRealCLM.comp (flightPhase k))
  let F (p : Four) (k : Space3) := cis (flightPhase k p) * f k
  let F' (p : Four) (k : Space3) : Four →L[ℝ] ℂ := f k • (cis (flightPhase k p) • L k)
  have hL : Continuous L := by
    unfold L
    exact (show Continuous (fun _ : Space3 => Complex.I) from continuous_const).smul
      (((ContinuousLinearMap.compL ℝ Four ℝ ℂ) Complex.ofRealCLM).continuous.comp flightPhase_continuous)
  have hPhase : Continuous (fun p : Four × Space3 => cis (flightPhase p.2 p.1)) := by
    unfold cis
    exact (continuous_const.mul (Complex.continuous_ofReal.comp
      ((flightPhase_continuous.comp continuous_snd).clm_apply continuous_fst))).cexp
  have hF : Continuous F.uncurry := hPhase.mul (hf.comp continuous_snd)
  have hF' : Continuous F'.uncurry := (hf.comp continuous_snd).smul
    (hPhase.smul (hL.comp continuous_snd))
  have hDeriv (p : Four) (k : Space3) : HasFDerivAt (fun q => F q k) (F' p k) p :=
    ((L k).hasFDerivAt.cexp).mul_const (f k)
  have hi := compactIntegral_contDiff_one (μ := volume) (K := K)
    (isCompact_closedBall _ _) Metric.isClosed_closedBall.measurableSet hF hF' hDeriv
  have he (p : Four) : (∫ k in K, F p k) = ∫ k, F p k := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro k hk
    simp [F, f, hSupp k (by simpa [K] using hk)]
  have hEq : (fun p : Four => position (freeFlight p.1 (toEnergy c z)) i p.2) =
      fun p => fourierFactor * Complex.reCLM (∫ k in K, F p k) := by
    funext p
    rw [Complex.reCLM_apply, he, positionDensity_formula c hz]
  rw [hEq]
  exact contDiff_const.mul (Complex.reCLM.contDiff.comp hi)

/-- The canonical mixed position moment is continuously differentiable in
physical time and radius, including at the common cone vertex. -/
theorem oddQuadrupoleMixedPosition_contDiff_one (c : Constants) (H : Harmonics) (j : Fin 5)
    {z : Amp} (hz : Annular z) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ => oddQuadrupoleMixedPosition c H j z p.1 p.2) := by
  let P (n : Angle) : (ℝ × ℝ) →L[ℝ] Four :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (1,0) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (0,n.val)
  have hP : Continuous P := continuous_const.add
    (((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) Four) (ContinuousLinearMap.snd ℝ ℝ ℝ)).continuous.comp
      (continuous_const.prodMk continuous_subtype_val))
  have hPair (n : Angle) (p : ℝ × ℝ) : P n p = (p.1,p.2 • n.val) := by
    simp [P, Prod.smul_mk]
  let W (a b : Axis) (p : Four) := position (freeFlight p.1 (toEnergy c z)) (tt a b) p.2
  have hW (a b : Axis) : ContDiff ℝ 1 (W a b) := annularPosition_contDiff_one c hz _
  let F (p : ℝ × ℝ) (n : Angle) := ∑ a : Axis, ∑ b : Axis,
    velocityAngular H j a b n.val * W a b (P n p)
  let D (p : ℝ × ℝ) (n : Angle) : (ℝ × ℝ) →L[ℝ] ℝ := ∑ a : Axis, ∑ b : Axis,
    velocityAngular H j a b n.val • (fderiv ℝ (W a b) (P n p)).comp (P n)
  have hEval : Continuous (fun p : (ℝ × ℝ) × Angle => P p.2 p.1) :=
    (hP.comp continuous_snd).clm_apply continuous_fst
  have hAngular (a b : Axis) : Continuous (fun p : (ℝ × ℝ) × Angle =>
      velocityAngular H j a b p.2.val) :=
    (velocityAngular_continuous H j a b).comp (continuous_subtype_val.comp continuous_snd)
  have hF : Continuous F.uncurry := continuous_finsetSum _ fun a _ =>
    continuous_finsetSum _ fun b _ => (hAngular a b).mul ((hW a b).continuous.comp hEval)
  have hD : Continuous D.uncurry := continuous_finsetSum _ fun a _ =>
    continuous_finsetSum _ fun b _ => (hAngular a b).smul
      (((contDiff_one_iff_fderiv.mp (hW a b)).2.comp hEval).clm_comp (hP.comp continuous_snd))
  have hDeriv (p : ℝ × ℝ) (n : Angle) : HasFDerivAt (fun q => F q n) (D p n) p := by
    apply HasFDerivAt.fun_sum
    intro a _
    apply HasFDerivAt.fun_sum
    intro b _
    exact ((((hW a b).differentiable one_ne_zero (P n p)).hasFDerivAt).comp p (P n).hasFDerivAt).const_mul _
  let : CompactSpace Angle := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  simpa only [oddQuadrupoleMixedPosition, F, hPair, setIntegral_univ, W] using
    (compactIntegral_contDiff_one (μ := solid) (K := univ) isCompact_univ MeasurableSet.univ hF hD hDeriv)

/-- The real radial partial derivative remains continuous along the marked
cone because it is a fixed direction in the joint time and radius derivative. -/
theorem oddQuadrupoleMixedRadial_continuous (c : Constants) (H : Harmonics) (j : Fin 5)
    (T : ℝ) {z : Amp} (hz : Annular z) :
    Continuous (fun r => deriv (oddQuadrupoleMixedPosition c H j z (T-r)) r) := by
  let W (p : ℝ × ℝ) := oddQuadrupoleMixedPosition c H j z p.1 p.2
  have hW : ContDiff ℝ 1 W := oddQuadrupoleMixedPosition_contDiff_one c H j hz
  have he (r : ℝ) : deriv (oddQuadrupoleMixedPosition c H j z (T-r)) r =
      fderiv ℝ W (T-r,r) (0,1) := by
    exact (((hW.differentiable one_ne_zero (T-r,r)).hasFDerivAt).comp_hasDerivAt r
      ((hasDerivAt_const r (T-r)).prodMk (hasDerivAt_id' r))).deriv
  simp_rw [he]
  exact (((contDiff_one_iff_fderiv.mp hW).2.comp (by fun_prop)).clm_apply continuous_const)

private theorem annularVelocity_continuous (c : Constants) {z : Amp} (hz : Annular z)
    (i : Component) : Continuous (fun p : Four =>
      velocity (freeFlight p.1 (toEnergy c z)) i p.2) := by
  obtain ⟨s,b,_,_,hSupp⟩ := hz.2.2
  let K := Metric.closedBall (0 : Space3) b
  let F (p : Four) (k : Space3) := cis ⟪k,p.2⟫_ℝ * velocityDensity c z p.1 i k
  have hf : Continuous F.uncurry := by
    have hg : Continuous (fun k : Space3 => z k i) := (hz.2.1 i 0).continuous
    unfold F Function.uncurry cis velocityDensity freeFlight toEnergy weightedAmp
    simp only [Pi.smul_apply, Complex.real_smul]
    fun_prop
  have he (p : Four) : (∫ k in K, F p k) = ∫ k, F p k := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro k hk
    have hkb : b < ‖k‖ := by simpa [K] using hk
    change cis ⟪k,p.2⟫_ℝ * velocityDensity c z p.1 i k = 0
    rw [velocityDensity_zero c (hSupp k (fun h => hkb.not_ge h.2)) p.1 i, mul_zero]
  have hEq : (fun p : Four => velocity (freeFlight p.1 (toEnergy c z)) i p.2) =
      fun p => 2 * (2 * Real.pi) ^ (-3/2 : ℝ) * (∫ k in K, F p k).re := by
    funext p
    rw [he, freeVelocity_eq_inverseReal c hz, inverseReal, mul_assoc]
  rw [hEq]
  exact continuous_const.mul (Complex.continuous_re.comp
    (continuous_parametric_integral_of_continuous hf (isCompact_closedBall _ _)))

set_option maxHeartbeats 650000 in
/-- The actual mixed velocity read is continuous through the vertex in the
same physical time and affine radius variables as the position moment. -/
theorem oddQuadrupoleMixedVelocity_continuous (c : Constants) (H : Harmonics) (j : Fin 5)
    {z : Amp} (hz : Annular z) :
    Continuous (fun p : ℝ × ℝ => oddQuadrupoleMixedVelocity c H j z p.1 p.2) := by
  let F (p : ℝ × ℝ) (n : Angle) := ∑ a : Axis, ∑ b : Axis,
    velocityAngular H j a b n.val * velocity (freeFlight p.1 (toEnergy c z)) (tt a b) (p.2 • n.val)
  let U (p : (ℝ × ℝ) × Angle) : Four := (p.1.1,p.1.2 • p.2.val)
  have hU : Continuous U := continuous_fst.fst.prodMk
    (continuous_fst.snd.smul (continuous_subtype_val.comp continuous_snd))
  have hTerm (a b : Axis) : Continuous (fun p : (ℝ × ℝ) × Angle =>
      velocityAngular H j a b p.2.val * velocity (freeFlight (U p).1 (toEnergy c z))
        (tt a b) (U p).2) :=
    ((velocityAngular_continuous H j a b).comp (continuous_subtype_val.comp continuous_snd)).mul
      ((annularVelocity_continuous c hz (tt a b)).comp hU)
  have hF : Continuous F.uncurry := by
    change Continuous (fun p : (ℝ × ℝ) × Angle => ∑ a : Axis, ∑ b : Axis,
      velocityAngular H j a b p.2.val * velocity (freeFlight (U p).1 (toEnergy c z))
        (tt a b) (U p).2)
    exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => hTerm a b
  let : CompactSpace Angle := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  change Continuous (fun p : ℝ × ℝ => ∫ n : Angle, F p n ∂solid)
  simpa only [setIntegral_univ] using
    (continuous_parametric_integral_of_continuous (μ := solid) hF (isCompact_univ : IsCompact (univ : Set Angle)))

end QG.Scalar.Laboratory
