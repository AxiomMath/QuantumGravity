import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMixedPhysical

/-! Spatial C¹ regularity and transversality of the free annular TT metric. -/

noncomputable section
open Filter MeasureTheory Metric Set Matrix QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff InnerProductSpace Matrix Topology

namespace QG.Scalar.Laboratory

open private fourierFactor plane integrable_of_support_ball annular_screen_everywhere
  from QG.Scalar.Measurements.Area.Modular.AreaFlux
open private positionDensity positionDensity_cutoff from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMetricRegular
open private positionDensity_eq_mul positionDensity_eq_time_plane positionMultiplier
  from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMixedPhysical

private def freePositionTT (c : Constants) (z : Amp) (t : ℝ) (a b : Axis) (x : Space3) : ℝ :=
  position (freeFlight t (toEnergy c z)) (tt a b) x

/-- The free TT tensor strain, using the canonical degree-two odd harmonic. -/
def oddQuadrupoleFreeStrain (c : Constants) (H : Harmonics) (j : Fin 5)
    (z : Amp) (t r : ℝ) : ℝ :=
  ∫ n : Angle, dot3 (Matrix.of (fun a b => freePositionTT c z t a b (r • n.val)))
    (tensorHarmonic H (oddQuadrupoleMode j) n.val) ∂solid

private theorem compactPlaneIntegral_hasFDerivAt {f : Space3 → ℂ} (hf : Continuous f)
    {b : ℝ} (hSupp : ∀ k, b < ‖k‖ → f k = 0) (x : Space3) :
    let L (k : Space3) := Complex.I • Complex.ofRealCLM.comp (innerSL ℝ k)
    HasFDerivAt (fun x => ∫ k, plane k x * f k)
      (∫ k, (plane k x * f k) • L k) x := by
  intro L
  let F (x : Space3) (k : Space3) := plane k x * f k
  let D (x : Space3) (k : Space3) := F x k • L k
  have hL : Continuous L := by
    unfold L
    exact (show Continuous (fun _ : Space3 => Complex.I) from continuous_const).smul
      (((ContinuousLinearMap.compL ℝ Space3 ℝ ℂ) Complex.ofRealCLM).continuous.comp (innerSL ℝ).continuous)
  have hF (x : Space3) : Continuous (F x) := (show Continuous (fun k => plane k x) by
    unfold plane cis
    fun_prop).mul hf
  have hB : Integrable (fun k => ‖f k‖ * ‖L k‖) := by
    apply (hf.norm.mul hL.norm).integrable_of_hasCompactSupport
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Space3) b) fun k hk => ?_
    change ‖f k‖ * ‖L k‖ = 0
    rw [hSupp k (by simpa using hk), norm_zero, zero_mul]
  have hDeriv (k y : Space3) : HasFDerivAt (fun x => F x k) (D y k) y := by
    have h := ((L k).hasFDerivAt (x := y)).cexp.mul_const (f k)
    change HasFDerivAt (fun x => F x k) (f k • (plane k y • L k)) y at h
    convert h using 1
    simp only [D,F,smul_smul,mul_comm]
  exact (hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := D)
    (bound := fun k => ‖f k‖ * ‖L k‖) (x₀ := x) (s := univ) univ_mem
    (Eventually.of_forall fun y => (hF y).aestronglyMeasurable)
    (integrable_of_support_ball (b := b) (hF x) (fun k hk => by simp [F,hSupp k hk]))
    (((hF x).smul hL).aestronglyMeasurable)
    (ae_of_all _ fun k y _ => by simp [D,F,plane,cis,norm_smul,Complex.norm_exp_I_mul_ofReal])
    hB (ae_of_all _ fun k y _ => hDeriv k y))

private theorem continuous_compactPlaneDerivative {f : Space3 → ℂ} (hf : Continuous f)
    {b : ℝ} (hSupp : ∀ k, b < ‖k‖ → f k = 0) :
    let L (k : Space3) := Complex.I • Complex.ofRealCLM.comp (innerSL ℝ k)
    Continuous (fun x : Space3 => ∫ k, (plane k x * f k) • L k) := by
  intro L
  let D (p : Space3 × Space3) := (plane p.2 p.1 * f p.2) • L p.2
  have hL : Continuous L := by
    unfold L
    exact (show Continuous (fun _ : Space3 => Complex.I) from continuous_const).smul
      (((ContinuousLinearMap.compL ℝ Space3 ℝ ℂ) Complex.ofRealCLM).continuous.comp (innerSL ℝ).continuous)
  have hP : Continuous (fun p : Space3 × Space3 => plane p.2 p.1) := by
    unfold plane cis
    fun_prop
  have hD : Continuous D := (hP.mul (hf.comp continuous_snd)).smul (hL.comp continuous_snd)
  have he (x : Space3) :
      (∫ k in closedBall (0 : Space3) b, D (x,k)) = ∫ k, D (x,k) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro k hk
    simp [D,hSupp k (by simpa using hk)]
    exact zero_smul ℂ (L k)
  simpa only [he] using
    (continuous_parametric_integral_of_continuous (μ := volume) (f := fun x k => D (x,k)) hD
      (isCompact_closedBall (0 : Space3) b))

private def freeTTDensity (c : Constants) (z : Amp) (t : ℝ) (a b : Axis) (k : Space3) : ℂ :=
  cis (-‖k‖ * t) * positionDensity c z (tt a b) k

private theorem freeTTDensity_cutoff (c : Constants) {z : Amp} (hz : Annular z)
    (t : ℝ) (a b : Axis) :
    Continuous (freeTTDensity c z t a b) ∧
      ∃ B > (0 : ℝ), ∀ k, B < ‖k‖ → freeTTDensity c z t a b k = 0 := by
  obtain ⟨hc,B,hB,hsupp⟩ := positionDensity_cutoff c hz (tt a b)
  exact ⟨(show Continuous (fun k : Space3 => cis (-‖k‖ * t)) by unfold cis; fun_prop).mul hc,
    B,hB,fun k hk => by simp [freeTTDensity,hsupp k hk]⟩

private theorem freePositionTT_formula (c : Constants) {z : Amp} (hz : Annular z)
    (t : ℝ) (a b : Axis) (x : Space3) :
    freePositionTT c z t a b x = fourierFactor * (∫ k, plane k x * freeTTDensity c z t a b k).re := by
  unfold freePositionTT
  rw [positionDensity_eq_time_plane c hz]
  simp only [freeTTDensity, mul_left_comm]

private theorem freePositionTT_smooth (c : Constants) {z : Amp} (hz : Annular z)
    (t : ℝ) (a b : Axis) : ContDiff ℝ 1 (freePositionTT c z t a b) := by
  obtain ⟨hc,B,_,hSupp⟩ := freeTTDensity_cutoff c hz t a b
  let f := freeTTDensity c z t a b
  let P (x : Space3) := ∫ k, plane k x * f k
  let D (x : Space3) := ∫ k, (plane k x * f k) •
    (Complex.I • Complex.ofRealCLM.comp (innerSL ℝ k))
  have hd (x : Space3) : HasFDerivAt P (D x) x := compactPlaneIntegral_hasFDerivAt hc hSupp x
  have hD : Continuous D := continuous_compactPlaneDerivative hc hSupp
  have hP : ContDiff ℝ 1 P :=
    contDiff_one_iff_fderiv.mpr ⟨fun x => (hd x).differentiableAt,
      hD.congr fun x => (hd x).fderiv.symm⟩
  rw [show freePositionTT c z t a b = (fun x => fourierFactor * (P x).re) from
    funext (freePositionTT_formula c hz t a b)]
  exact contDiff_const.mul (Complex.reCLM.contDiff.comp hP)

private theorem freePositionTT_partial (c : Constants) {z : Amp} (hz : Annular z)
    (t : ℝ) (a b i : Axis) (x : Space3) :
    partialD (freePositionTT c z t a b) i x =
      fourierFactor * (∫ k, (Complex.I * (k i : ℂ)) * (plane k x * freeTTDensity c z t a b k)).re := by
  obtain ⟨hc,B,_,hSupp⟩ := freeTTDensity_cutoff c hz t a b
  let f := freeTTDensity c z t a b
  let L (k : Space3) := Complex.I • Complex.ofRealCLM.comp (innerSL ℝ k)
  let D (k : Space3) := (plane k x * f k) • L k
  have hL : Continuous L := by
    unfold L
    exact (show Continuous (fun _ : Space3 => Complex.I) from continuous_const).smul
      (((ContinuousLinearMap.compL ℝ Space3 ℝ ℂ) Complex.ofRealCLM).continuous.comp (innerSL ℝ).continuous)
  have hD : Integrable D := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact ((by unfold plane cis; fun_prop : Continuous (fun k => plane k x)).mul hc).smul hL
    · refine HasCompactSupport.intro (isCompact_closedBall (0 : Space3) B) fun k hk => ?_
      simp [D,f,hSupp k (by simpa using hk)]
      exact zero_smul ℂ (L k)
  let v := axis i
  have h := ((Complex.reCLM.hasFDerivAt.comp x (compactPlaneIntegral_hasFDerivAt hc hSupp x)).const_mul
    fourierFactor)
  rw [show freePositionTT c z t a b = (fun x => fourierFactor * (∫ k, plane k x * f k).re) from
    funext (freePositionTT_formula c hz t a b)]
  unfold partialD
  change HasFDerivAt (fun x => fourierFactor * (∫ k, plane k x * f k).re) _ x at h
  rw [h.fderiv]
  change fourierFactor * (((∫ k, D k) v).re) = _
  rw [ContinuousLinearMap.integral_apply hD]
  congr 2
  apply integral_congr_ae
  exact ae_of_all _ fun k => by
    dsimp only [D,L]
    change (plane k x * f k) * (Complex.I * (⟪k,v⟫_ℝ : ℂ)) = _
    rw [show ⟪k,v⟫_ℝ = k i by simp [v,axis,PiLp.single_apply,
      EuclideanSpace.inner_eq_star_dotProduct,dotProduct]]
    exact mul_comm _ _

private theorem freePositionTT_divergence (c : Constants) {z : Amp} (hz : Annular z)
    (t : ℝ) (b : Axis) (x : Space3) :
    (∑ a : Axis, partialD (freePositionTT c z t a b) a x) = 0 := by
  let F (a : Axis) (k : Space3) := (Complex.I * (k a : ℂ)) *
    (plane k x * freeTTDensity c z t a b k)
  have hF (a : Axis) : Integrable (F a) := by
    obtain ⟨hc,B,_,hSupp⟩ := freeTTDensity_cutoff c hz t a b
    apply integrable_of_support_ball (b := B)
    · exact ((continuous_const.mul (Complex.continuous_ofReal.comp
        (EuclideanSpace.proj (𝕜 := ℝ) a).continuous))).mul
        ((by unfold plane cis; fun_prop : Continuous (fun k => plane k x)).mul hc)
    · intro k hk
      simp [F,hSupp k hk]
  have hPoint (k : Space3) : (∑ a : Axis, F a k) = 0 := by
    calc
      _ = (Complex.I * (plane k x * (cis (-‖k‖ * t) * positionMultiplier c k))) *
          (∑ a : Axis, (k a : ℂ) * z k (tt a b)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by
          unfold F freeTTDensity
          rw [positionDensity_eq_mul]
          ring
      _ = _ := by rw [(annular_screen_everywhere hz k).2.2 b, mul_zero]
  simp_rw [freePositionTT_partial c hz, ← Finset.mul_sum, ← Complex.re_sum]
  rw [← integral_finsetSum _ (fun a _ => hF a)]
  simp [hPoint]

end QG.Scalar.Laboratory
