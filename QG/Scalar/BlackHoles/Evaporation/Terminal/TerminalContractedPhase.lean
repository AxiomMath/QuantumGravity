import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalContractedShell
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalPhysicalReflection
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOuterSymbolBudget
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalAngularTranslation
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalInnerLocalization
import QG.Boson.WhiteSymbol

/-! Signed distance phases in the physical contracted terminal rows. -/

noncomputable section

open Filter MeasureTheory Metric Set InnerProductSpace
open scoped Classical ComplexConjugate ContDiff ENNReal FourierTransform InnerProductSpace Topology
open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Recognition

open private kernel kernel_memLp conj_cis_eq from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalRadialWindow
open private integrable_coefficient_plane from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalReflectedOverlap
open private truncate_basis_of_mem synthesis_coefficient_energy from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalPhysicalReflection
open private polarPoint polarPoint_measurableEmbedding polarPoint_measurePreserving
  polar_weighted_measure from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalAngularTranslation
open private weightTerm weight_eq scale radius radialTerm rho_mem from QG.Boson.Dyadic
open private legScale from QG.Boson.WhiteSymbol.Scaling
open private jetL1On_mul_le directionalJet_affine directionalJet_eq_fderiv from
  QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOuterSymbolBudget

namespace QG.Scalar.Evaporation.TerminalContractedPhase

open TerminalRadialWindow TerminalRadialPacketTail TerminalPhysicalReflection
open TerminalContractedShell
open QG.ScalarModel.BH (mode angularFiber)

set_option maxHeartbeats 650000

private theorem cis_norm (a : ℝ) : ‖cis a‖ = 1 := Complex.norm_exp_I_mul_ofReal a

private theorem planeKernel_norm (T : Taper) (d r : ℝ) :
    ‖kernel T d r‖ = ‖kernel T 0 r‖ := by
  simp only [kernel, norm_div, norm_mul, cis_norm, mul_one]

private theorem planeKernel_meas (T : Taper) :
    Measurable (fun q : ℝ × ℝ => kernel T q.1 q.2) := by
  have hphase : Continuous (fun q : ℝ × ℝ => cis (-q.2 * q.1)) := by unfold cis; fun_prop
  exact (((Complex.continuous_ofReal.comp T.continuous).measurable.comp measurable_snd).mul
    hphase.measurable).div_const _

/-- Literal signed-frequency evaluation of retained radial synthesis. -/
def radialEvaluation (T : Taper) (s : Set ℝ) (a : ℝ → ℂ) (r : ℝ) : ℂ :=
  ∫ d in s, a d * kernel T d r

private theorem radialEvaluation_memLp (T : Taper) (s : Set ℝ) {a : ℝ → ℂ}
    (ha : Measurable a) (_hI : IntegrableOn a s) :
    MemLp (radialEvaluation T s a) 2 volume := by
  have hm : Measurable (radialEvaluation T s a) :=
    (((ha.comp measurable_fst).mul (planeKernel_meas T)).stronglyMeasurable.integral_prod_left'
      (μ := (volume : Measure ℝ).restrict s)).measurable
  apply ((kernel_memLp T 0).norm.const_mul (∫ d in s, ‖a d‖)).mono'
    hm.aestronglyMeasurable
  exact ae_of_all _ fun r => by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp_rw [norm_mul, planeKernel_norm T _ r]
    rw [integral_mul_const]

private theorem radialEvaluation_inner (T : Taper) (s : Set ℝ) {a : ℝ → ℂ}
    (ha : Measurable a) (hI : IntegrableOn a s) (v : Radial) :
    ⟪v, (radialEvaluation_memLp T s ha hI).toLp (radialEvaluation T s a)⟫_ℂ =
      ∫ d in s, ⟪v, a d • plane T d⟫_ℂ := by
  let μ := (volume : Measure ℝ).restrict s
  let F (q : ℝ × ℝ) := conj (v q.2) * (a q.1 * kernel T q.1 q.2)
  have hV : Integrable (fun r => conj (v r) * kernel T 0 r) :=
    (Lp.memLp v).star.integrable_mul (kernel_memLp T 0)
  have hm : Measurable F :=
    (Complex.continuous_conj.measurable.comp ((Lp.stronglyMeasurable v).measurable.comp measurable_snd)).mul
      ((ha.comp measurable_fst).mul (planeKernel_meas T))
  have hF : Integrable F (μ.prod volume) := by
    refine (hI.norm.mul_prod hV.norm).mono' hm.aestronglyMeasurable (ae_of_all _ fun q => ?_)
    refine le_of_eq ?_
    dsimp only [F]
    rw [norm_mul, norm_mul, planeKernel_norm T q.1 q.2, norm_mul]
    ring
  calc
    _ = ∫ r, conj (v r) * radialEvaluation T s a r := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(radialEvaluation_memLp T s ha hI).coeFn_toLp] with r hr
      rw [hr, RCLike.inner_apply', mul_comm]
    _ = ∫ r, ∫ d, F (d, r) ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ fun r => (integral_const_mul (conj (v r)) _).symm
    _ = ∫ d, (∫ r, F (d, r)) ∂μ :=
      (integral_integral_swap (f := fun d r => F (d, r)) hF).symm
    _ = _ := by
      apply integral_congr_ae
      refine ae_of_all _ fun d => ?_
      change (∫ r, F (d, r)) = ⟪v, a d • plane T d⟫_ℂ
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul (a d) (plane T d), (kernel_memLp T d).coeFn_toLp]
        with r hscaled hplane
      change F (d, r) = ⟪v r, (a d • plane T d : Radial) r⟫_ℂ
      rw [RCLike.inner_apply', hscaled]
      change F (d, r) = conj (v r) * (a d * plane T d r)
      rw [show plane T d r = kernel T d r from hplane]

/-- On a finite distance interval the Hilbert space synthesis has the
literal pointwise radial representative. -/
theorem radialEvaluation_synthesis (T : Taper) {s : Set ℝ} (hfinite : volume s < ⊤)
    {a : ℝ → ℂ} (hm : Measurable a) (ha : MemLp a 2 (volume.restrict s)) :
    ((∫ d in s, a d • plane T d : Radial) : ℝ → ℂ) =ᵐ[volume] radialEvaluation T s a := by
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict s) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hfinite⟩
  have hI : IntegrableOn a s := ha.integrable (by norm_num)
  let W := (radialEvaluation_memLp T s hm hI).toLp (radialEvaluation T s a)
  have hEq : (∫ d in s, a d • plane T d : Radial) = W := by
    apply ext_inner_left ℂ
    intro v
    rw [show ⟪v, (∫ d in s, a d • plane T d : Radial)⟫_ℂ =
      ∫ d in s, ⟪v, a d • plane T d⟫_ℂ from
        ((innerSL ℂ v).integral_comp_comm (integrable_coefficient_plane T ha)).symm]
    exact (radialEvaluation_inner T s hm hI v).symm
  rw [hEq]
  exact (radialEvaluation_memLp T s hm hI).coeFn_toLp

/-- The same coefficient operator evaluates every retained radial basis
row, with the uniform squared norm allowance two. -/
theorem retained_radialEvaluation (T : Taper) {s : Set ℝ} (hs : MeasurableSet s)
    (hfinite : volume s < ⊤) {ι : Type} (b : HilbertBasis ι ℂ radialHilbert.E)
    (keep : Finset ι) (w : ι → ℝ)
    (hEigen : ∀ i, concentration T s hs (b i) = (w i : ℂ) • b i)
    (hkeep : ∀ i ∈ keep, 1 / 2 ≤ w i) :
    ∃ L : Radial →L[ℂ] Radial, ‖L‖ ^ 2 ≤ 2 ∧
      ∀ i : keep, (⇑(b i) : ℝ → ℂ) =ᵐ[volume] radialEvaluation T s (L (b i)) ∧
        Real.sqrt (∫ d in s, ‖L (b i) d‖ ^ 2) ≤ Real.sqrt 2 := by
  obtain ⟨L, hL, hEq⟩ := retained_synthesis_set T hs hfinite b keep w hEigen hkeep
  refine ⟨L, hL, fun i => ⟨?_, ?_⟩⟩
  · have h := radialEvaluation_synthesis T hfinite
      (Lp.stronglyMeasurable (L (b i))).measurable ((Lp.memLp (L (b i))).restrict s)
    rw [← hEq (b i), truncate_basis_of_mem b keep i] at h
    exact h
  · simpa only [b.orthonormal.1, mul_one] using synthesis_coefficient_energy hL (b i) s

/-- On every nonzero dyadic term all three frequencies have the explicit
ratio-cut lower bound and the common largest-scale upper bound. -/
theorem dyadicWeightTerm_frequency {cut : ShearCut} {k : Shell 3} {j : ℕ}
    (h : weightTerm cut k j ≠ 0) (i : Fin 3) :
    1 < scale cut j * Real.sqrt (Real.log (2 + scale cut j)) * ‖k i‖ ∧
      scale cut j * ‖k i‖ < 2 := by
  have hρ : cut.rho (scale cut j * radius k) ≠ 0 := by
    intro hz
    exact h (by simp [weightTerm, radialTerm, hz])
  have hμ : cut.mu (scale cut j * Real.sqrt (Real.log (2 + scale cut j)) * ‖k i‖) ≠ 0 := by
    intro hz
    exact h (by rw [weightTerm, Finset.prod_eq_zero (Finset.mem_univ i) hz, mul_zero])
  refine ⟨lt_of_not_ge (fun hi => hμ (cut.step.2.1 _ hi)), ?_⟩
  have hle : ‖k i‖ ≤ radius k := by
    apply (Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun j _ => sq_nonneg ‖k j‖)).mpr
    exact Finset.single_le_sum (fun j _ => sq_nonneg ‖k j‖) (Finset.mem_univ i)
  exact (mul_le_mul_of_nonneg_left hle (by unfold scale; positivity)).trans_lt (rho_mem cut hρ).2


private theorem ae_radial_pullback {P : ℝ → Prop} (h : ∀ᵐ r ∂volume, P r) :
    ∀ᵐ k : Space3 ∂volume, P ‖k‖ := by
  let μ := (volume : Measure ℝ).comap ((↑) : Ioi (0 : ℝ) → ℝ)
  let : SigmaFinite μ := SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable (by
    rw [map_comap_subtype_coe measurableSet_Ioi]
    infer_instance)
  have hSub : ∀ᵐ r : Ioi (0 : ℝ) ∂μ, P r.val := by
    apply (MeasurableEmbedding.subtype_coe measurableSet_Ioi).ae_map_iff.mp
    rw [show μ.map ((↑) : Ioi (0 : ℝ) → ℝ) = volume.restrict (Ioi (0 : ℝ)) from
      map_comap_subtype_coe measurableSet_Ioi volume]
    exact ae_restrict_of_ae h
  have hProd : ∀ᵐ q : Angle × Ioi (0 : ℝ) ∂TerminalAngularTranslation.radialAngularMeasure,
      P q.2.val := Measure.quasiMeasurePreserving_snd.ae hSub
  rw [← polarPoint_measurePreserving.map_eq]
  apply polarPoint_measurableEmbedding.ae_map_iff.mpr
  rw [polar_weighted_measure]
  filter_upwards [hProd.filter_mono (withDensity_absolutelyContinuous _ _).ae_le] with q hq
  rwa [polarPoint, norm_smul, Real.norm_of_nonneg q.2.property.le,
    mem_sphere_zero_iff_norm.mp q.1.property, mul_one]

private def directQuadrature (imaginary : Bool) : ℂ :=
  if imaginary then -Complex.I / 2 else 1 / 2

private def reflectedQuadrature (i : ModeIndex) (imaginary : Bool) : ℂ :=
  (signedParity i : ℂ) * (if imaginary then Complex.I / 2 else 1 / 2)

private def scalarRotation (a : Component) : ℂ :=
  if a = sc then Complex.I else 1

private theorem rotateScalar_apply (f : Amp) (k : Space3) (a : Component) :
    rotateScalar f k a = scalarRotation a * f k a := by
  by_cases ha : a = sc <;> simp [rotateScalar, signAmp, undoScalar, scalarRotation, ha]

/-- The common Cartesian factor of both real-white phases. It includes the
radial half-density and the scalar white-coordinate rotation. -/
def retainedFactor (T : Taper) (H : Harmonics) (i : ModeIndex) (k : Space3) (a : Component) : ℂ :=
  scalarRotation a * (angularFiber H i (‖k‖⁻¹ • k) a : ℂ) /
    (‖k‖ : ℂ) * (T.χ ‖k‖ : ℂ) / Real.sqrt (2 * Real.pi)

/-- The opposite oscillations in the white real and imaginary rows have
the same Cartesian factor and the prescribed reflection parity. -/
def signedRadialCoefficient (i : ModeIndex) (imaginary reflected : Bool) (z : ℂ) : ℂ :=
  if reflected then reflectedQuadrature i imaginary * conj z else directQuadrature imaginary * z

def signedRadialPhase (reflected : Bool) (r d : ℝ) : ℂ :=
  cis (if reflected then r * d else -r * d)

private theorem radialEvaluation_factor (T : Taper) (s : Set ℝ) (a : ℝ → ℂ) (r : ℝ) :
    radialEvaluation T s a r =
      ((T.χ r : ℂ) / Real.sqrt (2 * Real.pi)) * ∫ d in s, a d * cis (-r * d) := by
  rw [radialEvaluation, ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun d => by unfold kernel; ring

private theorem signedRadialCoefficient_integrable (i : ModeIndex) (imaginary reflected : Bool)
    {s : Set ℝ} {a : ℝ → ℂ} (hA : IntegrableOn a s) :
    IntegrableOn (fun d => conj (signedRadialCoefficient i imaginary reflected (a d))) s := by
  let μ := (volume : Measure ℝ).restrict s
  have hc : Integrable (fun d => signedRadialCoefficient i imaginary reflected (a d)) μ := by
    cases reflected
    · exact hA.const_mul (directQuadrature imaginary)
    · have hConj : Integrable (fun d => conj (a d)) μ :=
        RCLike.conjCLE.toContinuousLinearMap.integrable_comp hA
      exact hConj.const_mul (reflectedQuadrature i imaginary)
  exact RCLike.conjCLE.toContinuousLinearMap.integrable_comp hc

private theorem whiteMode_rep {H : Harmonics} {i : ModeIndex} {v : Radial} (imaginary : Bool) :
    frameRep (TerminalRealFrame.whiteRow (mode H i v) imaginary) =ᵐ[volume]
      fun k a => scalarRotation a * (angularFiber H i (‖k‖⁻¹ • k) a : ℂ) / (‖k‖ : ℂ) *
        (directQuadrature imaginary * v ‖k‖ +
          reflectedQuadrature i imaginary * conj (v ‖k‖)) := by
  apply (TerminalRealFrame.whiteRow_rep (mode_radial_valid H i v) imaginary).trans
  refine ae_of_all _ fun k => ?_
  funext a
  cases imaginary <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, realAmplitude, imagAmplitude,
      TerminalRealFrame.rotate_mate, mode_signedMate, rotateScalar_apply, mode, Complex.real_smul,
      Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, directQuadrature,
      reflectedQuadrature] <;> push_cast <;> ring

/-- Evaluation of the actual real-white quadrature of a retained angular
mode, from the radial synthesis of that mode on the same distance set. -/
theorem retained_whiteMode_phase (T : Taper) (s : Set ℝ) (H : Harmonics) (i : ModeIndex)
    (v : Radial) (a : ℝ → ℂ) (imaginary : Bool)
    (hEval : (⇑v : ℝ → ℂ) =ᵐ[volume] radialEvaluation T s a) :
    frameRep (TerminalRealFrame.whiteRow (mode H i v) imaginary) =ᵐ[volume]
      fun k c => retainedFactor T H i k c *
        ((∫ d in s, signedRadialCoefficient i imaginary false (a d) *
          signedRadialPhase false ‖k‖ d) +
        (∫ d in s, signedRadialCoefficient i imaginary true (a d) *
          signedRadialPhase true ‖k‖ d)) := by
  apply (whiteMode_rep imaginary).trans
  filter_upwards [ae_radial_pullback hEval] with k hk
  funext c
  simp only [hk, radialEvaluation_factor, map_mul, map_div₀, Complex.conj_ofReal,
    signedRadialCoefficient, signedRadialPhase, Bool.false_eq_true, ite_false, ite_true,
    mul_assoc, integral_const_mul]
  rw [← integral_conj]
  simp only [map_mul, conj_cis_eq]
  unfold retainedFactor
  ring


/-- The actual cut shear and the retained angular mode in the translated
momentum chart `r = k+p`. The contracted momentum is `-r` and the
remaining momenta are `r-p` and `p`. -/
def contractedModeSymbol {c : Constants} (A : Shear c) (T : Taper)
    (H : Harmonics) (m : ModeIndex) (i : SpinPair) (q : Plane) : ℂ :=
  conj (∑ a : Spins 3, if (a 1, a 2) = i then
    A.K (planeTriple (-q.1, q.1 - q.2)) a * retainedFactor T H m (-q.1) (a 0)
    else 0)

/-- The signed oscillatory term before integration over retained distances.
The conjugations come from placing the physical kernel in the first
argument of the complex Hilbert pairing. -/
def contractedModeTerm (B : Plane → ℂ) (reflected : Bool) (d : ℝ) (q : Plane) : ℂ :=
  conj (signedRadialPhase reflected ‖q.1 + q.2‖ d) * B (q.1 + q.2, q.2)

theorem contractedModeTerm_phase (B : Plane → ℂ) (reflected : Bool) (d : ℝ) (q : Plane) :
    contractedModeTerm B reflected d q =
      Complex.exp ((↑(-(if reflected then d else -d) * ‖q.1 + q.2‖) : ℂ) * Complex.I) *
        B (q.1 + q.2, q.2) := by
  unfold contractedModeTerm
  rw [signedRadialPhase, conj_cis_eq, cis]
  congr 2
  cases reflected <;> simp <;> ring_nf

/-- Exact signed distance decomposition of a component of the actual
contracted white basis row. The statement retains the product Lebesgue
measure on the two surviving momenta. -/
theorem contractedMomentum_whiteMode_phase {c : Constants} (A : Shear c) (T : Taper)
    (s : Set ℝ) (H : Harmonics) (m : ModeIndex) (v : Radial) (a : ℝ → ℂ)
    (imaginary : Bool) (i : SpinPair)
    (hEval : (⇑v : ℝ → ℂ) =ᵐ[volume] radialEvaluation T s a) :
    contractedMomentum A (TerminalRealFrame.whiteRow (mode H m v) imaginary) i
      =ᵐ[volume] fun q =>
        (∫ d in s, conj (signedRadialCoefficient m imaginary false (a d)) *
          contractedModeTerm (contractedModeSymbol A T H m i) false d q) +
        (∫ d in s, conj (signedRadialCoefficient m imaginary true (a d)) *
          contractedModeTerm (contractedModeSymbol A T H m i) true d q) := by
  have hRow := retained_whiteMode_phase T s H m v a imaginary hEval
  filter_upwards [(plane_leg_quasiMeasurePreserving 2).ae hRow] with q hq
  change frameRep (TerminalRealFrame.whiteRow (mode H m v) imaginary) (-q.1 - q.2) = _ at hq
  rw [show planeTriple q 2 = -q.1 - q.2 from rfl] at hq
  have hr : -q.1 - q.2 = -(q.1 + q.2) := by abel
  have hp : q.1 + q.2 - q.2 = q.1 := add_sub_cancel_right _ _
  let J (b : Bool) : ℂ :=
    ∫ d in s, signedRadialCoefficient m imaginary b (a d) * signedRadialPhase b ‖q.1 + q.2‖ d
  have hnorm : ‖-q.1 - q.2‖ = ‖q.1 + q.2‖ := by rw [hr, norm_neg]
  have hFactor a₀ : frameRep (TerminalRealFrame.whiteRow (mode H m v) imaginary)
      (-q.1 - q.2) a₀ = retainedFactor T H m (-(q.1 + q.2)) a₀ * (J false + J true) := by
    rw [congrFun hq a₀, hnorm, hr]
  have hM : contractedMomentum A (TerminalRealFrame.whiteRow (mode H m v) imaginary) i q =
      contractedModeSymbol A T H m i (q.1 + q.2, q.2) * (conj (J false) + conj (J true)) := by
    unfold contractedMomentum contractedModeSymbol
    rw [← map_add, ← map_mul, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro a₀ _
    by_cases hi : (a₀ 1, a₀ 2) = i
    · simp only [ite_eq_left hi, firstLeg]
      rw [hFactor, hp, hr, mul_assoc]
    · simp [hi]
  rw [hM, mul_add]
  congr 1
  all_goals
    dsimp only [J]
    rw [← integral_conj, ← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun d => by
      simp only [contractedModeTerm, map_mul]
      ring

/-- The supported dyadic term satisfies the explicit ratio bound for any two
legs. The scale factor cancels before estimating derivatives. -/
theorem dyadicWeightTerm_ratio {cut : ShearCut} {k : Shell 3} {j : ℕ}
    (h : weightTerm cut k j ≠ 0) (i l : Fin 3) :
    ‖k i‖ < (2 * Real.sqrt (Real.log (2 + scale cut j))) * ‖k l‖ := by
  have hs : 0 < scale cut j := by unfold scale; positivity
  apply (mul_lt_mul_iff_left₀ hs).mp
  calc
    _ = scale cut j * ‖k i‖ := mul_comm _ _
    _ < 2 := (dyadicWeightTerm_frequency h i).2
    _ < 2 * (scale cut j * Real.sqrt (Real.log (2 + scale cut j)) * ‖k l‖) := by
      have h₂ := (dyadicWeightTerm_frequency h l).1
      linarith
    _ = _ := by ring

/-- The same retained coefficient operator works for every angular mode,
both quadratures, and every surviving spin pair. -/
theorem retained_contractedMomentum_phase {c : Constants} (A : Shear c) (T : Taper)
    {s : Set ℝ} (hs : MeasurableSet s) (hfinite : volume s < ⊤)
    {ι : Type} (b : HilbertBasis ι ℂ radialHilbert.E) (keep : Finset ι) (w : ι → ℝ)
    (hEigen : ∀ i, concentration T s hs (b i) = (w i : ℂ) • b i)
    (hkeep : ∀ i ∈ keep, 1 / 2 ≤ w i) :
    ∃ L : Radial →L[ℂ] Radial, ‖L‖ ^ 2 ≤ 2 ∧
      ∀ i : keep,
        Real.sqrt (∫ d in s, ‖L (b i) d‖ ^ 2) ≤ Real.sqrt 2 ∧
        ∀ (H : Harmonics) (m : ModeIndex) (imaginary : Bool) (a : SpinPair),
          contractedMomentum A (TerminalRealFrame.whiteRow (mode H m (b i)) imaginary) a
            =ᵐ[volume] fun q =>
              (∫ d in s, conj (signedRadialCoefficient m imaginary false (L (b i) d)) *
                contractedModeTerm (contractedModeSymbol A T H m a) false d q) +
              (∫ d in s, conj (signedRadialCoefficient m imaginary true (L (b i) d)) *
                contractedModeTerm (contractedModeSymbol A T H m a) true d q) := by
  obtain ⟨L, hL, hEval⟩ := retained_radialEvaluation T hs hfinite b keep w hEigen hkeep
  exact ⟨L, hL, fun i => ⟨(hEval i).2, fun H m imaginary a =>
    contractedMomentum_whiteMode_phase A T s H m (b i) (L (b i)) imaginary a (hEval i).1⟩⟩

private theorem radius_permute (k : Shell 3) (σ : Equiv.Perm (Fin 3)) :
    radius (k ∘ σ) = radius k :=
  congrArg Real.sqrt (Equiv.sum_comp σ fun i => ‖k i‖ ^ 2)

/-- The literal dyadic weight is invariant under simultaneous leg relabeling. -/
theorem dyadicWeight_permute (cut : ShearCut) (k : Shell 3) (σ : Equiv.Perm (Fin 3)) :
    cut.weight (k ∘ σ) = cut.weight k := by
  simp only [weight_eq, weightTerm, radius_permute]
  congr 1
  funext j
  congr 1
  exact Equiv.prod_comp σ fun i =>
    cut.mu (scale cut j * Real.sqrt (Real.log (2 + scale cut j)) * ‖k i‖)

/-- Permutation averaging preserves the common cutoff in the white symbol. -/
theorem average_scaledSymbol_cut (c : Constants) (cut : ShearCut)
    (S : Shell 3 → Spins 3 → ℂ) (k : Shell 3) (a : Spins 3) :
    WhiteSymbol.average (WhiteSymbol.scaledSymbol c cut S) k a =
      (cut.weight k : ℂ) * WhiteSymbol.average (fun l b => (legScale c l : ℂ) * S l b) k a := by
  simp only [WhiteSymbol.average, WhiteSymbol.rotate, WhiteSymbol.scaledSymbol,
    Complex.ofReal_mul, dyadicWeight_permute, mul_assoc, ← Finset.mul_sum]
  ring

def translatedTriple (q : Plane) : Shell 3 := planeTriple (-q.1, q.1 - q.2)

/-- Factoring the installed white witness leaves a common cutoff outside
the full spin sum, including the TT components. -/
theorem contractedModeSymbol_cut {c : Constants} (A : Shear c) (T : Taper)
    (H : Harmonics) (m : ModeIndex) (i : SpinPair) (q : Plane)
    (S : Shell 3 → Spins 3 → ℂ)
    (hK : A.K = WhiteSymbol.average (WhiteSymbol.scaledSymbol c A.cut S)) :
    contractedModeSymbol A T H m i q =
      (A.cut.weight (translatedTriple q) : ℂ) *
        conj (∑ a : Spins 3, if (a 1, a 2) = i then
          WhiteSymbol.average (fun l b => (legScale c l : ℂ) * S l b) (translatedTriple q) a *
            retainedFactor T H m (-q.1) (a 0) else 0) := by
  unfold contractedModeSymbol
  rw [hK, ← Complex.conj_ofReal (A.cut.weight (translatedTriple q)), ← map_mul, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : (a 1, a 2) = i
  · simp only [ha, ite_true, average_scaledSymbol_cut, translatedTriple, mul_assoc]
  · simp [ha]

/-- A lower bound on one physical frequency restricts all active dyadic
scales and gives an explicit lower bound on every physical frequency. -/
theorem dyadicWeight_frequency_band {cut : ShearCut} {k : Shell 3} {t : ℝ}
    (ht : 0 < t) (hLeg : t ≤ ‖k 0‖) (h : cut.weight k ≠ 0) (i : Fin 3) :
    t / (2 * Real.sqrt (Real.log (2 + 2 / t))) < ‖k i‖ ∧ ‖k i‖ < 2 := by
  obtain ⟨j, hj⟩ : ∃ j, weightTerm cut k j ≠ 0 := by
    by_contra! hz
    exact h (by simp [weight_eq, hz])
  have hs : 0 < scale cut j := by unfold scale; positivity
  have hs₁ : 1 ≤ scale cut j := by unfold scale; exact one_le_pow₀ (by norm_num)
  have hs₂ : scale cut j < 2 / t := (lt_div_iff₀ ht).2
    ((mul_le_mul_of_nonneg_left hLeg hs.le).trans_lt (dyadicWeightTerm_frequency hj 0).2)
  have hlog : Real.sqrt (Real.log (2 + scale cut j)) ≤ Real.sqrt (Real.log (2 + 2 / t)) :=
    Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (by linarith))
  have hpos : 0 < Real.sqrt (Real.log (2 + 2 / t)) :=
    Real.sqrt_pos.2 (Real.log_pos (by linarith [div_pos (show (0 : ℝ) < 2 by norm_num) ht]))
  have hi := dyadicWeightTerm_frequency hj i
  refine ⟨(div_lt_iff₀ (by positivity : 0 < 2 * Real.sqrt (Real.log (2 + 2 / t)))).2 ?_, ?_⟩
  · have hmul := mul_le_mul hs₂.le hlog (Real.sqrt_nonneg _) (by positivity : 0 ≤ 2 / t)
    have hh := hi.1.trans_le (mul_le_mul_of_nonneg_right hmul (norm_nonneg (k i)))
    have hh' := mul_lt_mul_of_pos_left hh ht
    calc
      t = t * 1 := by ring
      _ < t * (2 / t * Real.sqrt (Real.log (2 + 2 / t)) * ‖k i‖) := hh'
      _ = ‖k i‖ * (2 * Real.sqrt (Real.log (2 + 2 / t))) := by field_simp
  · exact (le_mul_of_one_le_left (norm_nonneg (k i)) hs₁).trans_lt hi.2

private theorem radius_sq_smooth :
    ContDiff ℝ ∞ (fun k : Shell 3 => ∑ i, ‖k i‖ ^ 2) :=
  ContDiff.sum fun i _ => (contDiff_apply ℝ Space3 i).norm_sq ℝ

private theorem radius_smoothAt {k : Shell 3} (h : 0 < radius k) :
    ContDiffAt ℝ ∞ radius k := by
  refine radius_sq_smooth.contDiffAt.sqrt ?_
  intro hz
  exact h.ne' (by simp [radius, hz])

private theorem cut_smooth (cut : ShearCut) :
    ContDiff ℝ ∞ cut.rho ∧ ContDiff ℝ ∞ cut.mu :=
  ⟨contDiff_infty.mpr fun n => (cut.smooth n).1, contDiff_infty.mpr fun n => (cut.smooth n).2⟩

private theorem weightTerm_smoothAt (cut : ShearCut) (j : ℕ) {k : Shell 3}
    (h : 0 < radius k) : ContDiffAt ℝ ∞ (fun l : Shell 3 => weightTerm cut l j) k := by
  let M := scale cut j * Real.sqrt (Real.log (2 + scale cut j))
  have hM (i : Fin 3) : ContDiffAt ℝ ∞ (fun l : Shell 3 => cut.mu (M * ‖l i‖)) k := by
    by_cases hi : k i = 0
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      have hc : Continuous (fun l : Shell 3 => M * ‖l i‖) :=
        continuous_const.mul ((continuous_apply i).norm)
      have h1 : ContinuousAt (fun _ : Shell 3 => (1 : ℝ)) k := continuousAt_const
      filter_upwards [hc.continuousAt.eventually_lt h1
        (by simp [hi])] with l hl
      exact cut.step.2.1 _ hl.le
    · exact (cut_smooth cut).2.contDiffAt.comp k
        (contDiffAt_const.mul ((contDiffAt_apply ℝ Space3 i k).norm ℝ hi))
  simp only [weightTerm, radialTerm, Fin.prod_univ_three]
  exact ((cut_smooth cut).1.contDiffAt.comp k
    (contDiffAt_const.mul (radius_smoothAt h))).mul (((hM 0).mul (hM 1)).mul (hM 2))

/-- Around any nonzero triple the cutoff agrees with a fixed finite dyadic
sum. Each term is locally smooth even when an individual leg vanishes. -/
theorem dyadicWeight_smoothAt (cut : ShearCut) {k : Shell 3} (h : 0 < radius k) :
    ContDiffAt ℝ ∞ cut.weight k := by
  let t := radius k / 2
  have ht : 0 < t := by dsimp [t]; positivity
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 / t) (show (1 : ℝ) < 2 by norm_num)
  have ht' : t < radius k := by dsimp [t]; linarith
  apply (ContDiffAt.sum (s := Finset.range N) fun j _ => weightTerm_smoothAt cut j h)
    |>.congr_of_eventuallyEq
  have hr : Continuous radius := Real.continuous_sqrt.comp radius_sq_smooth.continuous
  filter_upwards [continuousAt_const.eventually_lt hr.continuousAt ht'] with l hl
  rw [weight_eq, tsum_eq_sum (s := Finset.range N)]
  intro j hj
  by_contra hn
  have hjN : N ≤ j := Nat.le_of_not_gt (fun hlt => hj (Finset.mem_range.mpr hlt))
  have hlarge : 2 / t < scale cut j := hN.trans_le
    (pow_le_pow_right₀ (by norm_num) (show N ≤ j + cut.first by omega))
  have hρ : cut.rho (scale cut j * radius l) ≠ 0 := by
    intro hz
    exact hn (by simp [weightTerm, radialTerm, hz])
  have hmul := (div_lt_iff₀ ht).mp hlarge
  have hs : 0 ≤ scale cut j := by unfold scale; positivity
  exact (not_lt_of_ge (hmul.le.trans (mul_le_mul_of_nonneg_left hl.le hs))) (rho_mem cut hρ).2

private theorem translatedTriple_apply (q : Plane) (i : Fin 3) :
    translatedTriple q i = ![-q.1, q.1 - q.2, q.2] i := by
  fin_cases i
  · rfl
  · rfl
  · change -(-q.1) - (q.1 - q.2) = q.2
    abel

private theorem translatedTriple_smooth : ContDiff ℝ ∞ translatedTriple := by
  apply contDiff_pi.mpr
  intro i
  simp_rw [translatedTriple_apply]
  fin_cases i <;> (dsimp; fun_prop)

private theorem translatedWeight_joint_smoothAt (cut : ShearCut) (q : Plane) (hk : q.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun l : Plane => (cut.weight (translatedTriple l) : ℂ)) q := by
  have hr : 0 < radius (translatedTriple q) := by
    apply Real.sqrt_pos.2
    apply (sq_pos_of_pos (norm_pos_iff.mpr (neg_ne_zero.mpr hk))).trans_le
    simpa only [translatedTriple_apply, Matrix.cons_val_zero] using
      (Finset.single_le_sum (fun i _ => sq_nonneg ‖translatedTriple q i‖)
        (Finset.mem_univ (0 : Fin 3)))
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp q
    ((dyadicWeight_smoothAt cut hr).comp q translatedTriple_smooth.contDiffAt)

/-- The translated marked symbol is supported in a closed band on all
three legs when the contracted radial taper has a positive lower edge. -/
theorem contractedModeSymbol_support_band {c : Constants} (A : Shear c) (T : Taper)
    (H : Harmonics) (m : ModeIndex) (i : SpinPair) (p : Space3)
    (S : Shell 3 → Spins 3 → ℂ)
    (hK : A.K = WhiteSymbol.average (WhiteSymbol.scaledSymbol c A.cut S))
    {t : ℝ} (ht : 0 < t) (hT : tsupport T.χ ⊆ Ici t) (j : Fin 3) :
    tsupport (fun k : Space3 => contractedModeSymbol A T H m i (k, p)) ⊆
      {k | ‖translatedTriple (k, p) j‖ ∈ Icc (t / (2 * Real.sqrt (Real.log (2 + 2 / t)))) 2} := by
  have hC : Continuous (fun k : Space3 => ‖translatedTriple (k, p) j‖) :=
    (((continuous_apply j).comp translatedTriple_smooth.continuous).comp
      (continuous_id.prodMk continuous_const)).norm
  apply closure_minimal _ (isClosed_Icc.preimage hC)
  intro k hk
  have hk' := Function.mem_support.mp hk
  have hχ : T.χ ‖k‖ ≠ 0 := by
    intro hz
    exact hk' (by simp [contractedModeSymbol, retainedFactor, norm_neg, hz])
  have hkT := hT (subset_tsupport T.χ (Function.mem_support.mpr hχ))
  have hW : A.cut.weight (translatedTriple (k, p)) ≠ 0 := by
    intro hz
    apply hk'
    rw [contractedModeSymbol_cut A T H m i (k, p) S hK, hz]
    simp
  have h0 : t ≤ ‖translatedTriple (k, p) 0‖ := by
    change t ≤ ‖-k‖
    rwa [norm_neg]
  have hb := dyadicWeight_frequency_band ht h0 hW j
  exact ⟨hb.1.le, hb.2.le⟩

/-- Smoothness on the nonzero-leg chart extends to the full momentum slice
because the actual marked symbol is supported in a positive compact band. -/
theorem contractedModeSymbol_slice_regular {c : Constants} (A : Shear c) (T : Taper)
    (H : Harmonics) (m : ModeIndex) (i : SpinPair) (p : Space3)
    (S : Shell 3 → Spins 3 → ℂ)
    (hK : A.K = WhiteSymbol.average (WhiteSymbol.scaledSymbol c A.cut S))
    {t : ℝ} (ht : 0 < t) (hT : tsupport T.χ ⊆ Ici t)
    (hSmooth : ∀ k, (∀ j, translatedTriple (k, p) j ≠ 0) →
      ContDiffAt ℝ ∞ (fun l : Space3 => contractedModeSymbol A T H m i (l, p)) k) :
    let F := fun k : Space3 => contractedModeSymbol A T H m i (k, p)
    ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ (0 : Space3) ∉ tsupport F ∧
      Integrable (fun k : Space3 => contractedModeSymbol A T H m i (k + p, p)) := by
  dsimp only
  let F := fun k : Space3 => contractedModeSymbol A T H m i (k, p)
  let L := t / (2 * Real.sqrt (Real.log (2 + 2 / t)))
  have hlog : 0 < Real.log (2 + 2 / t) :=
    Real.log_pos (by linarith [div_pos (show (0 : ℝ) < 2 by norm_num) ht])
  have hL : 0 < L := by dsimp [L]; positivity
  have hband := contractedModeSymbol_support_band A T H m i p S hK ht hT
  have hNorm (k : Space3) : ‖translatedTriple (k, p) 0‖ = ‖k‖ := norm_neg k
  have hC : HasCompactSupport F := (isCompact_closedBall 0 2).of_isClosed_subset
    isClosed_closure fun k hk => by
      have hu := (hband 0 hk).2
      simpa only [Metric.mem_closedBall, dist_zero_right, ← hNorm k] using hu
  have hn : ∀ k ∈ tsupport F, ∀ j, translatedTriple (k, p) j ≠ 0 := fun k hk j =>
    norm_pos_iff.mp (hL.trans_le (hband j hk).1)
  have hz : (0 : Space3) ∉ tsupport F := fun h => hn 0 h 0 (neg_zero (G := Space3))
  have hS : ContDiff ℝ ∞ F := by
    apply contDiff_iff_contDiffAt.mpr
    intro k
    by_cases hk : k ∈ tsupport F
    · exact hSmooth k (hn k hk)
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hk] with l hl
      exact image_eq_zero_of_notMem_tsupport hl
  exact ⟨hS, hC, hz, by simpa only [add_comm] using
    (hS.continuous.integrable_of_hasCompactSupport hC).comp_add_left p⟩

open TerminalOuterSymbolBudget (directionalJet jetL1On leibnizConstant)

/-- On a fixed positive frequency band, every directional derivative of
the cutoff is bounded uniformly in the unit direction and spectator. -/
theorem translatedWeight_fixedBand_jet_le (cut : ShearCut) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    ∃ D ≥ 0, ∀ p k u : Space3, ‖p‖ ≤ 2 → t ≤ ‖k‖ → ‖k‖ ≤ 2 → ‖u‖ = 1 →
      ‖directionalJet u n (fun l => (cut.weight (translatedTriple (l, p)) : ℂ)) k‖ ≤ D := by
  let F := fun q : Plane => (cut.weight (translatedTriple q) : ℂ)
  let s := {q : Plane | t ≤ ‖q.1‖} ∩ Metric.closedBall (0 : Plane) 2
  have hs : IsCompact s := (isCompact_closedBall _ _).inter_left
    (isClosed_le continuous_const continuous_fst.norm)
  have hf (q : Plane) (hq : q ∈ s) : ContDiffAt ℝ ∞ F q :=
    translatedWeight_joint_smoothAt cut q (norm_ne_zero_iff.mp (ht.trans_le hq.1).ne')
  have hc : ContinuousOn (iteratedFDeriv ℝ n F) s := fun q hq =>
    ((hf q hq).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
  obtain ⟨D, hD⟩ := hs.exists_bound_of_continuousOn hc
  refine ⟨max 0 D, le_max_left _ _, fun p k u hp hk hK hu => ?_⟩
  have hq : (k, p) ∈ s := ⟨hk, by
    simpa only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] using ⟨hK, hp⟩⟩
  let L : Space3 →L[ℝ] Plane := (ContinuousLinearMap.id ℝ Space3).prod 0
  have hL (w : Space3) : (0, p) + L w = (w, p) := by
    change (0 + w, p + 0) = (w, p)
    simp
  have hU : ‖L u‖ = 1 := by
    change ‖(u, (0 : Space3))‖ = 1
    simp [Prod.norm_def, hu]
  have hq' : ContDiffAt ℝ ∞ F ((0, p) + L k) := hL k ▸ hf (k, p) hq
  have he := directionalJet_affine L (0, p) u k n hq'
  simp_rw [hL] at he
  rw [he, directionalJet_eq_fderiv (L u) (k, p) n (hf (k, p) hq)]
  exact ((iteratedFDeriv ℝ n F (k, p)).le_opNorm (fun _ => L u)).trans
    (by simpa only [hU, Finset.prod_const_one, mul_one] using
      (hD (k, p) hq).trans (le_max_right 0 D))

/-- The exact cutoff and the remaining spin amplitude propagate their
directional budgets by the maintained Leibniz estimate. -/
theorem contractedModeSymbol_jetL1On_le (cut : ShearCut) (p u : Space3)
    {s : Set Space3} (hs : MeasurableSet s) (hz : (0 : Space3) ∉ s)
    {F : Space3 → ℂ} (hF : ∀ k ∈ s, ContDiffAt ℝ ∞ F k)
    {Λ M : ℝ} (hΛ : 0 ≤ Λ) (B D : ℕ → ℝ) (hB₀ : ∀ j, 0 ≤ B j)
    (hB : ∀ j k, k ∈ s →
      ‖directionalJet u j (fun l => (cut.weight (translatedTriple (l, p)) : ℂ)) k‖ ≤
        B j * Λ ^ j)
    (hI : ∀ j, IntegrableOn (fun k => ‖directionalJet u j F k‖) s)
    (hD : ∀ j, jetL1On u j F s ≤ D j * M * Λ ^ j) (n : ℕ) :
    IntegrableOn (fun k =>
      ‖directionalJet u n (fun l => (cut.weight (translatedTriple (l, p)) : ℂ) * F l) k‖) s ∧
      jetL1On u n (fun l => (cut.weight (translatedTriple (l, p)) : ℂ) * F l) s ≤
        leibnizConstant B D n * M * Λ ^ n := by
  have hCut (k : Space3) (hk : k ∈ s) :
      ContDiffAt ℝ ∞ (fun l => (cut.weight (translatedTriple (l, p)) : ℂ)) k :=
    (translatedWeight_joint_smoothAt cut (k, p) (fun h => hz (h ▸ hk))).comp k
      (contDiffAt_id.prodMk contDiffAt_const)
  simpa only [mul_one, one_mul] using
    jetL1On_mul_le u hs hCut hF (Ma := 1) hΛ zero_le_one B D hB₀
      (by simpa only [mul_one] using hB) hI hD n

/-- The signed spatial phase in translated momentum, with the exact
unimodular translation factor of the partial Fourier transform. -/
theorem partialPosition_contractedModeTerm (B : Plane → ℂ) (b : Bool)
    (d : ℝ) (x p : Space3) :
    partialPosition (contractedModeTerm B b d) (x, p) =
      Complex.exp ((↑(-⟪p, x⟫_ℝ) : ℂ) * Complex.I) *
        (((2 * Real.pi) ^ (-3 / 2 : ℝ) : ℝ) • ∫ k,
          Complex.exp ((↑(⟪k, x⟫_ℝ - (if b then d else -d) * ‖k‖) : ℂ) * Complex.I) *
            B (k, p)) := by
  rw [show contractedModeTerm B b d = fun q =>
    Complex.exp ((↑(-(if b then d else -d) * ‖q.1 + q.2‖) : ℂ) * Complex.I) *
      B (q.1 + q.2, q.2) from funext (contractedModeTerm_phase B b d)]
  exact partialPosition_shiftedPhase B (if b then d else -d) x p

/-- The other white quadrature phase uses the same positive-distance
exterior estimate with a conjugated amplitude and reflected position. -/
theorem partialPosition_contractedModeTerm_reflect (B : Plane → ℂ) (d : ℝ) (x p : Space3) :
    partialPosition (contractedModeTerm B false d) (x, p) =
      conj (partialPosition (contractedModeTerm (fun q => conj (B q)) true d) (-x, p)) := by
  rw [partialPosition_integral, partialPosition_integral, Complex.real_smul, Complex.real_smul,
    map_mul, Complex.conj_ofReal, ← integral_conj]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun k => by
    have hc (a : ℝ) : Complex.exp ((a : ℂ) * Complex.I) = cis a := by rw [cis, mul_comm]
    simp only [hc, map_mul, conj_cis_eq, inner_neg_right, neg_neg]
    simp [contractedModeTerm, signedRadialPhase, conj_cis_eq]

/-- Polar integration after the physical shift gives the exact inner
phase gap for every direction and both white quadratures. The radial
measure carries the three-dimensional Jacobian. -/
theorem partialPosition_contractedModeTerm_polar (B : Plane → ℂ) (b : Bool)
    (d : ℝ) (x p : Space3) :
    partialPosition (contractedModeTerm B b d) (x, p) =
      Complex.exp ((↑(-⟪p, x⟫_ℝ) : ℂ) * Complex.I) *
        (((2 * Real.pi) ^ (-3 / 2 : ℝ) : ℝ) •
          ∫ z : Angle × Ioi (0 : ℝ),
            Complex.exp ((↑(-z.2.val * TerminalInnerLocalization.phaseGap
              (if b then d else -d) x z.1) : ℂ) * Complex.I) *
              B (z.2.val • z.1.val, p) ∂(solid.prod (Measure.volumeIoiPow 2))) := by
  rw [partialPosition_contractedModeTerm]
  congr 2
  rw [← polarPoint_measurePreserving.integral_comp polarPoint_measurableEmbedding]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    dsimp only [Function.comp_apply, polarPoint, TerminalInnerLocalization.phaseGap]
    rw [real_inner_smul_left, norm_smul, Real.norm_of_nonneg z.2.property.le,
      mem_sphere_zero_iff_norm.mp z.1.property, mul_one, real_inner_comm (z.1 : Space3) x]
    congr 3
    ring

private theorem contractedModeTerm_fubini (B : Plane → ℂ) (b : Bool)
    {s : Set ℝ} {a : ℝ → ℂ} (ha : IntegrableOn a s)
    (x p : Space3) (hB : Integrable (fun k => B (k + p, p))) :
    let W := fun k : Space3 => Complex.exp (↑⟪k, x⟫_ℝ * Complex.I)
    Integrable (fun k => W k * ∫ d in s, a d * contractedModeTerm B b d (k, p)) ∧
      ((2 * Real.pi) ^ (-3 / 2 : ℝ) : ℝ) •
          (∫ k, W k * ∫ d in s, a d * contractedModeTerm B b d (k, p)) =
        ∫ d in s, a d * partialPosition (contractedModeTerm B b d) (x, p) := by
  dsimp only
  let μ := (volume : Measure ℝ).restrict s
  let W (k : Space3) := Complex.exp (↑⟪k, x⟫_ℝ * Complex.I)
  let G (z : Space3 × ℝ) := W z.1 * (a z.2 * contractedModeTerm B b z.2 (z.1, p))
  have hw : Continuous W := by unfold W; fun_prop
  have hp : Continuous (fun z : Space3 × ℝ => conj (signedRadialPhase b ‖z.1 + p‖ z.2)) := by
    apply Complex.continuous_conj.comp
    cases b
    · change Continuous (fun z : Space3 × ℝ => cis (-‖z.1 + p‖ * z.2))
      unfold cis
      fun_prop
    · change Continuous (fun z : Space3 × ℝ => cis (‖z.1 + p‖ * z.2))
      unfold cis
      fun_prop
  have hm : AEStronglyMeasurable G ((volume : Measure Space3).prod μ) :=
    hw.aestronglyMeasurable.comp_fst.mul
      (ha.aestronglyMeasurable.comp_snd.mul (hp.aestronglyMeasurable.mul hB.aestronglyMeasurable.comp_fst))
  have hG : Integrable G ((volume : Measure Space3).prod μ) := by
    apply (hB.norm.mul_prod ha.norm).mono' hm
    exact ae_of_all _ fun z => le_of_eq (by
      simp [G, W, contractedModeTerm, signedRadialPhase, cis_norm, mul_comm])
  have hK (k : Space3) : W k * (∫ d in s, a d * contractedModeTerm B b d (k, p)) =
      ∫ d, G (k, d) ∂μ := by
    rw [← integral_const_mul]
  constructor
  · change Integrable (fun k => W k * ∫ d in s, a d * contractedModeTerm B b d (k, p))
    simp_rw [hK]
    exact hG.integral_prod_left
  · change ((2 * Real.pi) ^ (-3 / 2 : ℝ) : ℝ) •
        (∫ k, W k * ∫ d in s, a d * contractedModeTerm B b d (k, p)) = _
    simp_rw [hK]
    rw [integral_integral_swap (f := fun k d => G (k, d)) hG, ← integral_smul]
    apply integral_congr_ae
    exact ae_of_all _ fun d => by
      change ((2 * Real.pi) ^ (-3 / 2 : ℝ) : ℝ) • (∫ k, G (k, d)) =
        a d * partialPosition (contractedModeTerm B b d) (x, p)
      rw [partialPosition_integral, Complex.real_smul, Complex.real_smul, ← mul_assoc,
        ← integral_const_mul, ← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun k => by
        simp only [G, W]
        ring

/-- For almost every spectator momentum with an integrable translated
symbol, the physical contraction commutes with the signed distance
integrals in the partial inverse Fourier transform. -/
theorem contractedPosition_whiteMode_phase {c : Constants} (A : Shear c) (T : Taper)
    (s : Set ℝ) (H : Harmonics) (m : ModeIndex) (v : Radial) (a : ℝ → ℂ)
    (imaginary : Bool) (i : SpinPair) (ha : IntegrableOn a s)
    (hEval : (⇑v : ℝ → ℂ) =ᵐ[volume] radialEvaluation T s a)
    (hB : ∀ᵐ p : Space3 ∂volume,
      Integrable (fun k => contractedModeSymbol A T H m i (k + p, p))) :
    ∀ᵐ p : Space3 ∂volume, ∀ x : Space3,
      contractedPosition A (TerminalRealFrame.whiteRow (mode H m v) imaginary) i (x, p) =
        (∫ d in s, conj (signedRadialCoefficient m imaginary false (a d)) *
          partialPosition (contractedModeTerm (contractedModeSymbol A T H m i) false d) (x, p)) +
        (∫ d in s, conj (signedRadialCoefficient m imaginary true (a d)) *
          partialPosition (contractedModeTerm (contractedModeSymbol A T H m i) true d) (x, p)) := by
  have hm := contractedMomentum_whiteMode_phase A T s H m v a imaginary i hEval
  have hm' := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hm)
  filter_upwards [hm', hB] with p hM hP
  intro x
  let B := contractedModeSymbol A T H m i
  have hf (b : Bool) := contractedModeTerm_fubini B b
    (signedRadialCoefficient_integrable m imaginary b ha) x p hP
  have he :
      (∫ k, Complex.exp (↑⟪k, x⟫_ℝ * Complex.I) *
        contractedMomentum A (TerminalRealFrame.whiteRow (mode H m v) imaginary) i (k, p)) =
      ∫ k, Complex.exp (↑⟪k, x⟫_ℝ * Complex.I) *
        ((∫ d in s, conj (signedRadialCoefficient m imaginary false (a d)) *
            contractedModeTerm B false d (k, p)) +
          (∫ d in s, conj (signedRadialCoefficient m imaginary true (a d)) *
            contractedModeTerm B true d (k, p))) := by
    apply integral_congr_ae
    filter_upwards [hM] with k hk
    exact congrArg (fun z : ℂ => Complex.exp (↑⟪k, x⟫_ℝ * Complex.I) * z) hk
  rw [contractedPosition, partialPosition_integral, he]
  simp_rw [mul_add]
  rw [integral_add (hf false).1 (hf true).1, smul_add, (hf false).2, (hf true).2]

end QG.Scalar.Evaporation.TerminalContractedPhase
