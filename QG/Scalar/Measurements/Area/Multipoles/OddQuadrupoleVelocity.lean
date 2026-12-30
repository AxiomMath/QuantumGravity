import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMatchedFlux
import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupolePhysicalWeight

/-! The normalized mixed velocity moment on the marked flat cone. -/

noncomputable section
open MeasureTheory Set Matrix QG.ScalarModel QG.ScalarModel.Null
open scoped ComplexConjugate ContDiff InnerProductSpace Matrix Topology

namespace QG.Scalar.Laboratory

open private inverseReal_double fourierFactor integrable_of_support_ball plane
  from QG.Scalar.Measurements.Area.Modular.AreaFlux
open private isCompact_momentumAnnulus from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleAnnular
open private quadrupoleMatrix from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleCanonical
open private oddQuadrupoleFixedMarkPlane_eq markFrequency_square_div_four
  from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupolePlanePairing
open private oddRadialKernel from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMatchedFlux

set_option maxHeartbeats 550000

private def velocityDensity (c : Constants) (z : Amp) (t : ℝ)
    (i : Component) (k : Space3) : ℂ :=
  -Complex.I * freeFlight t (toEnergy c z) k i / Real.sqrt 2

private theorem velocityDensity_continuous (c : Constants) {z : Amp} (hz : Annular z)
    (t : ℝ) (i : Component) : Continuous (velocityDensity c z t i) := by
  have hg : Continuous (fun k : Space3 => z k i) := (hz.2.1 i 0).continuous
  unfold velocityDensity freeFlight toEnergy weightedAmp
  simp only [Pi.smul_apply, Complex.real_smul]
  fun_prop

private theorem velocityDensity_zero (c : Constants) {z : Amp} {k : Space3} (hk : z k = 0)
    (t : ℝ) (i : Component) : velocityDensity c z t i k = 0 := by
  simp [velocityDensity, freeFlight, toEnergy, weightedAmp, hk]

private theorem freeVelocity_eq_inverseReal (c : Constants) {z : Amp} (hz : Annular z)
    (t : ℝ) (i : Component) (x : Space3) :
    velocity (freeFlight t (toEnergy c z)) i x = 2 * inverseReal (velocityDensity c z t i) x := by
  obtain ⟨s,b,_,_,hSupp⟩ := hz.2.2
  have hI : Integrable (velocityDensity c z t i) :=
    integrable_of_support_ball (b := b) (velocityDensity_continuous c hz t i)
      (fun k hk => velocityDensity_zero c (hSupp k (fun h => hk.not_ge h.2)) t i)
  unfold velocity
  have he : (fun k => -Complex.I * ((freeFlight t (toEnergy c z)) k i -
      realMate (freeFlight t (toEnergy c z)) k i) / (Real.sqrt 2 : ℂ)) =
      fun k => velocityDensity c z t i k + conj (velocityDensity c z t i (-k)) := by
    funext k
    simp only [velocityDensity, realMate, map_div₀, map_mul, map_neg, Complex.conj_I,
      neg_neg, Complex.conj_ofReal]
    ring
  rw [he, inverseReal_double hI]

private def velocityAngular (H : Harmonics) (j : Fin 5) (a b : Axis) (n : Space3) : ℝ :=
  n b * oddCurl (H.atMode (oddQuadrupoleMode j)) n a

private theorem velocityAngular_continuous (H : Harmonics) (j : Fin 5) (a b : Axis) :
    Continuous (velocityAngular H j a b) := by
  have hcoord (i : Axis) : Continuous (fun n : Space3 => n i) :=
    (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
  have hcross (i l : Axis) : Continuous (fun n : Space3 => crossMatrix n i l) := by
    fin_cases i <;> fin_cases l <;>
      first | exact continuous_const | exact hcoord _ | exact (hcoord _).neg
  unfold velocityAngular
  apply (hcoord b).mul
  simp_rw [show ∀ n : Space3, oddCurl (H.atMode (oddQuadrupoleMode j)) n a =
      ((-crossMatrix n) *ᵥ ((2 : ℝ) • (quadrupoleMatrix H j *ᵥ fun i => n i))) a
        from fun n => congrFun (oddQuadrupole_oddCurl_eq H j n) a]
  unfold Matrix.mulVec dotProduct
  simp only [Matrix.neg_apply, Pi.smul_apply, smul_eq_mul]
  exact continuous_finsetSum _ fun i _ => (hcross a i).neg.mul
    (continuous_const.mul (continuous_finsetSum _ fun l _ => continuous_const.mul (hcoord l)))

/-- The (r^2/sqrt{12})-normalized odd velocity moment. The mark is the
time of the vertex, so the velocity is sampled at (T-r). -/
def oddQuadrupoleVelocityMaster (c : Constants) (H : Harmonics) (j : Fin 5)
    (T : ℝ) (z : Amp) (r : ℝ) : ℝ :=
  r ^ 2 / Real.sqrt 12 * ∫ n : Angle,
    ∑ a : Axis, ∑ b : Axis, velocityAngular H j a b n.val *
      velocity (freeFlight (T - r) (toEnergy c z)) (tt a b) (r • n.val) ∂solid

private theorem weightedVelocity_eq_plane (c : Constants) {z : Amp} (t : ℝ)
    (k : Space3) (a b : Axis) :
    (fourierFactor : ℂ) * velocityDensity c z t (tt a b) k =
      (cis (-‖k‖ * t) * (-Complex.I * (‖k‖ : ℂ))) *
        ((fourierFactor : ℂ) *
          ((Real.sqrt (c.hbar * ‖k‖) / (Real.sqrt 2 * ‖k‖) : ℝ) : ℂ)) *
        z k (tt a b) := by
  unfold velocityDensity freeFlight toEnergy weightedAmp cis
  simp only [Pi.smul_apply, Complex.real_smul]
  have hphase : -Complex.I * (↑(t * ‖k‖) : ℂ) = Complex.I * (↑(-‖k‖ * t) : ℂ) := by
    push_cast
    ring
  rw [hphase]
  by_cases hk : k = 0
  · subst k
    simp
  · push_cast
    field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk),
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))]

private theorem mixedPlane_eq_kernel (c : Constants) (H : Harmonics) (j : Fin 5)
    (T : ℝ) {z : Amp} (hz : Annular z) {k : Space3} (hk : k ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    ((r : ℂ)^2 / Real.sqrt 12) * (fourierFactor : ℂ) *
      (∫ n : Angle, ∑ a : Axis, ∑ b : Axis, (velocityAngular H j a b n.val : ℂ) *
        (plane k (r • n.val) * velocityDensity c z (T-r) (tt a b) k) ∂solid) =
      oddQuadrupolePhysicalWeight c H j T z k * oddRadialKernel k r := by
  let X : Space3 → Mat3 := fun p => Matrix.of fun a b => (z p (tt a b)).re
  let Y : Space3 → Mat3 := fun p => Matrix.of fun a b => (z p (tt a b)).im
  let m : Space3 → ℂ := fun p => (fourierFactor : ℂ) *
    ((Real.sqrt (c.hbar * ‖p‖) / (Real.sqrt 2 * ‖p‖) : ℝ) : ℂ)
  let D (Z : Mat3) (n : Angle) : ℂ :=
    ((Z *ᵥ n.val.ofLp) ⬝ᵥ (oddCurl (H.atMode (oddQuadrupoleMode j)) n.val).ofLp : ℝ) *
      plane k (r • n.val)
  let A := (cis (-‖k‖ * (T-r)) * (-Complex.I * (‖k‖ : ℂ))) * m k
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  have hD (Z : Mat3) : Integrable (D Z) solid := by
    apply Continuous.integrable_of_hasCompactSupport
    · have he (n : Angle) : D Z n =
          (∑ a : Axis, ∑ b : Axis, ((velocityAngular H j a b n.val * Z a b : ℝ) : ℂ)) *
            plane k (r • n.val) := by
          unfold D
          congr 1
          norm_cast
          simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, velocityAngular]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      apply Continuous.congr (f := fun n : Angle =>
        (∑ a : Axis, ∑ b : Axis, ((velocityAngular H j a b n.val * Z a b : ℝ) : ℂ)) *
          plane k (r • n.val)) _ (fun n => (he n).symm)
      exact (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
        Complex.continuous_ofReal.comp
          (((velocityAngular_continuous H j a b).comp continuous_subtype_val).mul continuous_const)).mul
          (by unfold plane cis; fun_prop)
    · exact HasCompactSupport.of_compactSpace _
  have hPoint (n : Angle) :
      (fourierFactor : ℂ) * (∑ a : Axis, ∑ b : Axis, (velocityAngular H j a b n.val : ℂ) *
        (plane k (r • n.val) * velocityDensity c z (T-r) (tt a b) k)) =
      A * D (X k) n + (Complex.I * A) * D (Y k) n := by
    simp only [D, Matrix.mulVec, dotProduct, Finset.sum_mul, Complex.ofReal_sum, Complex.ofReal_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [show (fourierFactor : ℂ) * ((velocityAngular H j a b n.val : ℂ) *
        (plane k (r • n.val) * velocityDensity c z (T-r) (tt a b) k)) =
        ((velocityAngular H j a b n.val : ℂ) * plane k (r • n.val)) *
          ((fourierFactor : ℂ) * velocityDensity c z (T-r) (tt a b) k) by ring,
      weightedVelocity_eq_plane]
    change _ = A * (((X k a b : ℂ) * (n.val b : ℂ)) * _ * _) +
      Complex.I * A * (((Y k a b : ℂ) * (n.val b : ℂ)) * _ * _)
    simp only [m, A, velocityAngular, Complex.ofReal_mul]
    rw [← Complex.re_add_im (z k (tt a b))]
    dsimp [X,Y]
    ring
  rw [mul_assoc, ← integral_const_mul]
  simp_rw [hPoint]
  rw [integral_add ((hD (X k)).const_mul A) ((hD (Y k)).const_mul (Complex.I * A)),
    integral_const_mul, integral_const_mul]
  have he :
      ((r : ℂ)^2 / Real.sqrt 12) *
        (A * (∫ n : Angle, D (X k) n ∂solid) + Complex.I * A * (∫ n : Angle, D (Y k) n ∂solid)) =
      m k * oddQuadrupoleFixedMarkPlane H j (X k) k T r +
        (Complex.I * m k) * oddQuadrupoleFixedMarkPlane H j (Y k) k T r := by
    unfold oddQuadrupoleFixedMarkPlane
    change _ = m k * (cis _ * (_ * ∫ n : Angle, D (X k) n ∂solid)) +
      (Complex.I * m k) * (cis _ * (_ * ∫ n : Angle, D (Y k) n ∂solid))
    dsimp only [A]
    ring
  rw [he]
  obtain ⟨⟨hXs,hXt,hXk⟩,⟨hYs,hYt,hYk⟩⟩ := annularTensorParts_screen hz k
  rw [oddQuadrupoleFixedMarkPlane_eq H j (X k) hXs hXt hk hXk T hr,
    oddQuadrupoleFixedMarkPlane_eq H j (Y k) hYs hYt hk hYk T hr,
    oddQuadrupolePhysicalWeight_eq_plane_weights]
  change _ = (oddQuadrupoleMarkedWeight H j X T m k +
    oddQuadrupoleMarkedWeight H j Y T (fun p => Complex.I * m p) k) * oddRadialKernel k r
  unfold oddQuadrupoleMarkedWeight oddRadialKernel
  rw [markFrequency_square_div_four, inv_neg, div_eq_mul_inv (-1 : ℂ)]
  ring

/-- The actual free velocity moment equals the compact-annular physical
Fourier trace for every positive radius, with the original solid measure. -/
theorem oddQuadrupoleVelocityMaster_eq_annularTrace (c : Constants) (H : Harmonics)
    (j : Fin 5) (T : ℝ) {z : Amp} (hz : Annular z) {s b : ℝ} (hs : 0 < s)
    (hSupp : ∀ k ∉ momentumAnnulus s b, z k = 0) {r : ℝ} (hr : 0 < r) :
    oddQuadrupoleVelocityMaster c H j T z r =
      oddQuadrupoleAnnularTrace s b (oddQuadrupolePhysicalWeight c H j T z) r := by
  let M := momentumAnnulus s b
  let μ : Measure Space3 := volume.restrict M
  let F (a b : Axis) (k : Space3) (n : Angle) :=
    (velocityAngular H j a b n.val : ℂ) *
      (plane k (r • n.val) * velocityDensity c z (T-r) (tt a b) k)
  let K (k : Space3) (n : Angle) := ∑ a : Axis, ∑ b : Axis, F a b k n
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  have hM : IsCompact M := isCompact_momentumAnnulus s b
  have hFc (a b : Axis) : Continuous (Function.uncurry (F a b)) := by
    have hc : Continuous (fun p : Space3 × Angle => plane p.1 (r • p.2.val)) := by
      unfold plane cis
      fun_prop
    exact (Complex.continuous_ofReal.comp ((velocityAngular_continuous H j a b).comp
      (continuous_subtype_val.comp continuous_snd))).mul
      (hc.mul ((velocityDensity_continuous c hz (T-r) (tt a b)).comp continuous_fst))
  have hKc : Continuous (Function.uncurry K) :=
    continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => hFc a b
  have hK : Integrable (Function.uncurry K) (μ.prod solid) := by
    let : IsFiniteMeasure μ := ⟨(Measure.restrict_apply_univ M).trans_lt hM.measure_lt_top⟩
    apply hKc.integrable_of_hasCompactSupport
    refine HasCompactSupport.intro (hM.prod (isCompact_univ : IsCompact (univ : Set Angle))) ?_
    intro p hp
    have hk : p.1 ∉ M := fun h => hp ⟨h,mem_univ _⟩
    simp [Function.uncurry, K, F, velocityDensity_zero c (hSupp p.1 hk)]
  have hPoint (n : Angle) : (∑ a : Axis, ∑ b : Axis, velocityAngular H j a b n.val *
      velocity (freeFlight (T-r) (toEnergy c z)) (tt a b) (r • n.val)) =
      fourierFactor * (∫ k, K k n ∂μ).re := by
    have hFi (a b : Axis) : Integrable (fun k => F a b k n) μ :=
      ((hFc a b).comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact hM
    have hSum : (∫ k, K k n ∂μ) = ∑ a : Axis, ∑ b : Axis, ∫ k, F a b k n ∂μ := by
      unfold K
      rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hFi a b))]
      exact Finset.sum_congr rfl fun a _ => integral_finsetSum _ (fun b _ => hFi a b)
    rw [hSum, Complex.re_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Complex.re_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [freeVelocity_eq_inverseReal c hz]
    have hInt : (∫ k, F a b k n ∂μ) = ∫ k, F a b k n := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro k hk
      simp [F, velocityDensity_zero c (hSupp k hk)]
    rw [hInt]
    unfold F
    rw [integral_const_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    unfold inverseReal fourierFactor
    change _ = _ * (velocityAngular H j a b n.val *
      (∫ k, cis ⟪k,r • n.val⟫_ℝ * velocityDensity c z (T-r) (tt a b) k).re)
    ring
  have hRe : (∫ n : Angle, (∫ k, K k n ∂μ).re ∂solid) =
      (∫ n : Angle, ∫ k, K k n ∂μ ∂solid).re := by
    simpa only [RCLike.re_eq_complex_re, Function.uncurry] using
      (integral_re (𝕜 := ℂ) hK.integral_prod_right)
  unfold oddQuadrupoleVelocityMaster oddQuadrupoleAnnularTrace
  simp_rw [hPoint]
  rw [integral_const_mul, hRe, ← integral_integral_swap hK, ← mul_assoc,
    ← Complex.re_ofReal_mul, ← integral_const_mul]
  congr 1
  apply setIntegral_congr_fun hM.measurableSet
  intro k hk
  push_cast
  exact mixedPlane_eq_kernel c H j T hz (norm_pos_iff.mp (hs.trans_le hk.1)) hr


end QG.Scalar.Laboratory
