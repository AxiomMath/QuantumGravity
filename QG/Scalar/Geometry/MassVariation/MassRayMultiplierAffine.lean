import QG.Scalar.Geometry.Dirichlet.PerturbJet

/-! Exact affine dependence of the canonical ADM density on the lapse
and shift jets with the spatial metric and momentum fixed. -/

noncomputable section

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian

set_option maxHeartbeats 700000

/-- Vary only the four lapse and shift slots and their first derivatives. -/
def IsMultiplierJet (m : AuxiliaryJetSpace) : Prop :=
  ∀ k : Option Axis, m (.inl (false,k)) = 0 ∧ ∀ i, m (.inr ((false,k),i)) = 0

private theorem densityRatePair_multiplier_affine (c : Constants) (H : DensityValues)
    (D : DensityRates) (V : DensityValues) (R : DensityRates)
    (hV : V.metric = 0) (hG : R.metricGrad = 0) (hP : R.momentum = 0)
    (hPi : R.scalarMomentum = 0) (hPhi : R.scalarGrad = 0) (t : ℝ) :
    let f (s : ℝ) := densityRatePair c (H.shiftBy V s) (D.shiftBy R s) (D.shiftBy R s)
    f t = f 0 + t * (f 1 - f 0) := by
  intro f
  have hLie (s : ℝ) :
      metricLieOfRates (H.shiftBy V s) (D.shiftBy R s) =
        metricLieOfRates H D + s • Matrix.of (fun i j => ∑ k,
          (V.shift k * D.metricGrad k i j +
           H.metric k j * R.shiftGrad i k + H.metric i k * R.shiftGrad j k)) := by
    ext i j
    simp only [metricLieOfRates, DensityValues.shiftBy, DensityRates.shiftBy, hV, hG,
      smul_zero, Pi.zero_apply, mul_zero, add_zero, Matrix.add_apply, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hdet (s : ℝ) : (H.shiftBy V s).metric = H.metric := by
    simp [DensityValues.shiftBy, hV]
  have hconn (s : ℝ) : connectionOfRates H.metric⁻¹ (D.shiftBy R s) =
      connectionOfRates H.metric⁻¹ D := by
    funext i j k
    simp [connectionOfRates, DensityRates.shiftBy, hG]
  have hdot (T U P : Mat3) (s : ℝ) : dot3 (T + s • U) P = dot3 T P + s * dot3 U P := by
    simp only [dot3, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  change densityRatePair c (H.shiftBy V t) (D.shiftBy R t) (D.shiftBy R t) = _
  dsimp only [f]
  simp only [densityRatePair]
  simp only [hdet, hconn, hLie, hdot]
  simp only [DensityValues.shiftBy,
    DensityRates.shiftBy, hV, hG, hP, hPi, hPhi, smul_zero, Pi.zero_apply, mul_zero, add_zero,
    zero_mul, one_mul, add_mul, mul_add, Finset.sum_add_distrib]
  have hsum (a b : Axis → ℝ) (s : ℝ) : (∑ i, a i * (s * b i)) = s * ∑ i, a i * b i := by
    simp only [Finset.mul_sum, mul_left_comm]
  have hsum' (a b : Axis → ℝ) (s : ℝ) : (∑ i, (s * a i) * b i) = s * ∑ i, a i * b i := by
    simp only [Finset.mul_sum, mul_assoc]
  simp only [hsum, hsum']
  ring

theorem densityAtJet_shift_base (c : Constants) (H : DensityValues) (D : DensityRates)
    (q m : AuxiliaryJetSpace) :
    densityAtJet c H D (q + m) = densityAtJet c
      (H.shiftBy (valuesOfJet q) 1) (D.shiftBy (ratesOfJet q) 1) m := by
  calc
    _ = densityAtJet c H D ((1 : ℝ) • q + (1 : ℝ) • m) := by simp
    _ = _ := by
      unfold densityAtJet
      rw [valuesOfJet_shiftBy, ratesOfJet_shiftBy]

/-- The ADM first-order density is exactly affine on any line in the
multiplier fibers, with arbitrary primal and test jets. -/
theorem densityAtJet_multiplier_affine (c : Constants) (H : DensityValues) (D : DensityRates)
    (q m : AuxiliaryJetSpace) (hm : IsMultiplierJet m) (t : ℝ) :
    densityAtJet c H D (q + t • m) =
      densityAtJet c H D q + t * (densityAtJet c H D (q + m) - densityAtJet c H D q) := by
  let V := valuesOfJet m
  let R := ratesOfJet m
  have hV : V.metric = 0 := by
    ext i j
    simp [V, valuesOfJet, (hm none).1]
  have hG : R.metricGrad = 0 := by
    funext i j k
    simp [R, ratesOfJet, (hm none).2 i]
  have hP : R.momentum = 0 := by
    ext i j
    simp [R, ratesOfJet, fun k l => (hm (some k)).2 l]
  have he (s : ℝ) :
      densityAtJet c H D (q + s • m) =
        densityRatePair c ((H.shiftBy (valuesOfJet q) 1).shiftBy V s)
          ((D.shiftBy (ratesOfJet q) 1).shiftBy R s)
          ((D.shiftBy (ratesOfJet q) 1).shiftBy R s) := by
    unfold densityAtJet
    rw [show q + s • m = (1 : ℝ) • q + s • m by simp, valuesOfJet_shiftBy, ratesOfJet_shiftBy]
  have h := densityRatePair_multiplier_affine c (H.shiftBy (valuesOfJet q) 1)
    (D.shiftBy (ratesOfJet q) 1) V R hV hG hP rfl rfl t
  dsimp only at h
  rw [← he t, ← he 0, ← he 1] at h
  simpa only [zero_smul, one_smul, add_zero] using h

/-- With positive spatial determinant, the canonical first variation
changes by exactly the centre Hessian applied to a lapse-shift increment.
The test jet can contain both primal and multiplier components. -/
theorem densityAtJet_fderiv_multiplier_sub (c : Constants) (H : DensityValues)
    (D : DensityRates) (hH : 0 < H.metric.det)
    (m v : AuxiliaryJetSpace) (hm : IsMultiplierJet m) :
    let f := densityAtJet c H D
    (fderiv ℝ f m) v - (fderiv ℝ f 0) v = (fderiv ℝ (fderiv ℝ f) 0 m) v := by
  intro f
  have hmV (s : ℝ) : (H.shiftBy (valuesOfJet (s • m)) 1).metric = H.metric := by
    ext i j
    simp [DensityValues.shiftBy, valuesOfJet, (hm none).1]
  have hf (s : ℝ) : ContDiffAt ℝ 2 f (s • m) :=
    densityAtJet_smooth c H D _ (by rwa [hmV])
  let L (s : ℝ) := fderiv ℝ f (s • m) v
  have hTest (s : ℝ) : HasDerivAt (fun r : ℝ => f (r • v + s • m)) (L s) 0 := by
    have hline := ((hasDerivAt_id (0 : ℝ)).smul_const v).add_const (s • m)
    simp only [id_eq, one_smul] at hline
    exact ((hf s).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
      0 hline (by simp)
  have hAffine (s : ℝ) : L s = L 0 + s * (L 1 - L 0) := by
    have hd := (hTest 0).add (((hTest 1).sub (hTest 0)).const_mul s)
    apply (hTest s).unique
    refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
    simpa only [f, Pi.add_apply, Pi.sub_apply, zero_smul, one_smul, add_zero] using
      densityAtJet_multiplier_affine c H D (r • v) m hm s
  have hD : DifferentiableAt ℝ (fderiv ℝ f) 0 := by
    have hs : ContDiffAt ℝ 2 f 0 := by simpa only [zero_smul] using hf 0
    exact (hs.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hLine := (hasDerivAt_id (0 : ℝ)).smul_const m
  simp only [id_eq, one_smul] at hLine
  have hActual : HasDerivAt L ((fderiv ℝ (fderiv ℝ f) 0 m) v) 0 := by
    simpa only [L, map_zero, add_zero, Function.comp_apply] using
      (hD.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine (by simp)).clm_apply (hasDerivAt_const 0 v)
  have hAffineDeriv : HasDerivAt L (L 1 - L 0) 0 := by
    have hd := ((hasDerivAt_id (0 : ℝ)).mul_const (L 1 - L 0)).const_add (L 0)
    simpa only [one_mul] using hd.congr_of_eventuallyEq
      (Filter.Eventually.of_forall hAffine)
  simpa only [L, zero_smul, one_smul] using hAffineDeriv.unique hActual

end QG.Scalar.Geometry
