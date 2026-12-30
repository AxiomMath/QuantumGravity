import QG.Scalar.Laboratory.Newton.Shear.NewtonFirstMotion
import QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
import QG.Scalar.Geometry.Dirichlet.StrongBounds

/-! Interior continuity in the physical amplitude and all weighted label norms. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow
open QG.Scalar.Laboratory QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency
open private labelWeight_nonneg from QG.Boson.LabelBounds.Schwartz
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- The first-label derivative controls the infrared remainder in every
label norm, while solved energy coordinates control the higher frequencies. -/
theorem high_finite_continuity (c : Constants) {ρ T B : ℝ} {grad : Amp → Amp}
    {x : Amp} {y : ℝ → Amp} (hT : 0 ≤ T) (hSolve : solves ρ grad (toEnergy c x) y T)
    (hx : Amplitude x) (hxOne : Amplitude (weightAmp (labelWeight 1) x))
    (hxEnergy : X 2 (toEnergy c x)) (hB : 0 ≤ B)
    (hGrad : ∀ t, |t| ≤ T → X 2 (grad (y t)) ∧ xNorm 2 (grad (y t)) ≤ B ∧
      ∀ u ∈ Ioc (0 : ℝ) 1, normAmp ((Metric.ball (0 : Space3) u).indicator (grad (y t))) ≤
        B * Real.sqrt u) :
    ∀ s, |s| < T →
      ContinuousAt (fun q => ampLp (toAmp c (y q))) s ∧
        ∀ p, ContinuousAt (fun q => ampLp (weightAmp (labelWeight p) (toAmp c (y q)))) s := by
  obtain ⟨_, _, motion⟩ := newton_first_motion c hB
  have hMotion := motion hT hx hxOne le_rfl hxEnergy hSolve hGrad
  intro s hs
  let f (q : ℝ) := toAmp c (y q)
  let label (p : ℕ) (q : ℝ) := ampLp (weightAmp (labelWeight p) (f q))
  have hNear : ∀ᶠ q in 𝓝 s, |q| < T := (isOpen_lt continuous_abs continuous_const).mem_nhds hs
  have hFirst : ContinuousAt (label 1) s := by
    simpa only [one_smul] using ((hMotion s hs).2.2.2 1).continuousAt
  have hFirstDist : Tendsto (fun q => dist (label 1 q) (label 1 s)) (𝓝 s) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hFirst
  have hWeightSub (p : ℕ) {q : ℝ} (hq : |q| < T) :
      Amplitude (weightAmp (labelWeight p) (f q - f s)) := by
    rw [weightAmp_sub]
    exact amplitude_sub ((hMotion q hq).2.1 p) ((hMotion s hs).2.1 p)
  have hLabelDist (p : ℕ) {q : ℝ} (hq : |q| < T) :
      dist (label p q) (label p s) = normAmp (weightAmp (labelWeight p) (f q - f s)) := by
    dsimp only [label]
    rw [dist_eq_norm, ← ampLp_sub ((hMotion q hq).2.1 p) ((hMotion s hs).2.1 p),
      ← weightAmp_sub, ampLp_norm (hWeightSub p hq)]
  have hWeight01 (k : Space3) : labelWeight 0 k ≤ labelWeight 1 k := by
    simp only [labelWeight, pow_zero, one_mul, pow_one]
    exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (norm_nonneg _))
  have hWeight1 (k : Space3) : 1 ≤ labelWeight 1 k :=
    (show 1 ≤ labelWeight 0 k by
      rw [labelWeight, pow_zero, one_mul]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)).trans (hWeight01 k)
  constructor
  · apply tendsto_iff_dist_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hFirstDist
      (.of_forall fun _ => dist_nonneg) ?_
    filter_upwards [hNear] with q hq
    have hA := amplitude_sub (hMotion q hq).1 (hMotion s hs).1
    change dist (ampLp (f q)) (ampLp (f s)) ≤ dist (label 1 q) (label 1 s)
    rw [dist_eq_norm, ← ampLp_sub (hMotion q hq).1 (hMotion s hs).1, ampLp_norm hA, hLabelDist 1 hq]
    apply normAmp_le_of_component_le hA (hWeightSub 1 hq)
    intro k i
    change ‖(f q - f s) k i‖ ≤ ‖(labelWeight 1 k : ℂ) * (f q - f s) k i‖
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (labelWeight_nonneg 1 k)]
    exact le_mul_of_one_le_left (norm_nonneg _) (hWeight1 k)
  · intro p
    change ContinuousAt (label p) s
    have hCorr : ContinuousAt (fun q => coordinates p (y q)) s :=
      (solves_coordinates_hasDerivAt hSolve p s (abs_le.mp hs.le)).continuousAt
    have hCorrDist :
        Tendsto (fun q => dist (coordinates p (y q)) (coordinates p (y s))) (𝓝 s) (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp hCorr
    let C := Real.sqrt (Fintype.card Component)
    let K := (2 : ℝ) ^ (p + 1) / Real.sqrt c.hbar
    have hUpper := (hFirstDist.const_mul ((2 : ℝ) ^ p)).add ((hCorrDist.const_mul C).const_mul K)
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero, add_zero] using hUpper) (.of_forall fun _ => dist_nonneg) ?_
    filter_upwards [hNear] with q hq
    have hLow : normAmp (weightAmp (labelWeight 0) (f q - f s)) ≤ dist (label 1 q) (label 1 s) := by
      rw [hLabelDist 1 hq]
      apply normAmp_le_of_component_le (hWeightSub 0 hq) (hWeightSub 1 hq)
      intro k i
      change ‖(labelWeight 0 k : ℂ) * (f q - f s) k i‖ ≤
        ‖(labelWeight 1 k : ℂ) * (f q - f s) k i‖
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (labelWeight_nonneg _ _)]
      exact mul_le_mul_of_nonneg_right (hWeight01 k) (norm_nonneg _)
    have hAE : toEnergy c (f q - f s) =ᵐ[volume] y q - y s := by
      have hSub : toEnergy c (f q - f s) = toEnergy c (f q) - toEnergy c (f s) :=
        funext fun _ => smul_sub _ _ _
      rw [hSub]
      exact (toEnergy_toAmp c (y q)).sub (toEnergy_toAmp c (y s))
    have hXq := (hSolve.2 q (abs_le.mp hq.le)).2.1 p
    have hXs := (hSolve.2 s (abs_le.mp hs.le)).2.1 p
    have hX := x_sub hXq hXs
    have hEnergy := x_of_ae hX hAE.symm
    have hEnergyBound :
        xNorm p (toEnergy c (f q - f s)) ≤ C * dist (coordinates p (y q)) (coordinates p (y s)) := by
      refine (xNorm_le_coordinates hEnergy).trans_eq ?_
      rw [Canonical.SmallBranch.coordinates_congr hEnergy hX hAE, coordinates_sub hXq hXs, dist_eq_norm]
    rw [hLabelDist p hq]
    exact (newton_label_norm_le_of_energy c p (hWeightSub 0 hq) (hWeightSub p hq) hEnergy).trans
      (add_le_add (mul_le_mul_of_nonneg_left hLow (by positivity))
        (mul_le_mul_of_nonneg_left hEnergyBound (by positivity)))

end QG.Scalar.Fields
