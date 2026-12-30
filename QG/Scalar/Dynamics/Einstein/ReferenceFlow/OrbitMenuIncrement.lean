import QG.Approximation.Symbols.MetricTests
import QG.Scalar.Geometry.Dirichlet.SolvedCurve
import QG.Scalar.Measurements.NullFaces.Operators.FaceLocalizedGreenProbe
import QG.Scalar.Laboratory.Newton.Shear.NewtonWeightedIncrements
import QG.Scalar.Laboratory.Newton.Shear.NewtonWeightedVelocity

/-! Total boundedness of first weighted labels of signed energy increments. -/

noncomputable section

open Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson QG.Scalar.Laboratory
open Canonical.BH.RegularFlow (coordinates)
open QG.Scalar.Geometry.Dirichlet
  (amplitude_norm_of_order solves_coordinates_hasDerivAt vectorField_X0 x_sub)
open private faceGreen_weight_bounded from QG.Scalar.Measurements.NullFaces.Operators.FaceLocalizedGreenProbe
open private weighted_amp_mono from QG.Scalar.Laboratory.Newton.Shear.NewtonWeightedIncrements

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

/-- A bounded signed duration transfers the uniform velocity clipping
estimate to each energy increment. Total boundedness of the unweighted
increments then gives total boundedness in the first weighted norm. -/
theorem orbit_menu_increment (c : Constants) {ι : Type}
    {ρ T s : ι → ℝ} {grad : ι → Amp → Amp} {x : ι → Amp} {y : ι → ℝ → Amp}
    {B τ : ℝ} (hSolve : ∀ i, solves (ρ i) (grad i) (x i) (y i) (T i))
    (hs : ∀ i, |s i| ≤ T i) (hT : ∀ i, T i ≤ τ)
    (hGrad : ∀ i t, |t| ≤ T i → X 2 (grad i (y i t)) ∧ xNorm 2 (grad i (y i t)) ≤ B ∧
      ∀ u ∈ Ioc (0 : ℝ) 1,
        normAmp ((Metric.ball (0 : Space3) u).indicator (grad i (y i t))) ≤ B * Real.sqrt u)
    (hCompact : TotallyBounded (range fun i => ampLp (y i (s i) - y i 0))) :
    (∀ i, Amplitude (weightAmp (newtonFirstWeight c) (y i (s i) - y i 0))) ∧
      TotallyBounded (range fun i => ampLp (weightAmp (newtonFirstWeight c) (y i (s i) - y i 0))) := by
  let w := newtonFirstWeight c
  let v (i : ι) (t : ℝ) := vectorField (grad i (y i t))
  let inc (i : ι) := y i (s i) - y i 0
  have hw := newtonFirstWeight_measurable c
  have hw₀ := newtonFirstWeight_nonneg c
  have hZero (i : ι) : |(0 : ℝ)| ≤ T i := by
    simpa only [abs_zero] using (abs_nonneg (s i)).trans (hs i)
  have hy (i : ι) (t : ℝ) (ht : |t| ≤ T i) : X 0 (y i t) :=
    ((hSolve i).2 t (abs_le.mp ht)).2.1 0
  have hv (i : ι) (t : ℝ) (ht : |t| ≤ T i) : X 0 (v i t) :=
    vectorField_X0 (hGrad i t ht).1
  have hd (i : ι) (t : ℝ) (ht : |t| ≤ T i) :
      HasDerivAt (fun r => coordinates 0 (y i r)) (coordinates 0 (v i t)) t :=
    solves_coordinates_hasDerivAt (hSolve i) 0 t (abs_le.mp ht)
  have hIncAmp (i : ι) : Amplitude (inc i) :=
    (amplitude_norm_of_order (x_sub (hy i _ (hs i)) (hy i 0 (hZero i)))).1
  obtain ⟨M, hM, hClip⟩ := newton_weighted_velocity c (le_max_left 0 B)
  have hVel (ε : ℝ) (hε : 0 < ε) : ∃ K ≥ (0 : ℝ), ∀ i t, |t| ≤ T i →
      Amplitude (weightAmp w (v i t)) ∧ normAmp (weightAmp w (v i t)) ≤ M ∧
        normAmp (weightAmp (fun k => w k - min K (w k)) (v i t)) ≤ ε := by
    obtain ⟨K, hK, bound⟩ := hClip ε hε
    refine ⟨K, hK, fun i t ht => ?_⟩
    obtain ⟨hGradX, hSize, hBall⟩ := hGrad i t ht
    exact bound hGradX (hSize.trans (le_max_right _ _)) fun u hu =>
      (hBall u hu).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
  obtain ⟨_, _, hFull⟩ := hVel 1 zero_lt_one
  have hWeighted (i : ι) : Amplitude (weightAmp w (inc i)) :=
    (newton_weighted_increments hw hw₀ hM (hy i) (hv i) (hd i)
      (fun t ht => ⟨(hFull i t ht).1, (hFull i t ht).2.1⟩) (s i) (hs i) 0 (hZero i)).1
  refine ⟨hWeighted, ?_⟩
  let F (i : ι) := ampLp (inc i)
  let G (i : ι) := ampLp (weightAmp w (inc i))
  change TotallyBounded (range G)
  rw [← image_univ]
  apply Approximation.tb_factor (f := F)
  · simpa only [image_univ] using hCompact
  intro ε hε
  let H := max 0 τ + 1
  have hH : 0 < H := add_pos_of_nonneg_of_pos (le_max_left _ _) zero_lt_one
  let η := ε / 3 / H
  have hη : 0 < η := div_pos (div_pos hε (by norm_num)) hH
  obtain ⟨K, hK, hVelTail⟩ := hVel η hη
  let clip (k : Space3) := min K (w k)
  let tail (k : Space3) := w k - clip k
  let C (i : ι) := ampLp (weightAmp clip (inc i))
  have hClipMeas : Measurable clip := measurable_const.min hw
  have hClip₀ (k : Space3) : 0 ≤ clip k := le_min hK (hw₀ k)
  have hClipBound (k : Space3) : |clip k| ≤ K :=
    (abs_of_nonneg (hClip₀ k)).trans_le (min_le_left _ _)
  have hTailMeas : Measurable tail := hw.sub hClipMeas
  have hTail₀ (k : Space3) : 0 ≤ tail k := sub_nonneg.mpr (min_le_right _ _)
  have hTailLe (k : Space3) : |tail k| ≤ |w k| := by
    rw [abs_of_nonneg (hTail₀ k), abs_of_nonneg (hw₀ k)]
    exact sub_le_self _ (hClip₀ k)
  have hTailInc (i : ι) : Amplitude (weightAmp tail (inc i)) ∧
      normAmp (weightAmp tail (inc i)) ≤ η * |s i - 0| := by
    refine newton_weighted_increments hTailMeas hTail₀ hη.le (hy i) (hv i) (hd i)
      (fun t ht => ?_) (s i) (hs i) 0 (hZero i)
    have he := hVelTail i t ht
    exact ⟨(weighted_amp_mono (amplitude_norm_of_order (hv i t ht)).1
      hTailMeas he.1 hTailLe).1, he.2.2⟩
  have hClipAmp (i : ι) : Amplitude (weightAmp clip (inc i)) :=
    (faceGreen_weight_bounded hClipMeas hK hClipBound (hIncAmp i)).1
  have hTailDist (i : ι) : dist (G i) (C i) ≤ ε / 3 := by
    have hSplit : weightAmp w (inc i) - weightAmp clip (inc i) =
        weightAmp tail (inc i) := by
      funext k
      simp only [tail, weightAmp, Pi.sub_apply, Complex.ofReal_sub, sub_smul]
    simp only [G, C, dist_eq_norm]
    rw [← ampLp_sub (hWeighted i) (hClipAmp i), hSplit, ampLp_norm (hTailInc i).1]
    have hTime : |s i - 0| ≤ H := by
      rw [sub_zero]
      exact ((hs i).trans ((hT i).trans (le_max_right _ _))).trans
        (le_add_of_nonneg_right zero_le_one)
    exact (hTailInc i).2.trans ((mul_le_mul_of_nonneg_left hTime hη.le).trans_eq
      (div_mul_cancel₀ _ hH.ne'))
  have hClipDist (i j : ι) : dist (C i) (C j) ≤ K * dist (F i) (F j) := by
    have hDiff := amplitude_sub (hIncAmp i) (hIncAmp j)
    have h := faceGreen_weight_bounded hClipMeas hK hClipBound hDiff
    simp only [C, F, dist_eq_norm]
    rw [← ampLp_sub (hClipAmp i) (hClipAmp j), ← weightAmp_sub,
      ← ampLp_sub (hIncAmp i) (hIncAmp j), ampLp_norm h.1, ampLp_norm hDiff]
    exact h.2
  have hK₁ : 0 < K + 1 := add_pos_of_nonneg_of_pos hK zero_lt_one
  let δ := ε / 3 / (K + 1)
  refine ⟨δ, div_pos (div_pos hε (by norm_num)) hK₁, fun i _ j _ hij => ?_⟩
  have hSmall : K * dist (F i) (F j) ≤ ε / 3 := calc
    _ ≤ (K + 1) * δ := mul_le_mul (le_add_of_nonneg_right zero_le_one) hij dist_nonneg hK₁.le
    _ = _ := by rw [mul_comm, div_mul_cancel₀ _ hK₁.ne']
  calc
    dist (G i) (G j) ≤ dist (G i) (C i) + (dist (C i) (C j) + dist (C j) (G j)) :=
      (dist_triangle _ _ _).trans (add_le_add le_rfl (dist_triangle _ _ _))
    _ ≤ ε / 3 + (ε / 3 + ε / 3) := add_le_add (hTailDist i)
      (add_le_add ((hClipDist i j).trans hSmall) ((dist_comm _ _).trans_le (hTailDist j)))
    _ = ε := by ring

end QG.Scalar.Dynamics.Einstein
