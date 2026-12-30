import QG.Canonical.EnergyLabels
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAmbient
import QG.Scalar.Measurements.Stations.Optics.PrescribedSeed
import QG.Scalar.Measurements.Stations.Variation.StationMomentumWeight
import QG.Scalar.Measurements.Stations.Variation.StationVaryPotential

/-! Momentum weights for a fixed pair of Schwartz profiles and their seed coefficients. -/

noncomputable section

open MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.Energy
open QG.Geometry (Fields testD testD_apply)
open scoped ContDiff ENNReal

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingAmbient
open private radialSquared from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAmbient

set_option autoImplicit false

private theorem schwartzMomentumWeight (f : Test) :
    ∃ C > (0 : ℝ), StationMomentumWeight f C := by
  let derivativeNorm (i : Axis) := lpNorm (testD i f : Function3) 3 volume
  have derivativeNorm_nonneg (i : Axis) : 0 ≤ derivativeNorm i := lpNorm_nonneg
  let D := ∑ i : Axis, derivativeNorm i
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => derivativeNorm_nonneg i
  let C := 1 + ‖f.toBoundedContinuousFunction‖ + lpNorm (f : Function3) 3 volume + D
  refine ⟨C, ?_, f.smooth 1, ?_, f.memLp 3 volume, ?_, ?_⟩
  · unfold C
    linarith only [norm_nonneg f.toBoundedContinuousFunction,
      lpNorm_nonneg (f := (f : Function3)) (p := 3) (μ := volume), hD]
  · intro x
    rw [← Real.norm_eq_abs]
    exact (f.toBoundedContinuousFunction.norm_coe_le_norm x).trans (by
      unfold C
      linarith only [lpNorm_nonneg (f := (f : Function3)) (p := 3) (μ := volume), hD])
  · unfold C
    linarith only [norm_nonneg f.toBoundedContinuousFunction, hD]
  · intro i
    rw [← testD_apply]
    refine ⟨(testD i f).memLp 3 volume, ?_⟩
    exact (show derivativeNorm i ≤ D from
      Finset.single_le_sum (fun j _ => derivativeNorm_nonneg j) (Finset.mem_univ i)).trans (by
        unfold C
        linarith only [norm_nonneg f.toBoundedContinuousFunction,
          lpNorm_nonneg (f := (f : Function3)) (p := 3) (μ := volume)])

private theorem schwartzPairMomentumWeight (f g : Test) :
    ∃ C > (0 : ℝ), ∀ {R a d : ℝ}, |a| ≤ R → |d| ≤ R →
      StationMomentumWeight (a • (f : Function3) + d • (g : Function3)) (C * R) := by
  obtain ⟨F, hF, _, hFValue, hFLp, hFNorm, hFGrad⟩ := schwartzMomentumWeight f
  obtain ⟨G, hG, _, hGValue, hGLp, hGNorm, hGGrad⟩ := schwartzMomentumWeight g
  refine ⟨F + G, add_pos hF hG, ?_⟩
  intro R a d ha hd
  have hR : 0 ≤ R := (abs_nonneg a).trans ha
  have hBound {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hU : u ≤ F) (hV : v ≤ G) :
      |a| * u + |d| * v ≤ (F + G) * R := by
    calc
      _ ≤ R * F + R * G := add_le_add
        (mul_le_mul ha hU hu hR) (mul_le_mul hd hV hv hR)
      _ = _ := by ring
  have hLp {u v : Function3} (hu : MemLp u 3 volume) (hv : MemLp v 3 volume)
      (hU : lpNorm u 3 volume ≤ F) (hV : lpNorm v 3 volume ≤ G) :
      MemLp (a • u + d • v) 3 volume ∧ lpNorm (a • u + d • v) 3 volume ≤ (F + G) * R := by
    have hau := hu.const_smul a
    have hdv := hv.const_smul d
    refine ⟨hau.add hdv, (lpNorm_add_le hau (by norm_num)).trans ?_⟩
    rw [lpNorm_const_smul, lpNorm_const_smul]
    exact hBound lpNorm_nonneg lpNorm_nonneg hU hV
  have hValue := hLp hFLp hGLp hFNorm hGNorm
  let h : Test := a • f + d • g
  refine ⟨show ContDiff ℝ 1 (h : Function3) from h.smooth 1, ?_, hValue.1, hValue.2, ?_⟩
  · intro x
    change |a * f x + d * g x| ≤ _
    exact (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul]
      exact hBound (abs_nonneg _) (abs_nonneg _) (hFValue x) (hGValue x))
  · intro i
    change MemLp (partialD (h : Function3) i) 3 volume ∧
      lpNorm (partialD (h : Function3) i) 3 volume ≤ _
    rw [← testD_apply, show testD i h = a • testD i f + d • testD i g by
      simp only [h, map_add, map_smul]]
    change MemLp (a • (testD i f : Function3) + d • (testD i g : Function3)) 3 volume ∧
      lpNorm (a • (testD i f : Function3) + d • (testD i g : Function3)) 3 volume ≤ _
    rw [testD_apply, testD_apply]
    exact hLp (hFGrad i).1 (hGGrad i).1 (hFGrad i).2 (hGGrad i).2

theorem SeedBox.momentumSeed {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ : ℝ} {p : Param} (B : SeedBox e hχ b τ p) :
    let π := fun θ => velocity (energyData c (B.z θ)) sc
    ∃ L > (0:ℝ), (∀ θ ∈ closedBall p B.r, StationMomentumWeight (π θ) L) ∧
      ∀ θ ∈ closedBall p B.r, ∀ φ ∈ closedBall p B.r,
        StationMomentumWeight (π θ - π φ) (L * ‖θ-φ‖) := by
  let K := closedBall p B.r
  let a (θ : Param) := Real.sqrt (θ.1 / (Real.pi * c.G))
  let d (θ : Param) := -θ.2 * a θ
  let coeff (θ : Param) : ℝ × ℝ := (a θ, d θ)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hSmooth (θ : Param) (hθ : θ ∈ K) : ContDiffAt ℝ 1 coeff θ := by
    have hDist := mem_closedBall.mp hθ
    rw [Prod.dist_eq, Real.dist_eq, max_le_iff, abs_le] at hDist
    have hθ₁ : 0 < θ.1 := by linarith only [hDist.1.1, B.positive.2.1]
    have ha : ContDiffAt ℝ 1 a θ :=
      (contDiffAt_fst.div_const _).sqrt (div_pos hθ₁ (mul_pos Real.pi_pos c.gravity)).ne'
    exact ha.prodMk (contDiffAt_snd.neg.mul ha)
  obtain ⟨U, hU⟩ := hK.exists_bound_of_continuousOn
    (fun θ hθ => (hSmooth θ hθ).continuousAt.continuousWithinAt)
  let withDummy (q : Param × ℝ) := coeff q.1
  have hDummy (q : Param × ℝ) (hq : q ∈ K ×ˢ ({0} : Set ℝ)) :
      ContDiffAt ℝ 1 withDummy q :=
    (hSmooth q.1 hq.1).comp q contDiffAt_fst
  obtain ⟨V, hV, hLip⟩ :=
    stationVary_lipschitz hK (convex_closedBall p B.r) isCompact_singleton hDummy
  obtain ⟨C, hC, hPair⟩ := schwartzPairMomentumWeight χ (radialSquared χ)
  have hValue (θ : Param) (hθ : θ ∈ K) :
      velocity (energyData c (B.z θ)) sc =
        a θ • (χ : Function3) + d θ • (radialSquared χ : Function3) := by
    rw [B.label θ (B.covers hθ)]
    have hPi := congrArg Fields.pi (data_energyData c (seedLabel c χ θ))
    change velocity (energyData c (seedLabel c χ θ)) sc =
      ((seedLabel c χ θ).2.2 : Function3) at hPi
    exact hPi
  let M := max U V
  have hM : 0 < M := hV.trans_le (le_max_right _ _)
  refine ⟨C * M, mul_pos hC hM, ?_, ?_⟩
  · intro θ hθ
    change StationMomentumWeight (velocity (energyData c (B.z θ)) sc) (C * M)
    rw [hValue θ hθ]
    have hBound : max |a θ| |d θ| ≤ M :=
      (show ‖coeff θ‖ ≤ U from hU θ hθ).trans (le_max_left _ _)
    exact hPair ((le_max_left _ _).trans hBound) ((le_max_right _ _).trans hBound)
  · intro θ hθ φ hφ
    change StationMomentumWeight
      (velocity (energyData c (B.z θ)) sc - velocity (energyData c (B.z φ)) sc)
      (C * M * ‖θ - φ‖)
    rw [hValue θ hθ, hValue φ hφ, mul_assoc]
    have hSub :
        (a θ • (χ : Function3) + d θ • (radialSquared χ : Function3)) -
          (a φ • (χ : Function3) + d φ • (radialSquared χ : Function3)) =
        (a θ - a φ) • (χ : Function3) + (d θ - d φ) • (radialSquared χ : Function3) := by
      rw [sub_smul, sub_smul]
      abel
    rw [hSub]
    have hDif : max |a θ - a φ| |d θ - d φ| ≤ M * ‖θ - φ‖ := by
      have h := (hLip θ hθ φ hφ 0 rfl).trans
        (mul_le_mul_of_nonneg_right (le_max_right U V) (norm_nonneg _))
      simpa only [withDummy, coeff, Prod.norm_def, Prod.fst_sub, Prod.snd_sub,
        Real.norm_eq_abs] using h
    exact hPair ((le_max_left _ _).trans hDif) ((le_max_right _ _).trans hDif)

end QG.Scalar.Measurements.Stations
