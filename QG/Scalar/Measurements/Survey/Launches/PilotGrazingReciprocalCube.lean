import QG.Scalar.Measurements.Survey.Apparatus.PilotLiteralBandInput

/-! A stationary cube and its compact product test at a grazing endpoint. -/

noncomputable section
open Filter MeasureTheory Metric Set WithLp QG.ScalarModel
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory.NativePilotAdmission

set_option autoImplicit false
set_option maxHeartbeats 1300000

/-- The closed normalized cube of side (6/5) containing the test support. -/
def pilotGrazingCubeSupport : Set Space3 := {y | ∀ i : Fin 3, |y i| ≤ 3/5}

private def pilotGrazingCubeBump : ContDiffBump (0 : ℝ) :=
  ⟨11/20,3/5,by norm_num,by norm_num⟩

private theorem pilotGrazingCubeSupport_norm {y : Space3} (hy : y ∈ pilotGrazingCubeSupport) :
    ‖y‖ ≤ 2 := by
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [PiLp.norm_sq_eq_of_L2]
  calc
    _ ≤ ∑ _ : Fin 3, (3/5 : ℝ)^2 := Finset.sum_le_sum fun i _ => by
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hy i) 2
    _ ≤ _ := by norm_num

theorem pilotGrazingCubeSupport_compact : IsCompact pilotGrazingCubeSupport := by
  have hClosed : IsClosed pilotGrazingCubeSupport := by
    rw [show pilotGrazingCubeSupport = (⋂ i : Fin 3, {y : Space3 | |y i| ≤ (3/5 : ℝ)}) by
      ext y
      simp [pilotGrazingCubeSupport]]
    exact isClosed_iInter fun i =>
      isClosed_le (EuclideanSpace.proj i).continuous.abs continuous_const
  exact (isCompact_closedBall (0 : Space3) 2).of_isClosed_subset hClosed fun y hy =>
    mem_closedBall_zero_iff.mpr (pilotGrazingCubeSupport_norm hy)

private theorem pilotGrazingCubeBumpProduct_zero (y : Space3)
    (hy : y ∉ pilotGrazingCubeSupport) : ∏ i : Fin 3, pilotGrazingCubeBump (y i) = 0 := by
  change ¬ (∀ i : Fin 3, |y i| ≤ (3/5 : ℝ)) at hy
  obtain ⟨i,hi⟩ := not_forall.mp hy
  exact Finset.prod_eq_zero (Finset.mem_univ i) (pilotGrazingCubeBump.zero_of_le_dist
    (by simpa [pilotGrazingCubeBump,Real.dist_eq] using (lt_of_not_ge hi).le))

/-- Product of the three coordinate cutoffs with a plateau past the cube faces. -/
def pilotGrazingCubeTest : Test :=
  (HasCompactSupport.intro pilotGrazingCubeSupport_compact pilotGrazingCubeBumpProduct_zero).toSchwartzMap
    (contDiff_prod fun i _ => pilotGrazingCubeBump.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff)

theorem pilotGrazingCubeTest_zero (y : Space3) (hy : y ∉ pilotGrazingCubeSupport) :
    pilotGrazingCubeTest y = 0 :=
  pilotGrazingCubeBumpProduct_zero y hy

/-- Lower coordinate corner of the literal centered reciprocal cube. -/
def pilotGrazingCubeCorner (z : Space3) (d : ℝ) (i : Fin 3) : ℝ := z i - d/2

private theorem pilotGrazingCube_coord {z y : Space3} {d : ℝ}
    (hy : y ∈ grazingOriginalCube (pilotGrazingCubeCorner z d) d) (i : Fin 3) :
    |(y-z) i| ≤ d/2 := by
  have h := (mem_pi.mp hy) i (mem_univ i)
  change z i - d/2 < y i ∧ y i ≤ z i - d/2 + d at h
  change |y i-z i| ≤ d/2
  exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩

private theorem pilotGrazingCube_norm {z y : Space3} {d : ℝ} (hd : 0 < d)
    (hy : y ∈ grazingOriginalCube (pilotGrazingCubeCorner z d) d) : ‖y-z‖ ≤ d := by
  apply (sq_le_sq₀ (norm_nonneg _) hd.le).mp
  rw [PiLp.norm_sq_eq_of_L2]
  calc
    _ ≤ ∑ _ : Fin 3, (d/2)^2 := Finset.sum_le_sum fun i _ => by
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (pilotGrazingCube_coord hy i) 2
    _ ≤ _ := by simp; nlinarith [sq_nonneg d]

/-- The stationary product test is identically one on a neighborhood of
each point in the restricted cube, including the retained faces. -/
theorem pilotGrazingCube_plateau {z : Space3} {d : ℝ} (hd : 0 < d) :
    ∀ᵐ y ∂(volume : Measure Space3).restrict (grazingOriginalCube (pilotGrazingCubeCorner z d) d),
      (fun t => pilotGrazingCubeTest (d⁻¹ • (t-z))) =ᶠ[𝓝 y] (fun _ => 1) := by
  rw [ae_restrict_iff' (grazingOriginalCube_measurable _ _)]
  refine Eventually.of_forall fun y hy => ?_
  have h (i : Fin 3) : ∀ᶠ t : Space3 in 𝓝 y, |(d⁻¹ • (t-z)) i| < 11/20 := by
    have hcont : Continuous (fun t : Space3 => |(d⁻¹ • (t-z) : Space3) i|) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        ((continuous_id.sub (continuous_const (y := z))).const_smul d⁻¹)).abs
    apply hcont.continuousAt.eventually_lt continuousAt_const
    change |d⁻¹*(y-z) i| < 11/20
    rw [abs_mul,abs_of_pos (inv_pos.mpr hd)]
    calc
      _ ≤ d⁻¹*(d/2) := mul_le_mul_of_nonneg_left (pilotGrazingCube_coord hy i) (inv_nonneg.mpr hd.le)
      _ = 1/2 := by field_simp
      _ < _ := by norm_num
  filter_upwards [eventually_all.mpr h] with t ht
  change (∏ i : Fin 3, pilotGrazingCubeBump ((d⁻¹ • (t-z) : Space3) i)) = 1
  apply Finset.prod_eq_one
  intro i _
  exact pilotGrazingCubeBump.one_of_mem_closedBall (by
    simpa [pilotGrazingCubeBump,Metric.mem_closedBall,Real.dist_eq] using (ht i).le)

/-- An admissible fixed radial cutoff for a chart whose radii exceed `lo`. -/
def pilotGrazingAnnulusCutoff (lo : ℝ) (hlo : 0 < lo) : ContDiffBump (0 : Space3) :=
  ⟨lo/4,lo/2,by linarith,by linarith⟩

theorem pilotGrazingAnnulusCutoff_lt {lo : ℝ} (hlo : 0 < lo) :
    (pilotGrazingAnnulusCutoff lo hlo).rOut < lo := by
  change lo/2 < lo
  linarith

/-- A central radial lower bound with (2d) clearance controls the
entire enlarged support. On the cube itself the (d) bound suffices. -/
theorem pilotGrazingCube_annular (χ : ContDiffBump (0 : Space3))
    {z : Space3} {d Z J width : ℝ} (hd : 0 < d) (hwidth : d ≤ J*width)
    (hInner : χ.rOut + 2*d < ‖z‖) (hOuter : ‖z‖+d ≤ Z) :
    (∀ y ∈ grazingDilatedSupport pilotGrazingCubeSupport z d, χ.rOut < ‖y‖) ∧
      (∀ᵐ y ∂(volume : Measure Space3).restrict (grazingOriginalCube (pilotGrazingCubeCorner z d) d),
        y ∈ closedBall 0 Z ∧ ‖y-z‖ ≤ J*width ∧ χ.rOut ≤ ‖y‖) := by
  constructor
  · rintro y ⟨v,hv,rfl⟩
    have h := norm_sub_le (z + d • v) (d • v)
    rw [add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos hd] at h
    linarith [mul_le_mul_of_nonneg_left (pilotGrazingCubeSupport_norm hv) hd.le]
  · rw [ae_restrict_iff' (grazingOriginalCube_measurable _ _)]
    refine Eventually.of_forall fun y hy => ?_
    have h := pilotGrazingCube_norm hd hy
    have hu := norm_add_le (y-z) z
    have hl := norm_sub_le y (y-z)
    rw [sub_add_cancel] at hu
    rw [sub_sub_cancel] at hl
    exact ⟨mem_closedBall_zero_iff.mpr (by linarith),h.trans hwidth,by linarith⟩

end QG.Scalar.Measurements.Stations
