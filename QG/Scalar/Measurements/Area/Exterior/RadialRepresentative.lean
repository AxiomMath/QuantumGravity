import QG.Scalar.Measurements.Area.Exterior.Projection

/-! Read an infrared-supported white row on the positive half-line, with its actual moments. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel.Null QG.Boson QG.Scalar.Laboratory
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Measurements.Area.Exterior

private theorem radiusEmbedding : MeasurableEmbedding (Subtype.val : Ioi (0 : ℝ) → ℝ) :=
  MeasurableEmbedding.subtype_coe measurableSet_Ioi

/-- A measurable representative supported on positive radii at most `β`.
It agrees with the original radial row whenever that row is infrared-supported. -/
def radialCutRep (β : ℝ) (f : WhiteRadialLp) : ℝ → ℝ :=
  (Iic β).indicator (Function.extend Subtype.val (f : Ioi (0 : ℝ) → ℝ) 0)

theorem radialCutRep_measurable (β : ℝ) (f : WhiteRadialLp) : Measurable (radialCutRep β f) :=
  (radiusEmbedding.measurable_extend (Lp.stronglyMeasurable f).measurable measurable_const).indicator
    measurableSet_Iic

theorem radialCutRep_outside {β p : ℝ} (f : WhiteRadialLp) (hp : β < p) : radialCutRep β f p = 0 := by
  exact indicator_of_notMem (show p ∉ Iic β from not_le_of_gt hp) _

private theorem radialCutRep_subtype (β : ℝ) (f : WhiteRadialLp) (p : Ioi (0 : ℝ)) :
    radialCutRep β f p.val = if p.val ≤ β then f p else 0 := by
  classical
  unfold radialCutRep
  rw [show p.val = Subtype.val p from rfl, indicator]
  rw [radiusEmbedding.injective.extend_apply]
  simp only [mem_Iic]

theorem radialCutRep_ae (β : ℝ) (f : WhiteRadialLp) :
    (fun p : Ioi (0 : ℝ) => radialCutRep β f p.val) =ᵐ[areaRadialMeasure] radialCut β f := by
  filter_upwards [radialCut_ae β f] with p hp
  exact (radialCutRep_subtype β f p).trans hp.symm

theorem radialCutRep_memLp (β : ℝ) (f : WhiteRadialLp) :
    MemLp (radialCutRep β f) 2 (volume.restrict (Ioi (0 : ℝ))) := by
  rw [← map_comap_subtype_coe measurableSet_Ioi]
  apply radiusEmbedding.memLp_map_measure_iff.mpr
  exact (Lp.memLp (radialCut β f)).ae_eq (radialCutRep_ae β f).symm

theorem radialCutRep_integral_eq (β : ℝ) (f : WhiteRadialLp) (a : ℝ → ℝ) :
    (∫ p in Ioi (0 : ℝ), a p * radialCutRep β f p) =
      ∫ p : Ioi (0 : ℝ), a p.val * radialCut β f p ∂areaRadialMeasure := by
  rw [← integral_subtype_comap measurableSet_Ioi (fun p => a p * radialCutRep β f p)]
  apply integral_congr_ae
  filter_upwards [radialCutRep_ae β f] with p hp
  rw [hp]

theorem radialCutRep_norm (β : ℝ) (f : WhiteRadialLp) :
    Real.sqrt (∫ p in Ioi (0 : ℝ), (radialCutRep β f p)^2) = ‖radialCut β f‖ := by
  rw [← integral_subtype_comap measurableSet_Ioi (fun p => (radialCutRep β f p)^2)]
  have h : (∫ p : Ioi (0 : ℝ), radialCutRep β f p.val ^ 2 ∂areaRadialMeasure) =
      ⟪radialCut β f, radialCut β f⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [radialCutRep_ae β f] with p hp
    simp [hp, pow_two]
  rw [h, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Use this representative in the exterior packet theorem. -/
def infraredResidualRep (β : ℝ) (M : ℕ) (q : realFrameSpace) (j : ModeIndex) : ℝ → ℝ :=
  radialCutRep β (whiteRadialEquiv (whiteInfraredResidual β M q) j)

theorem infraredResidualRep_norm (β : ℝ) (M : ℕ) (q : realFrameSpace) (j : ModeIndex) :
    Real.sqrt (∫ p in Ioi (0 : ℝ), (infraredResidualRep β M q j p)^2) =
      ‖whiteRadialEquiv (whiteInfraredResidual β M q) j‖ := by
  rw [infraredResidualRep, radialCutRep_norm, ← whiteInfraredCut_coordinate, whiteInfraredCut_residual]

theorem infraredResidualRep_moment {β : ℝ} {M k : ℕ} {j : ModeIndex}
    (hj : momentRow M j) (hk : k ≤ M) (q : realFrameSpace) :
    (∫ p in Ioi (0 : ℝ), p^k * (Real.sqrt p * infraredResidualRep β M q j p)) = 0 := by
  simp only [infraredResidualRep, ← mul_assoc]
  rw [radialCutRep_integral_eq, ← whiteInfraredCut_coordinate, whiteInfraredCut_residual]
  simp only [mul_assoc]
  exact whiteInfraredResidual_radial_integral hj hk q

end QG.Scalar.Measurements.Area.Exterior
