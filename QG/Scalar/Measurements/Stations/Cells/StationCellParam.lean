import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Change of coordinates from the station parameters to the cell parameters. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Convert strength, shape, centre and width to the parameters of the cell profiles. -/
def stationCellParam (G b : ℝ) (p : (ℝ × ℝ) × ℝ × ℝ) : (ℝ × ℝ × ℝ × ℝ) × ℝ :=
  ((p.2.1, p.1.2, b, Real.sqrt (p.1.1 / (Real.pi * G))), p.2.2)

/-- A closed product box about the prescribed parameters maps into `V`, with the coordinate
change smooth at every point of the box. -/
theorem stationCellParam_box {G b y a η : ℝ} (hG : 0 < G) (hη : 0 < η)
    {V : Set ((ℝ × ℝ × ℝ × ℝ) × ℝ)} (hV : IsOpen V) (hv : ((y, a, b, η), 0) ∈ V) :
    ∃ d > (0 : ℝ), ∀ θ ∈ Metric.closedBall (Real.pi * G * η ^ 2, a) d,
      ∀ z ∈ Set.Icc (y - d) (y + d), ∀ t ∈ Set.Icc (-d) d,
        stationCellParam G b (θ, z, t) ∈ V ∧ ContDiffAt ℝ ∞ (stationCellParam G b) (θ, z, t) := by
  let center : (ℝ × ℝ) × ℝ × ℝ := ((Real.pi * G * η ^ 2, a), y, 0)
  let W : Set ((ℝ × ℝ) × ℝ × ℝ) := stationCellParam G b ⁻¹' V ∩ {p | 0 < p.1.1}
  have hDenom : 0 < Real.pi * G := mul_pos Real.pi_pos hG
  have hContinuous : Continuous (stationCellParam G b) := by
    unfold stationCellParam
    fun_prop
  have hW : IsOpen W :=
    (hV.preimage hContinuous).inter (isOpen_lt continuous_const continuous_fst.fst)
  have hCenter : center ∈ W := by
    refine ⟨?_, mul_pos hDenom (pow_pos hη _)⟩
    change ((y, a, b, Real.sqrt ((Real.pi * G * η ^ 2) / (Real.pi * G))), 0) ∈ V
    rwa [mul_div_cancel_left₀ _ hDenom.ne', Real.sqrt_sq hη.le]
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hCenter)
  let d := r / 2
  have hd : 0 < d := half_pos hr
  have hClosed : Metric.closedBall center d ⊆ W :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hBall
  refine ⟨d, hd, ?_⟩
  intro θ hθ z hz t ht
  have hzBall : z ∈ Metric.closedBall y d := Real.closedBall_eq_Icc.symm ▸ hz
  have htBall : t ∈ Metric.closedBall (0 : ℝ) d := by
    simpa only [Real.closedBall_eq_Icc, zero_sub, zero_add] using ht
  have hpBall : (θ, z, t) ∈ Metric.closedBall center d := by
    dsimp only [center]
    rw [← closedBall_prod_same, ← closedBall_prod_same y (0 : ℝ)]
    exact ⟨hθ, hzBall, htBall⟩
  have hp := hClosed hpBall
  refine ⟨hp.1, ?_⟩
  have hRoot : ContDiffAt ℝ ∞
      (fun p : (ℝ × ℝ) × ℝ × ℝ => Real.sqrt (p.1.1 / (Real.pi * G))) (θ, z, t) :=
    (contDiffAt_fst.fst.div_const _).sqrt (div_pos hp.2 hDenom).ne'
  exact (contDiffAt_snd.fst.prodMk (contDiffAt_fst.snd.prodMk
    (contDiffAt_const.prodMk hRoot))).prodMk contDiffAt_snd.snd

end QG.Scalar.Measurements.Stations
