import QG.Geometry.Hamiltonian.ProductNorm
import QG.Geometry.Hamiltonian.GaugeRegularity

/-! Reduction in the original sum norms. Choose the radius once, before
the smallness parameter, test data, spatial symmetries and mode lists. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Geometry
open ScalarModel

set_option synthInstance.maxSize 1024

/-- Just the four ADM equations, for comparing competitors in the ball. -/
def Fields.AdmEquations (z : Fields) (c : Constants) (p : Potentials) : Prop :=
  ∀ x, SpatialSimilarity.scalarResidual c z p x = 0 ∧
    ∀ i, SpatialSimilarity.momentumResidual c z p x i = 0

structure CommonReduction (c : Constants) extends ReductionBall c where
  included : radius ≤ (einsteinChart c).radius
  small (Z : FreeData 5) : ‖Z‖ < radius → fourSum ((einsteinGerm c 5).solve Z) < ball
  constraints (Z : FreeData 5) : ‖Z‖ < radius → (readData Z).IsTT →
    ∀ w : Unknown 5, ‖w‖ < ball →
      ((readData Z).Constraints c (readPotential w) ↔ (readData Z).AdmEquations c (readPotential w))

theorem common_reduction (c : Constants) : Nonempty (CommonReduction c) := by
  obtain ⟨D⟩ := reduction_ball c
  obtain ⟨δ, hδ, hm⟩ := Metric.eventually_nhds_iff.mp ((ambient_bounds 5).metric_small c)
  let ρ := min D.ball δ
  have hρ : 0 < ρ := lt_min D.positive.2.1 hδ
  let S := einsteinGerm c 5
  have hc : ContinuousAt (fun Z => 4 * orderCount 8 * ‖S.solve Z‖) 0 :=
    continuousAt_const.mul S.analytic.continuousAt.norm
  have h₀ : 4 * orderCount 8 * ‖S.solve 0‖ < ρ := by
    rw [S.origin, norm_zero, mul_zero]
    exact hρ
  obtain ⟨τ, hτ, h⟩ := Metric.eventually_nhds_iff.mp (hc.tendsto.eventually_lt_const h₀)
  let r := min (min D.radius δ) (min τ (einsteinChart c).radius)
  have hr : 0 < r := lt_min (lt_min D.positive.1 hδ) (lt_min hτ (einsteinChart c).radii.1)
  have hr' : (r ≤ D.radius ∧ r ≤ δ) ∧ r ≤ τ ∧ r ≤ (einsteinChart c).radius :=
    ⟨le_min_iff.mp (min_le_left _ _), le_min_iff.mp (min_le_right _ _)⟩
  have hs (Z : FreeData 5) (hz : ‖Z‖ < r) : fourSum (S.solve Z) < ρ :=
    (fourSum_le _).trans_lt (h (y := Z) (by rw [dist_zero_right]; exact hz.trans_le hr'.2.1))
  refine ⟨⟨⟨r, ρ, D.bound, ⟨hr, hρ, D.positive.2.2⟩, ?_⟩, hr'.2.2, hs, ?_⟩⟩
  · intro Z hz ht
    have H := D.reduced Z (hz.trans_le hr'.1.1) ht
    exact { H with
      small := (norm_le_fourSum _).trans_lt (hs Z hz)
      unique := fun w hw => H.unique w (hw.trans_le (min_le_left _ _)) }
  · intro Z hz ht w hw
    have hd : dist (Z, w) 0 < δ := by
      rw [dist_zero_right, Prod.norm_def]
      exact max_lt (hz.trans_le hr'.1.2) (hw.trans_le (min_le_right _ _))
    exact ⟨fun hc x => (hc x).2, fun he x =>
      ⟨hm hd x (ht.1.metric_symm c (readPotential w) x), he x⟩⟩

structure SumEstimates (c : Constants) (solve gauge : FreeData 5 → Unknown 5)
    (op : FreeData 5 → Unknown 5 ≃L[ℝ] Sources 5) (ρ K ε : ℝ) (Z : FreeData 5) : Prop where
  small : fourSum (solve Z) < ρ
  unique (u : Unknown 5) : fourSum u < ρ → (readData Z).AdmEquations c (readPotential u) →
    u = solve Z
  potential : fourSum (solve Z) ≤ K * ε^2
  multiplier : fourSum (gauge Z) ≤ K * ε^2
  inverse (v : Sources 5) : fourSum ((op Z).symm v) ≤ K * fourSum v
  relative : |adm c (readPotential (solve Z)) - (readData Z).freeEnergy| ≤
    K * ε * (readData Z).freeEnergy

namespace CommonReduction

variable {c : Constants} (D : CommonReduction c) {Z : FreeData 5} {ε : ℝ}

def constant : ℝ := (1 + 4 * orderCount 8) * D.bound

theorem bound_le : D.bound ≤ D.constant :=
  le_mul_of_one_le_left D.positive.2.2.le
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) (orderCount_nonneg 8)))

theorem positive_constant : 0 < D.constant := D.positive.2.2.trans_le D.bound_le

theorem estimates (hε : ε ≤ D.radius) (hz : dataSum Z < ε) (ht : (readData Z).IsTT) :
    SumEstimates c (einsteinGerm c 5).solve (einsteinGauge c 5).correction
      (einsteinGauge c 5).op D.ball D.constant ε Z := by
  have hn := (norm_le_dataSum Z).trans_lt hz
  have hr := hn.trans_le hε
  have H := D.reduced Z hr ht
  have hK : 0 ≤ D.bound := D.positive.2.2.le
  have hA : 0 ≤ 4 * orderCount 8 := mul_nonneg (by norm_num) (orderCount_nonneg _)
  have hAK : 4 * orderCount 8 * D.bound ≤ D.constant :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hK
  have hquad (u : Unknown 5) (hu : ‖u‖ ≤ D.bound * ‖Z‖^2) : fourSum u ≤ D.constant * ε^2 := by
    refine (fourSum_le u).trans ((mul_le_mul_of_nonneg_left hu hA).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul hAK (pow_le_pow_left₀ (norm_nonneg _) hn.le _) (sq_nonneg _)
      D.positive_constant.le
  refine ⟨D.small Z hr, ?_,
    hquad _ H.potential_estimate, hquad _ H.multiplier_estimate, ?_, ?_⟩
  · intro u hu he
    have hw := (norm_le_fourSum u).trans_lt hu
    exact H.unique u hw ((D.constraints Z hr ht u hw).mpr he)
  · intro v
    let L := ((einsteinGauge c 5).op Z).symm.toContinuousLinearMap
    have hop : ‖L‖ ≤ D.bound := H.operator_bound
    have hl : ‖L v‖ ≤ D.bound * ‖v‖ :=
      (L.le_opNorm v).trans (mul_le_mul_of_nonneg_right hop (norm_nonneg v))
    refine (fourSum_le (L v)).trans ((mul_le_mul_of_nonneg_left hl hA).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul hAK (norm_le_fourSum v) (norm_nonneg _) D.positive_constant.le
  · exact H.relative.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul D.bound_le hn.le (norm_nonneg _) D.positive_constant.le)
      (weighted_free_nonneg Z))

end CommonReduction

/-- At each fixed G the maps and bounds can be chosen before ℏ.
The same radius controls the full sum and maximum norm conclusions. -/
theorem sum_reduction_fixed_gravity (g : ℝ) (hg : 0 < g) :
    ∃ (S M : FreeData 5 → Unknown 5) (A : FreeData 5 → Unknown 5 ≃L[ℝ] Sources 5)
      (r ρ B K : ℝ), 0 < r ∧ 0 < ρ ∧ 0 < B ∧ 0 < K ∧ S 0 = 0 ∧ M 0 = 0 ∧
        HasFDerivAt S (0 : FreeData 5 →L[ℝ] Unknown 5) 0 ∧
        HasFDerivAt M (0 : FreeData 5 →L[ℝ] Unknown 5) 0 ∧
        ∀ (t : ℝ) (ht : 0 < t) (ε : ℝ), ε ≤ r → ∀ Z, dataSum Z < ε → (readData Z).IsTT →
          ReducedAt ⟨g, t, hg, ht⟩ S M A ρ B Z ∧ SumEstimates ⟨g, t, hg, ht⟩ S M A ρ K ε Z := by
  let c : Constants := ⟨g, 1, hg, one_pos⟩
  let S := einsteinGerm c 5
  let M := einsteinGauge c 5
  obtain ⟨D⟩ := common_reduction c
  refine ⟨S.solve, M.correction, M.op, D.radius, D.ball, D.bound, D.constant,
    D.positive.1, D.positive.2.1, D.positive.2.2, D.positive_constant,
    S.origin, M.correction_zero, S.flat, M.correction_flat,
    fun _ _ ε hε Z hz ht => ⟨?_, ?_⟩⟩
  · cases D.reduced Z (((norm_le_dataSum Z).trans_lt hz).trans_le hε) ht
    constructor <;> assumption
  · cases D.estimates hε hz ht
    constructor <;> assumption

end QG.Geometry
