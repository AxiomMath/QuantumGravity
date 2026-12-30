import QG.Geometry.Constraints.GaugeFamily
import QG.Geometry.Constraints.UnitSource

/-! The constant end values are prescribed independently of the
decaying multiplier space. On weighted TT inputs the unit source
has an analytic extension with zero derivative at the origin. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Geometry
open ScalarModel

set_option synthInstance.maxSize 1024
variable {c : Constants} {s : ℕ}

def PreservesGauge (c : Constants) (z : Fields) (p : Potentials) (w : Potentials) : Prop :=
  gaugeBracket c z p (1 + w.u) w.Y = 0

private theorem rate_differentiable {z : Fields} {p : Potentials}
    (hm : ∀ i j, ContDiff ℝ 2 (fun x => z.metric c p x i j))
    (hn : ∀ i j, Differentiable ℝ (normalSpeed c z p i j))
    (u : Unknown s) (i j : Axis) :
    Differentiable ℝ (metricRate c z p (readPotential u).u (readPotential u).Y i j) := by
  obtain ⟨hu, hY⟩ := readPotential_smooth u
  apply ((hu.differentiable (by simp)).fun_mul (hn i j)).fun_add
  refine Differentiable.fun_sum fun k _ => ?_
  have hd (a b : Axis) := (hm a b).differentiable (by simp)
  have hv (a : Axis) := (partialD_smooth (m := 1) (hY k) a).differentiable one_ne_zero
  have hg := (partialD_smooth (m := 1) (hm i j) k).differentiable one_ne_zero
  exact ((((hY k).differentiable (by simp)).fun_mul hg).fun_add
    ((hd k j).fun_mul (hv i))).fun_add ((hd i k).fun_mul (hv j))

namespace SolutionGerm
variable (S : SolutionGerm c s)

def unitSource (Z : FreeData s) : SourceIndex → ℝ :=
  gaugeBracket c (readData Z) (readPotential (S.solve Z)) 1 0

theorem unit_map :
    ∃ U : FreeData s → Sources s, U 0 = 0 ∧ AnalyticAt ℝ U 0 ∧
      HasFDerivAt U (0 : FreeData s →L[ℝ] Sources s) 0 ∧
      ∀ᶠ Z in 𝓝 0, (readData Z).IsTT → ∀ i, sourceEval s i (U Z) = S.unitSource Z i := by
  have hn : WithConstant (s+2) (fun _ : FreeData s => (1 : Function3)) := .const _ _
  have hv (i : Axis) : SobGerm (s+2) 0 false (fun _ : FreeData s => (0 : Vector3) i) := .zero _ _ _
  obtain ⟨R, hr, ha, he, _⟩ := pack_sources
    (S.bounds.gauge_trace c hn hv) (S.bounds.gauge_shift c hn hv)
  let D := fderiv ℝ R 0
  have hD : HasFDerivAt R D 0 := ha.differentiableAt.hasFDerivAt
  have hzero (Z : FreeData s) (hz : (readData Z).IsTT) : D Z = 0 := by
    have ht : Tendsto (fun t : ℝ => t • Z) (𝓝 0) (𝓝 0) :=
      (continuous_id.smul continuous_const).tendsto' _ _ (zero_smul ℝ Z)
    apply source_ext
    intro i
    rw [map_zero]
    have h := (sourceEval s i).hasFDerivAt.comp_hasDerivAt 0 (hasDeriv_line hD Z)
    refine h.unique (HasDerivAt.congr_of_eventuallyEq
      (f := fun t : ℝ => S.unitSource (t • Z) i) ?_ ?_)
    · rcases i with ⟨_ | j, x⟩
      · exact S.trace_unit_first hz x
      · exact S.shift_unit_first hz j x
    · exact (ht.eventually he).mono fun t ht' => ht' i
  refine ⟨fun Z => R Z - D Z, by simp [hr], ha.fun_sub (D.analyticAt _), ?_, ?_⟩
  · simpa only [sub_self] using hD.fun_sub D.hasFDerivAt
  · filter_upwards [he] with Z h hz i
    rw [hzero Z hz, sub_zero]
    exact h i

theorem full_bracket :
    ∀ᶠ Z in 𝓝 0, ∀ u : Unknown s,
      gaugeBracket c (readData Z) (readPotential (S.solve Z))
        (1 + (readPotential u).u) (readPotential u).Y = S.unitSource Z + S.bracket Z u := by
  have hv := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    (S.bounds.speed c i j).differentiable
  filter_upwards [(S.bounds.metric c).smooth₂, hv] with Z hm hs u
  obtain ⟨ha, hb⟩ := gauge_unit_add c (readData Z) (readPotential (S.solve Z))
    (readPotential u).u (readPotential u).Y hs (rate_differentiable hm hs u)
  unfold gaugeBracket
  rw [ha, hb]
  funext i
  rcases i with ⟨_ | j, x⟩ <;> rfl

end SolutionGerm

/-- Data, operator and source all use the same weighted solution. -/
structure GaugeLift (S : SolutionGerm c s) where
  op : FreeData s → Unknown s ≃L[ℝ] Sources s
  unit : FreeData s → Sources s
  op_zero : op 0 = flatBracket c s
  forward : AnalyticAt ℝ (fun Z => (op Z).toContinuousLinearMap) 0
  inverse : AnalyticAt ℝ (fun Z => (op Z).symm.toContinuousLinearMap) 0
  origin : unit 0 = 0
  analytic : AnalyticAt ℝ unit 0
  flat : HasFDerivAt unit (0 : FreeData s →L[ℝ] Sources s) 0
  near : ∃ K : ℝ, 0 < K ∧ ∀ᶠ Z in 𝓝 0,
    ‖(op Z).symm.toContinuousLinearMap‖ ≤ K ∧
    (∀ u i, sourceEval s i (op Z u) = S.bracket Z u i) ∧
    ((readData Z).IsTT → ∀ i, sourceEval s i (unit Z) = S.unitSource Z i)

theorem gauge_lift (S : SolutionGerm c s) : Nonempty (GaugeLift S) := by
  obtain ⟨M, hM, ha, hi, K, hk, he⟩ := S.bracket_inverse
  obtain ⟨U, hU, hu, hd, hf⟩ := S.unit_map
  refine ⟨M, U, hM, ha, hi, hU, hu, hd, K, hk, ?_⟩
  filter_upwards [he, hf] with Z h h'
  exact ⟨h.1, h.2, h'⟩

end QG.Geometry
