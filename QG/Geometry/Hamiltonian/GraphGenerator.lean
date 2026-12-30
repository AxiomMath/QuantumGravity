import QG.Geometry.Hamiltonian.Velocity
import QG.Geometry.Hamiltonian.UnitMultiplier
import QG.Geometry.Hamiltonian.CommonChart
import QG.Geometry.Hamiltonian.TTClosed
import QG.Geometry.Hamiltonian.FirstAction

/-! The derivative of the reduced energy on the whole small weighted
TT ball, via the very same multipliers that solve the bracket. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Geometry
open ScalarModel

set_option synthInstance.maxSize 1024

def ttData : Submodule ℝ (FreeData 5) :=
  (LinearMap.range (includeLabel 5).toLinearMap).topologicalClosure

theorem ttData_iff (Z : FreeData 5) : Z ∈ ttData ↔ (readData Z).IsTT := by
  change Z ∈ closure (Set.range (includeLabel 5)) ↔ _
  rw [tt_data_closure]
  rfl

def ttLabel : Label →L[ℝ] ttData :=
  (includeLabel 5).codRestrict ttData fun z =>
    Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ z)

namespace Hamiltonian

variable {c : Constants} {Z : FreeData 5}

theorem potential_eq (D : CommonReduction c) (hz : ‖Z‖ < D.radius)
    (ht : (readData Z).IsTT) (m : Potentials) :
    potential c (readData Z) (readPotential ((einsteinGerm c 5).solve Z)) m =
      (einsteinGerm c 5).energy Z := by
  let p := readPotential ((einsteinGerm c 5).solve Z)
  let z := readData Z
  have h := D.reduced Z hz ht
  have he (x : Space3) : z.hamiltonianDensity c p m x =
      z.kinetic c p x - curvatureRemainder (z.metric c p) x / c.gamma := by
    have hx : SpatialSimilarity.scalarResidual c z p x = 0 ∧
        ∀ i, SpatialSimilarity.momentumResidual c z p x i = 0 := (h.constraints x).2
    simp only [Fields.hamiltonianDensity, hx.1, hx.2, mul_zero, add_zero, Finset.sum_const_zero]
  unfold potential
  rw [funext he]
  exact h.volume.2.symm

structure OnGraph (D : CommonReduction c) : Prop where
  fixed (y : ttData) : ‖y‖ < D.radius → ∀ u : Unknown 5,
    let z := fun w : ttData => readData w.val
    let p := fun w : ttData => readPotential ((einsteinGerm c 5).solve w.val)
    LocalAt c z p (readPotential u) y ∧
      Generates c z p (readPotential u) (fun w => (einsteinGerm c 5).energy w.val) y
  velocity (Z : FreeData 5) : ‖Z‖ < D.radius →
    let p := readPotential ((einsteinGerm c 5).solve Z)
    let m := readPotential ((einsteinGauge c 5).correction Z)
    RegularVelocity (generator c (readData Z) p (1 + m.u) m.Y)
  comparison (y : ttData) : ‖y‖ < D.radius →
    ∀ᶠ w in 𝓝 ((einsteinGerm c 5).solve y.val, (einsteinGauge c 5).correction y.val),
      FirstAgreement c (readData y.val) (readPotential w.1) (readPotential w.2)

private theorem solved_variation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : CommonReduction c) (L : E →L[ℝ] FreeData 5)
    (ht : ∀ y, (readData (L y)).IsTT) :
    ∀ᶠ y in 𝓝 (0 : E), ∀ u : Unknown 5,
      let z := readData ∘ L
      let p := readPotential ∘ ((einsteinGerm c 5).solve ∘ L)
      LocalAt c z p (readPotential u) y ∧
        Generates c z p (readPotential u) (fun w => (einsteinGerm c 5).energy (L w)) y := by
  let S := einsteinGerm c 5
  have hf := all_multipliers (E := E) (s := 5) (c := c)
    (Z := L) (P := S.solve ∘ L)
    (map_zero L) (by rw [Function.comp_apply, map_zero, S.origin])
    (L.analyticAt _) (S.analytic.comp_of_eq (L.analyticAt _) (map_zero L))
    (.of_forall fun y => symmetric_tt c (ht y) (readPotential (S.solve (L y))))
  have hr : ∀ᶠ w in 𝓝 (0 : E), ‖L w‖ < D.radius :=
    L.continuous.continuousAt.norm.tendsto.eventually_lt_const
      (by rw [map_zero, norm_zero]; exact D.positive.1)
  filter_upwards [hf, hr.eventually_nhds] with y he hy u
  refine ⟨(he u).1, Generates.congr (he u).2.variation ?_⟩
  exact hy.mono fun w hw => potential_eq D (Z := L w) hw (ht w) (readPotential u)

private theorem solved_comparison {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : Constants) (L : E →L[ℝ] FreeData 5)
    (ht : ∀ y, (readData (L y)).IsTT) :
    ∀ᶠ y in 𝓝 0,
      ∀ᶠ w in 𝓝 ((einsteinGerm c 5).solve (L y), (einsteinGauge c 5).correction (L y)),
        FirstAgreement c (readData (L y)) (readPotential w.1) (readPotential w.2) := by
  let Z := L ∘L ContinuousLinearMap.fst ℝ E (Unknown 5 × Unknown 5)
  have h := first_agreement (c := c) (Z := Z) (P := fun y => y.2.1) (M := fun y => y.2.2)
    (map_zero Z) rfl rfl (Z.analyticAt _) (analyticAt_fst.comp analyticAt_snd)
    (analyticAt_snd.comp analyticAt_snd)
    (.of_forall fun y => symmetric_tt c (ht y.1) (readPotential y.2.1))
  let S := einsteinGerm c 5
  let G := einsteinGauge c 5
  let f := fun y => (y, S.solve (L y), G.correction (L y))
  have hf : Tendsto f (𝓝 0) (𝓝 0) := by
    have hl : Tendsto L (𝓝 0) (𝓝 0) := L.continuous.tendsto' _ _ (map_zero L)
    have hs := S.analytic.continuousAt.tendsto.comp hl
    have hg := G.correction_analytic.continuousAt.tendsto.comp hl
    rw [S.origin] at hs
    rw [G.correction_zero] at hg
    exact tendsto_id.prodMk_nhds (hs.prodMk_nhds hg)
  filter_upwards [hf.eventually h.2.2.eventually_nhds] with y hy
  have hu : Tendsto (fun w : Unknown 5 × Unknown 5 => (y,w)) (𝓝 (f y).2) (𝓝 (f y)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact hu.eventually hy

/-- One radius controls both the function-space estimates and the first
variations, before any choice of directions. -/
theorem reduction (c : Constants) : ∃ D : CommonReduction c, OnGraph D := by
  obtain ⟨D⟩ := common_reduction c
  have ht (y : ttData) : (readData y.val).IsTT := (ttData_iff _).mp y.property
  have h := solved_variation (E := ↥ttData) D ttData.subtypeL ht
  have hc := solved_comparison (E := ↥ttData) c ttData.subtypeL ht
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp (h.and hc)
  obtain ⟨ε, hε, hv⟩ := Metric.eventually_nhds_iff.mp (regular_velocity c)
  let r := min D.radius (min δ ε)
  have hr : r ≤ D.radius := min_le_left _ _
  let D' : CommonReduction c :=
    { D with
      radius := r
      positive := ⟨lt_min D.positive.1 (lt_min hδ hε), D.positive.2⟩
      included := hr.trans D.included
      small := fun Z hz => D.small Z (hz.trans_le hr)
      constraints := fun Z hz => D.constraints Z (hz.trans_le hr)
      reduced := fun Z hz => D.reduced Z (hz.trans_le hr) }
  have hδy (y : ttData) (hy : ‖y‖ < D'.radius) : dist y 0 < δ := by
    exact (dist_zero_right y.val).trans_lt (lt_min_iff.mp (lt_min_iff.mp hy).2).1
  refine ⟨D', fun y hy => (hd (hδy y hy)).1, fun Z hz => ?_, fun y hy => (hd (hδy y hy)).2⟩
  have hz' : ‖Z‖ < min δ ε := (lt_min_iff.mp hz).2
  exact hv (y := Z) ((dist_zero_right Z).trans_lt (lt_min_iff.mp hz').2)

theorem OnGraph.generates {D : CommonReduction c} (H : OnGraph D)
    (y : ttData) (hy : ‖y‖ < D.radius) :
    Generates c (fun w : ttData => readData w.val)
      (fun w => readPotential ((einsteinGerm c 5).solve w.val))
      (readPotential ((einsteinGauge c 5).correction y.val))
      (fun w => (einsteinGerm c 5).energy w.val) y :=
  (H.fixed y hy _).2

def TangentToGauge (X : Space3 → Direction) : Prop :=
  (∀ x, (X x).momentum.trace = 0) ∧
    ∀ i x, (∑ j, partialD (fun y => traceFree (X y).metric i j) j x) = 0

theorem bracket_zero (z : Fields) (p : Potentials) (n : Function3) (V : Vector3) :
    TangentToGauge (generator c z p n V) ↔ gaugeBracket c z p n V = 0 := by
  simp only [TangentToGauge, momentum_trace, metric_div]
  constructor
  · rintro ⟨h, hv⟩
    funext a
    rcases a with ⟨_ | i, x⟩
    · exact h x
    · exact hv i x
  · exact fun h => ⟨fun x => congrFun h (none, x), fun i x => congrFun h (some i, x)⟩

theorem gauge_iff (z : Fields) (p m : Potentials) :
    TangentToGauge (generator c z p (1 + m.u) m.Y) ↔ PreservesGauge c z p m :=
  bracket_zero z p (1 + m.u) m.Y

theorem gauge_kernel (D : CommonReduction c) (hz : ‖Z‖ < D.radius)
    (ht : (readData Z).IsTT) (m : Unknown 5) :
    TangentToGauge (generator c (readData Z) (readPotential ((einsteinGerm c 5).solve Z))
      (readPotential m).u (readPotential m).Y) ↔ m = 0 := by
  let M := (einsteinGauge c 5).op Z
  have h (i : SourceIndex) := (D.reduced Z hz ht).bracket m i
  rw [bracket_zero]
  constructor
  · intro he
    apply M.injective
    rw [map_zero]
    exact source_ext fun i => (h i).trans ((congrFun he i).trans (map_zero (sourceEval 5 i)).symm)
  · intro he
    funext i
    rw [← h i, he, map_zero, map_zero]
    rfl

theorem gauge_unique (D : CommonReduction c) (hz : dataSum Z < D.radius)
    (ht : (readData Z).IsTT) (m : Unknown 5) :
    TangentToGauge (generator c (readData Z) (readPotential ((einsteinGerm c 5).solve Z))
      (1 + (readPotential m).u) (readPotential m).Y) ↔
    m = (einsteinGauge c 5).correction Z :=
  (gauge_iff ..).trans ((D.reduced _ ((norm_le_dataSum _).trans_lt hz) ht).preserves m)

end Hamiltonian
end QG.Geometry
