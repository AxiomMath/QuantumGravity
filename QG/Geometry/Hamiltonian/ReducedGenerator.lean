import QG.Geometry.Hamiltonian.LabelDirection
import QG.Geometry.Hamiltonian.GaugePairing

/-! On the graph, the derivative against any Schwartz direction
is given by the local generator tested only against the free data. -/

noncomputable section
open Matrix MeasureTheory
namespace QG.Geometry.Hamiltonian
open ScalarModel

set_option synthInstance.maxSize 1024

variable {c : Constants} {D : CommonReduction c} {z : Label}

private theorem pairing_sub {X d e : Direction} {u : ℝ} {M : Mat3}
    (ht : X.momentum.trace = 0)
    (hd : d.metric = e.metric + u • (1 : Mat3) ∧
      d.momentum = e.momentum + M ∧ d.phi = e.phi ∧ d.pi = e.pi) :
    pairing X d - dot3 X.metric M = pairing X e := by
  have he : dot3 X.momentum (u • (1 : Mat3)) = 0 := by
    rw [dot3_comm, dot3_scale, dot3_comm, trace_pair, ht, mul_zero]
  simp only [pairing, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2, dot3_add_right, he]
  ring

def weightedVector (c : Constants) (Z : FreeData 5) : Space3 → Direction :=
  let p := readPotential ((einsteinGerm c 5).solve Z)
  let m := readPotential ((einsteinGauge c 5).correction Z)
  generator c (readData Z) p (1 + m.u) m.Y

theorem weighted_tangent (D : CommonReduction c) (y : ttData) (hy : ‖y‖ < D.radius) :
    TangentToGauge (weightedVector c y.val) :=
  (gauge_iff ..).mpr (((D.reduced _ hy ((ttData_iff _).mp y.property)).preserves _).mpr rfl)

private theorem deriv_val {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Submodule ℝ E} {a : ℝ → U} {v : U} (ha : HasDerivAt a v 0) :
    HasDerivAt (U.subtypeL ∘ a) v.val 0 :=
  U.subtypeL.hasFDerivAt.comp_hasDerivAt 0 ha

set_option maxHeartbeats 500000 in
/-- Every differentiable curve on the full small weighted TT ball
pairs against the free variation alone. -/
theorem OnGraph.reduced (H : OnGraph D) {a : ℝ → ttData} {v : ttData}
    (hy : ‖a 0‖ < D.radius) (ha : HasDerivAt a v 0) :
    let X := weightedVector c (a 0).val
    let e := freeDirection c (readData v.val)
    Integrable (fun x => pairing (X x) (e x)) ∧ HasDerivAt
      (fun t => (einsteinGerm c 5).energy (a t).val) (∫ x, pairing (X x) (e x)) 0 := by
  intro X e
  let A := ttData.subtypeL ∘ a
  let P := (einsteinGerm c 5).solve ∘ A
  let d := direction c (readData ∘ A) (readPotential ∘ P)
  have hA := deriv_val ha
  have ht : (readData (A 0)).IsTT := (ttData_iff _).mp (a 0).property
  have hb := D.reduced (A 0) hy ht
  obtain ⟨w, hw⟩ : ∃ w, HasDerivAt P w 0 :=
    ⟨_, hb.solution.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hA⟩
  have hY (i : Axis) : EndField ((readPotential w).Y i) := by
    refine ⟨(readPotential_smooth w).2 i, sobValue_falls _ _ (w.2 i), fun j => ?_⟩
    change Falls 7 (partialD (sobValue 7 0 (w.2 i)) j)
    rw [sobValue_deriv]
    exact sobValue_falls _ _ _
  have hg := weighted_tangent D (a 0) hy
  have hm : RegularVelocity X := H.velocity (A 0) hy
  have hs : ∀ x, (X x).metric.IsSymm :=
    velocity_symmetric (symmetric_tt c ht (readPotential (P 0))) _ _
  obtain ⟨hL, hzero⟩ := gauge_longitudinal hm hs hg hY
  have he : (fun x => pairing (X x) (d x) -
      dot3 (X x).metric (longitudinalAt (readPotential w).Y x)) =
      fun x => pairing (X x) (e x) :=
    funext fun x => pairing_sub (hg.1 x) (data_direction c hA hw x)
  have h := H.generates (a 0) hy a rfl ha.differentiableAt
  have hi : Integrable (fun x => pairing (X x) (d x)) := h.1
  rw [← he, integral_sub hi hL, hzero, sub_zero]
  exact ⟨hi.sub hL, h.2⟩

theorem weightedVector_label (D : CommonReduction c) (z : Label) :
    weightedVector c (ttLabel z).val = chartVector D.chart z := by
  unfold weightedVector chartVector
  rw [show readData (ttLabel z).val = fields z from readData_include 5 z]
  rfl

theorem OnGraph.reduced_line (H : OnGraph D) (hz : smallData D.radius z) (v : Label) :
    let X := chartVector D.chart z
    let e := labelDirection c v
    Integrable (fun x => pairing (X x) (e x)) ∧
      HasDerivAt (fun t : ℝ => D.chart.energy (z + t • v)) (∫ x, pairing (X x) (e x)) 0 := by
  let a := fun t : ℝ => ttLabel (z + t • v)
  have h₀ : a 0 = ttLabel z := by simp [a]
  have ha : HasDerivAt a (ttLabel v) 0 := by
    simp only [a, map_add, map_smul]
    exact pair_derivative (ttLabel z) (ttLabel v)
  have hy : ‖a 0‖ < D.radius := by
    rw [h₀]
    exact smallData_include hz
  have h := H.reduced hy ha
  dsimp only at h
  rw [h₀, weightedVector_label D, show readData (ttLabel v).val = fields v from
    readData_include 5 v] at h
  exact h

end QG.Geometry.Hamiltonian
