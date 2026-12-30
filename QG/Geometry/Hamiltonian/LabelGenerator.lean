import QG.Geometry.Hamiltonian.GraphGenerator
import QG.Geometry.Hamiltonian.CubicAdjoint

/-! On Schwartz labels and on every resolution we differentiate the
actual chart energy. The curve needs only the weighted derivative. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Geometry.Hamiltonian
open ScalarModel

set_option synthInstance.maxSize 1024

variable {c : Constants} {D : CommonReduction c} {z : Label}

def chartVector (C : Chart c) (z : Label) : Space3 → Direction :=
  generator c (fields z) (C.solve z) (1 + (multipliers c z).u) (multipliers c z).Y

theorem tangent (D : CommonReduction c) (hz : smallData D.radius z) :
    TangentToGauge (chartVector D.chart z) :=
  (gauge_iff ..).mpr (((D.gauge hz).2.2 _).mpr rfl)

set_option maxHeartbeats 450000 in
theorem OnGraph.chart_deriv (H : OnGraph D) (a : ℝ → Label)
    (hz : smallData D.radius (a 0)) (ha : DifferentiableAt ℝ (ttLabel ∘ a) 0) :
    let X := chartVector D.chart (a 0)
    let d := direction c (fields ∘ a) (D.chart.solve ∘ a)
    Integrable (fun x => pairing (X x) (d x)) ∧
      HasDerivAt (D.chart.energy ∘ a) (∫ x, pairing (X x) (d x)) 0 := by
  have hn : ‖ttLabel (a 0)‖ < D.radius := smallData_include hz
  have he (z : Label) : readData (ttLabel z).val = fields z := readData_include 5 z
  have hf : (fun w : ttData => readData w.val) ∘ (ttLabel ∘ a) = fields ∘ a :=
    funext fun t => he (a t)
  intro X d
  have hX : X = generator c (readData (ttLabel (a 0)).val)
      (D.chart.solve (a 0)) (1+(multipliers c (a 0)).u) (multipliers c (a 0)).Y := by
    rw [he]
    rfl
  have hd : d = direction c ((fun w : ttData => readData w.val) ∘ (ttLabel ∘ a))
      (D.chart.solve ∘ a) := by
    rw [hf]
  rw [hX, hd]
  exact H.generates (ttLabel (a 0)) hn (ttLabel ∘ a) rfl ha

theorem OnGraph.chart_line (H : OnGraph D) (hz : smallData D.radius z) (v : Label) :
    let a := fun t : ℝ => z + t • v
    let X := chartVector D.chart z
    let d := direction c (fields ∘ a) (D.chart.solve ∘ a)
    Integrable (fun x => pairing (X x) (d x)) ∧
      HasDerivAt (fun t => D.chart.energy (a t)) (∫ x, pairing (X x) (d x)) 0 := by
  let a := fun t : ℝ => z + t • v
  have hz' : a 0 = z := by simp [a]
  have h : DifferentiableAt ℝ (ttLabel ∘ a) 0 := by
    have he : ttLabel ∘ a = fun t : ℝ => ttLabel z + t • ttLabel v := by
      funext t
      simp only [Function.comp_apply, a, map_add, map_smul]
    rw [he]
    exact (pair_derivative (ttLabel z) (ttLabel v)).differentiableAt
  have he := H.chart_deriv a (by rw [hz']; exact hz) h
  dsimp only at he
  rw [hz'] at he
  exact he

end QG.Geometry.Hamiltonian
