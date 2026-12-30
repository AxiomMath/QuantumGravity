import QG.ScalarModel.MetricRead
import QG.Canonical.RecoverMetric

/-! Volume II · The gradient is sampled from the same projected canonical coordinates as
the metric. Only the metric derivatives require differentiated kernels. -/

noncomputable section
namespace QG.Canonical
open ScalarModel

def scalarGradient (c : Constants) (y : Amp) (a : Aux) (r : Space3) : Form4 :=
  let d := fun i => partialD (position y sc) i r
  let t := (1 + a.2.1 r) * velocity y sc r / Real.sqrt (spatialMetric c y a r).det +
    ∑ i, a.2.2 i r * d i
  Fin.cases t d

theorem scalarGradient_time (c : Constants) (y : Amp) (a : Aux) (r : Space3)
    (hh : (spatialMetric c y a r).PosDef) (hn : 0 < 1 + a.2.1 r) :
    let g := liftMetric c y a r
    scalarGradient c y a r 0 = lapseOf g * velocity y sc r / Real.sqrt (spatialBlock g).det +
      ∑ i, shiftOf g i * partialD (position y sc) i r := by
  simp only [liftMetric, Energy.lapseOf_assemble _ _ _ hh hn,
    Energy.shiftOf_assemble _ _ _ hh, Energy.spatialBlock_assemble]
  rfl

def stressAt (g : Tensor) (d : Form4) :=
  let A := Matrix.of fun i j => d i * d j
  A - (contract g⁻¹ A / 2) • g

theorem stressAt_exact (g : Metric4) (f : Function4) (p : Four) :
    stressAt (g p) (fun i => d4 f i p) = stress g f p := rfl

def sampledComponent (g : Metric4) (f : Function4) (p : Four) (d : Form4) : Reading → ℝ
  | .scalar (i :: _) _ => d i
  | .matter i j => stressAt (g p) d i j
  | r => r.value g f p

end QG.Canonical
