import QG.Scalar.Laboratory.InstalledNewton

/-! The opening energy graph and terminal phase inputs for the Newton calibration. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel

variable {c : Constants} {x : Realized c}

/-- Displacement tests on the installed field. The radius is fixed for each base label and
direction before the error tolerance and large-scale limit. -/
def NewtonKicks (w : Field x) (e : QG.Canonical.Background x) : Prop :=
  ∀ z : Label, smallData x.Q.cutoff.chart.radius z →
    xNorm 6 (energyData c z) < e.small →
    ∀ a : Label, ∃ d > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ u ∈ Set.Icc (-d) d,
        let v := z + u • a
        rms x.D.energy (launch w v L) (L * x.Q.cutoff.chart.energy v) (L * ε)

end QG.Scalar.Laboratory
