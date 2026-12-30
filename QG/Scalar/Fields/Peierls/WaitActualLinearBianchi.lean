import QG.Scalar.Fields.Peierls.WaitAffineRegularity
import QG.Scalar.Geometry.Spacetime.HarmonicEinstein

/-! The linearized contracted Ward identity on the actual regular wait. -/

noncomputable section

open Matrix Set
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel
open QG.Scalar.Geometry.Gauge (ricci_eq_scalarDyad_of_fieldEq)

theorem wait_linearized_bianchi {c : Constants} {x : Realized c} (e : Canonical.Background x)
    {d : History} {i : ℕ} (hd : Canonical.Regular e d) (hi : i < d.length)
    {m : Metric4} {ψ : Function4}
    (hm : ∀ a b, ContDiffOn ℝ ∞ (fun q => m q a b) (interior d i ×ˢ univ))
    (hms : ∀ q ∈ interior d i ×ˢ (univ : Set Space3), (m q).IsSymm)
    (hψ : ContDiffOn ℝ ∞ ψ (interior d i ×ˢ univ))
    {p : Four} (hp : p.1 ∈ interior d i) (k : Index) :
    let g := Canonical.waitMetric e d i
    let φ := Canonical.waitScalar e d i
    let T : Metric4 := fun q => Matrix.of (metricScalarRicciVariation c.gamma g m φ ψ q)
    (∑ b, ∑ j, (g p)⁻¹ b j * (covariantTensorDerivative g T j b k p -
      covariantTensorDerivative g T k b j p / 2)) =
      -c.gamma / 2 * scalarWaveVariation g m φ ψ p * d4 φ k p := by
  intro g φ T
  let S := interior d i ×ˢ (univ : Set Space3)
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_univ
  have hpS : p ∈ S := ⟨hp, mem_univ _⟩
  obtain ⟨_, _, hreg⟩ := actualWait_metric_regularity (e := e) hd hi
  have hs (q : Four) (hq : q ∈ S) : (g q).IsSymm := (hreg q hq.1).1
  have hu (q : Four) (hq : q ∈ S) : IsUnit (g q).det :=
    isUnit_iff_ne_zero.mpr (hreg q hq.1).2.ne
  have hfield (q : Four) (hq : q ∈ S) :=
    ricci_eq_scalarDyad_of_fieldEq (hu q hq) (hs q hq) (wait_fieldEq_interior e hd hi hq.1)
  have hbase (q : Four) (hq : q ∈ S) : ricciScalarDefect c.gamma g φ q = 0 := by
    ext a b
    have he := congrArg (fun M : Tensor => M a b) (hfield q hq).1
    simp only [ricciScalarDefect, Matrix.of_apply, Matrix.zero_apply]
    exact sub_eq_zero.mpr he
  exact linearized_bianchi_of_open_metric hS
    (fun a b => waitWaveCoefficient_smooth e hd hi (.metric a b)) hm hs hms hu
    (waitWaveCoefficient_smooth e hd hi .scalar) hψ hpS c.gamma hbase (hfield p hpS).2 k

end QG.Scalar.Fields
