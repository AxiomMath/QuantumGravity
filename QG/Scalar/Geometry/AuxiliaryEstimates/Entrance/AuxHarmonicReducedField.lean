import QG.ScalarModel.LabGeometry
import QG.Scalar.Geometry.Spacetime.HarmonicEinstein

/-! Exact defects of the reduced field equations on the signed slab. -/

noncomputable section
open Filter Matrix QG.ScalarModel
open scoped Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.Gauge

/-- The principal wave system, before requiring propagation of harmonic gauge. -/
def ReducedEinsteinScalar (c : Constants) (g : Metric4) (φ : Function4) (p : Four) : Prop :=
  (∀ i j, metricWaveTerm g i j p =
    2 * harmonicRicciRemainder (g p)⁻¹ (fun k => matrixD g k p) i j -
    c.gamma * (d4 φ i p * d4 φ j p)) ∧
  ∑ a, ∑ b, (g p)⁻¹ a b * d4 (d4 φ b) a p = 0

/-- For a reduced solution the physical Ricci defect is exactly the
symmetrized derivative of the covariant harmonic source. The scalar
defect is its contraction with the scalar gradient in raised form. -/
theorem ReducedEinsteinScalar.defects {c : Constants} {g : Metric4} {φ : Function4} {p : Four}
    (h : ReducedEinsteinScalar c g φ p) (hg : ContDiffAt ℝ 2 g p)
    (hn : IsUnit (g p).det) (hs : ∀ᶠ q in 𝓝 p, (g q).IsSymm) :
    (∀ i j, ADM.ricciResidual c g φ p i j =
      (d4 (harmonicSource g j) i p + d4 (harmonicSource g i) j p) / 2) ∧
    box g φ p = -(∑ k, contractedConnection g k p * d4 φ k p) := by
  constructor
  · intro i j
    simp only [ADM.ricciResidual, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      ADM.scalarDyad, Matrix.of_apply]
    rw [ricci_harmonic_reduction hg hn hs, h.1 i j]
    ring
  · unfold box
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [h.2, zero_sub]
    congr 1
    let T (a b k : Index) := (g p)⁻¹ a b * (connection g p k a b * d4 φ k p)
    calc
      _ = ∑ a, ∑ b, ∑ k, T a b k := by simp only [T, Finset.mul_sum]
      _ = ∑ a, ∑ k, ∑ b, T a b k :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k, ∑ a, ∑ b, T a b k := Finset.sum_comm
      _ = _ := by simp only [T, contractedConnection, Finset.sum_mul, mul_assoc]

/-- Once harmonic gauge holds locally, the reduced system gives the
canonical equations on the same spacetime fields. -/
theorem ReducedEinsteinScalar.fieldEq {c : Constants} {g : Metric4} {φ : Function4} {p : Four}
    (h : ReducedEinsteinScalar c g φ p) (hg : ContDiffAt ℝ 2 g p)
    (hn : ∀ᶠ q in 𝓝 p, IsUnit (g q).det) (hs : ∀ᶠ q in 𝓝 p, (g q).IsSymm) (hΓ : ∀ᶠ q in 𝓝 p, waveGauge g q) :
    fieldEq c g φ p = 0 := by
  have hΓ' : ∀ᶠ q in 𝓝 p, ∀ i, contractedConnection g i q = 0 := hΓ
  obtain ⟨hR, hφ⟩ := h.defects hg hn.self_of_nhds hs
  apply ADM.fieldEq_of_ricciResidual
  · ext i j
    have hSource (a : Index) : harmonicSource g a =ᶠ[𝓝 p] 0 := by
      filter_upwards [hn, hs.eventually_nhds, hΓ'] with q hq hsym hΓq
      rw [harmonicSource_eq_lowered hq hsym]
      simp [hΓq]
    have hd (a b : Index) : d4 (harmonicSource g a) b p = 0 := by
      simp [d4, (hSource a).fderiv_eq]
    simp [hR, hd]
  · rw [hφ]
    simp [hΓ'.self_of_nhds]

end QG.Scalar.Geometry.Gauge
