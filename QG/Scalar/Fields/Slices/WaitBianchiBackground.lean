import QG.Scalar.Fields.Slices.WaitBianchi
import QG.Scalar.Fields.Peierls.WaitWaveCoefficients
import QG.Scalar.Geometry.Spacetime.FrameCurvature
import QG.Scalar.Geometry.Spacetime.ScalarDivergence
import QG.Scalar.Fields.Slices.WaitSourceWard

/-! Contracted curvature identities on the actual regular spacetime wait. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel
open QG.Scalar.Geometry.ADM (connection_local contDiffAt_metric_iff curvature_metric_skew)
open QG.Scalar.Geometry.Gauge (curvature curvature_apply d4_sum gamma gamma_apply
  matrixD matrixD_apply)

/-- The regularity and compatibility identities for the connection and curvature. -/
theorem open_metric_connection {g : Metric4} {S : Set Four} (hS : IsOpen S)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) S)
    (hs : ∀ q ∈ S, (g q).IsSymm) (hu : ∀ q ∈ S, IsUnit (g q).det)
    {p : Four} (hp : p ∈ S) :
    ContDiffAt ℝ 2 g p ∧ (∀ i, ContDiffAt ℝ 2 (gamma g i) p) ∧
      (∀ a i j, gamma g i p a j = gamma g j p a i) ∧
      (∀ i, matrixD g i p = (gamma g i p)ᵀ * g p + g p * gamma g i p) ∧
      ∀ i j, (fun q => (curvature (gamma g) i j q)ᵀ * g q + g q * curvature (gamma g) i j q)
        =ᶠ[𝓝 p] fun _ => (0 : Tensor) := by
  have hd (q : Four) (hq : q ∈ S) : ContDiffAt ℝ 2 g q :=
    contDiffAt_metric_iff.mpr fun a b => ((hg a b).contDiffAt (hS.mem_nhds hq)).of_le (by simp)
  have hΓ (i : Index) : ContDiffAt ℝ 2 (gamma g i) p := by
    apply contDiffAt_metric_iff.mpr
    intro a j
    simp only [gamma_apply]
    have h := contDiffOn_connection_entries hS hg (fun q hq => (hu q hq).ne_zero) a i j
    exact (h.contDiffAt (hS.mem_nhds hp)).of_le (by simp)
  have hcompat' (q : Four) (hq : q ∈ S) :=
    connection_local (Filter.mem_of_superset (hS.mem_nhds hq) (fun r hr => hs r hr)) (hu q hq)
  have hcompat_nhds {q : Four} (hq : q ∈ S) (i : Index) :
      matrixD g i =ᶠ[𝓝 q] fun r => (gamma g i r)ᵀ * g r + g r * gamma g i r := by
    filter_upwards [hS.mem_nhds hq] with r hr using (hcompat' r hr).1 i
  have hskew (i j : Index) : (fun q => (curvature (gamma g) i j q)ᵀ * g q +
      g q * curvature (gamma g) i j q) =ᶠ[𝓝 p] fun _ => (0 : Tensor) := by
    filter_upwards [hS.mem_nhds hp] with q hq using
      curvature_metric_skew (hd q hq) (hu q hq) (hcompat_nhds hq) i j
  exact ⟨hd p hp, hΓ, fun a i j => (hcompat' p hp).2 i j a, (hcompat' p hp).1, hskew⟩

/-- The contraction of the covariant curvature gradient on an open, smooth metric domain. -/
theorem bianchi_contract_of_open_metric {g : Metric4} {S : Set Four} (hS : IsOpen S)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) S)
    (hs : ∀ q ∈ S, (g q).IsSymm) (hu : ∀ q ∈ S, IsUnit (g q).det)
    {p : Four} (hp : p ∈ S) (k : Index) :
    (∑ b, ∑ j, (g p)⁻¹ b j * ricciCovariantDerivative g k b j p) =
      2 * ∑ b, ∑ j, (g p)⁻¹ b j * ricciCovariantDerivative g j b k p := by
  obtain ⟨hd, hΓ, ht, hcomp, hskew⟩ := open_metric_connection hS hg hs hu hp
  have h := bianchi_contract_of_metricConnection (hd.of_le (by norm_num)) hΓ
    (hs p hp) (hu p hp) ht hcomp hskew k
  simpa only [curvatureTensorDerivative_trace hΓ] using h

theorem wait_bianchi_contract {c : Constants} {x : Realized c} (e : Canonical.Background x)
    {d : History} {i : ℕ} (hd : Canonical.Regular e d) (hi : i < d.length)
    {p : Four} (hp : p.1 ∈ interior d i) (k : Index) :
    let g := Canonical.waitMetric e d i
    (∑ b, ∑ j, (g p)⁻¹ b j * ricciCovariantDerivative g k b j p) =
      2 * ∑ b, ∑ j, (g p)⁻¹ b j * ricciCovariantDerivative g j b k p := by
  intro g
  have hS : IsOpen (interior d i ×ˢ (univ : Set Space3)) := isOpen_Ioo.prod isOpen_univ
  obtain ⟨_, _, hreg⟩ := actualWait_metric_regularity (e := e) hd hi
  exact bianchi_contract_of_open_metric hS
    (fun a b => waitWaveCoefficient_smooth e hd hi (.metric a b))
    (fun q hq => (hreg q hq.1).1) (fun q hq => isUnit_iff_ne_zero.mpr (hreg q hq.1).2.ne)
    (show p ∈ interior d i ×ˢ univ from ⟨hp, mem_univ _⟩) k

end QG.Scalar.Fields
