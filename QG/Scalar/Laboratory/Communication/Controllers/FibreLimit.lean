import QG.Scalar.Laboratory.Communication.Controllers.FibreMotion
import QG.Scalar.Laboratory.Communication.Probes.ListApproximation
import QG.Scalar.Laboratory.Communication.Controllers.SpatialEvents

/-! Strong approximation of the forty-label projection, followed by
one finite choice for the entire signed compact request. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Scattering.AnnularFrame
open private fibreSpace_closed from QG.Scalar.Laboratory.Communication.Controllers.FibreSpace

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {c : Constants} {x : Realized c} {j : ℕ} {D : Labels x j} {R : Request x.H j}

theorem fibreProjection_tendsto (D : Labels x j) (v : x.H.E) :
    Tendsto (fun n => fibreProjection D n v) atTop (𝓝 (D.U v)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨w, hw, hw'⟩ := Metric.dense_iff.mp (physicalPolynomialSpan_dense x) v ε hε
  obtain ⟨m, hm⟩ := mem_iUnion.mp hw'
  filter_upwards [eventually_ge_atTop m] with n hn
  have hMem : D.U w ∈ fibreSpace D n := by
    simpa only [shift_zero] using shifted_polynomial_mem D n 0 w
      (physicalPolynomialSpan_mono x hn hm)
  have hProj : fibreProjection D n (D.U v) = fibreProjection D n v :=
    DFunLike.congr_fun (fibreProjection_selected D n).2 v
  rw [dist_comm, ← hProj]
  change dist (D.U v) ((fibreSpace D n).starProjection (D.U v)) < ε
  rw [(fibreSpace D n).dist_starProjection_eq_infDist]
  refine lt_of_le_of_lt (Metric.infDist_le_dist_of_mem hMem) ?_
  rw [dist_eq_norm, ← map_sub]
  refine lt_of_le_of_lt ((D.U.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (selector_projection D).norm_le)) ?_
  simpa only [← dist_eq_norm, dist_comm v w, Metric.mem_ball] using hw

theorem Request.Equivariant.eventually_fitted (h : R.Equivariant D) :
    ∀ᶠ n in atTop, R.Covers (fibreProjection D n) :=
  R.eventually_covers (fibreProjection D) D.U (fun n => (fibreProjection_isProjection D n).norm_le)
    (fibreProjection_tendsto D) h.selected

/-- The choice of degree uses the list tolerance alone, before any
spectral bins or realization of the compressed operator. -/
def Request.Equivariant.degree (h : R.Equivariant D) : ℕ :=
  h.eventually_fitted.exists.choose

def Request.Equivariant.cut (h : R.Equivariant D) : Op x.H :=
  fibreProjection D h.degree

theorem Request.Equivariant.support (h : R.Equivariant D) : projection D h.cut :=
  fibreProjection_support D _

theorem Request.Equivariant.covers (h : R.Equivariant D) : R.Covers h.cut :=
  h.eventually_fitted.exists.choose_spec

theorem Request.Equivariant.cut_spatial (h : R.Equivariant D) :
    Canonical.CellFrame.spatiallyEquivariant x h.cut :=
  projection_spatial h.support

end QG.Scalar.Measurements.Laboratory
