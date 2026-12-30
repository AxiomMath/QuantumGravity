import QG.Scalar.Laboratory.Dials.LabCapTail
import QG.Scalar.Laboratory.Dials.DialStrictGapClosure

/-! The nearest inner-cut vector is in the closure of the original
smooth zero-clock packets at any strictly larger prescribed cap. -/

noncomputable section
open MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Laboratory
open ScalarModel Canonical.InstalledSupply QG.Scalar.Microscopic

variable {c : Constants} {x : Realized c} {r : ℕ} {ι : Type} [Fintype ι]
  {e : ι → Amp}

theorem zeroClockCapProjection_mem_cappedPacketClosure
    (T : Columns x.H (Clock r → ℕ))
    (hRange : range (T.V 0) = (dialOrthogonalCoherentSpan (visitSectors x) e : Set x.H.E))
    (he : ∀ i, Annular (e i)) {d D : ℝ} (hGap : d < D) (v : x.H.E) :
    zeroClockCapProjection T d v ∈ (dialCappedPhysicalPacketSpace x e D).topologicalClosure := by
  obtain ⟨hZ, hE⟩ := zeroClockCapProjection_mem T d v
  rw [hRange] at hZ
  exact dialCappedPhysicalPacketSpace_closure_of_strictGap x e he hGap _ hZ hE

/-- The original outer-cap smooth packets admit the exact inner-cap
distance bound, including the squared range defect. -/
theorem infDist_cappedPacketSpace_sq_le
    (T : Columns x.H (Clock r → ℕ))
    (hRange : range (T.V 0) = (dialOrthogonalCoherentSpan (visitSectors x) e : Set x.H.E))
    (he : ∀ i, Annular (e i)) {d D : ℝ} (hGap : d < D) (v : x.H.E) :
    (Metric.infDist v (dialCappedPhysicalPacketSpace x e D : Set x.H.E)) ^ 2 ≤
      (x.F.energy.law v).real (Ioi d) +
        ‖x.F.energy.P (Iic d) v - zeroClockCapProjection T d v‖ ^ 2 := by
  have hQ := zeroClockCapProjection_mem_cappedPacketClosure T hRange he hGap v
  have hDist : Metric.infDist v (dialCappedPhysicalPacketSpace x e D : Set x.H.E) ≤
      ‖v - zeroClockCapProjection T d v‖ := by
    rw [← Metric.infDist_closure, ← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hQ
  rw [← zeroClockCapProjection_error_sq]
  exact (sq_le_sq₀ Metric.infDist_nonneg (norm_nonneg _)).mpr hDist

end QG.Scalar.Laboratory
