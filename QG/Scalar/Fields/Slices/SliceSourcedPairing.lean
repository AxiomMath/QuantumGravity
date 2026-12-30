import QG.Scalar.Fields.Slices.SliceSourcedStationarity
import QG.Scalar.Fields.Slices.SliceRestoredChartPairing

/-! The exact Euler slice force in the reduced physical coordinates of
the matched stationary Einstein wait. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields
open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1700000

/-- The actual compact source differentiated in the stationary chart is
the physical slice dual when tested against any smooth free energy
direction. The density is fixed at the background slice. -/
theorem actualWait_reduced_euler_load_eq_pair {c : Constants} {x : Realized c}
    (e : Canonical.Background x) (B : StationaryEnergy c) (hr : e.radius ≤ B.radius)
    (hmatch : e.lift = B.lift) {d : History} {i : ℕ} (hd : Canonical.Regular e d)
    (hi : i < d.length)
    (hfields : Canonical.RegularSlices.SmoothFields B.lift (Canonical.segment e d i) (interior d i))
    (hcoords : ∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ Canonical.segment e d i) (interior d i))
    {J : Source} (hJ : CompleteSource (Canonical.waitMetric e d i) (Canonical.waitScalar e d i)
      (interior d i) J) {f : ℝ → Amp} (hf : Canonical.SliceDual e d i J f)
    {t : ℝ} (ht : t ∈ interior d i) {v : Amp} (hv : SmoothEnergy v) :
    let y := Canonical.segment e d i t
    let ρ := fun r => massElement (liftMetric c y (B.lift y) r)
    ∀ (hm : ∀ i j, Integrable (sliceWeight J t ρ i j))
      (hs : Integrable (sliceScalarWeight J t ρ)),
    strongSliceLoad B J t ρ hm hs (coordinates 2 y) (stationarySliceChartDirection B y v) =
      2 * c.hbar * (pairAmp (toAmp c v) (f t)).im := by
  dsimp only
  let y := Canonical.segment e d i t
  let ρ := fun r => massElement (liftMetric c y (B.lift y) r)
  let p : FieldInput := (coordinates 2 y, B.w (coordinates 2 y))
  let V := stationarySliceChartDirection B y v
  intro hm hs
  change fderiv ℝ (strongSliceReading c J t ρ hm hs) p V = _
  rw [strongSliceReading_fderiv_eq_chart_tangent]
  simpa only [sourcePairAt, Canonical.waitMetric, metricPath, hmatch, y, ρ, p, V] using
    actualWait_slicePair_of_chart_tangent e B hr hmatch hd hi hfields hcoords hJ hf ht hv

/-- An auxiliary correction that solves the forced slice equation has
the exact reduced forcing against every smooth free energy direction.
The subtraction here is the source-subtracted Hamiltonian convention. -/
theorem actualWait_corrected_euler_load_eq_pair {c : Constants} {x : Realized c}
    (e : Canonical.Background x) (B : StationaryEnergy c) (hr : e.radius ≤ B.radius)
    (hmatch : e.lift = B.lift) {d : History} {i : ℕ} (hd : Canonical.Regular e d)
    (hi : i < d.length)
    (hfields : Canonical.RegularSlices.SmoothFields B.lift (Canonical.segment e d i) (interior d i))
    (hcoords : ∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ Canonical.segment e d i) (interior d i))
    {J : Source} (hJ : CompleteSource (Canonical.waitMetric e d i) (Canonical.waitScalar e d i)
      (interior d i) J) {f : ℝ → Amp} (hf : Canonical.SliceDual e d i J f)
    {t : ℝ} (ht : t ∈ interior d i) {v w : Amp} (hw : SmoothEnergy w) :
    let y := Canonical.segment e d i t
    let q := coordinates 2 y
    let p : FieldInput := (q,B.w q)
    let H := fderiv ℝ (fderiv ℝ B.A) p
    let ρ := fun r => massElement (liftMetric c y (B.lift y) r)
    ∀ (hm : ∀ i j, Integrable (sliceWeight J t ρ i j))
      (hs : Integrable (sliceScalarWeight J t ρ)) (a : Auxiliary 2),
    let L := strongSliceLoad B J t ρ hm hs q
    let V := stationarySliceChartDirection B y v
    (∀ u : Auxiliary 2, H ((0,a) : FieldInput) (0,u) = L (0,u)) →
      H (V + ((0,a) : FieldInput)) (coordinates 2 w,0) - L (coordinates 2 w,0) =
        H V (coordinates 2 w,0) - 2 * c.hbar * (pairAmp (toAmp c w) (f t)).im := by
  dsimp only
  let y := Canonical.segment e d i t
  let q := coordinates 2 y
  let p : FieldInput := (q,B.w q)
  let H := fderiv ℝ (fderiv ℝ B.A) p
  let ρ := fun r => massElement (liftMetric c y (B.lift y) r)
  let V := stationarySliceChartDirection B y v
  let W := stationarySliceChartDirection B y w
  intro hm hs a ha
  let L : FieldInput →L[ℝ] ℝ := strongSliceLoad B J t ρ hm hs q
  change ∀ u : Auxiliary 2, H ((0,a) : FieldInput) (0,u) = L (0,u) at ha
  have hbranch := segment_branch e hd hi ht
  have hy : inBall B.radius y := ⟨hbranch.ball.1, hbranch.ball.2.trans_le hr⟩
  have hp : p ∈ Metric.ball (0 : FieldInput) (2 * B.radius) := by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
    exact (max_le ((coordinates_norm_le_xNorm hy.1).trans
      (le_add_of_nonneg_right (norm_nonneg _)))
      (le_add_of_nonneg_left (xNorm_nonneg 2 y))).trans_lt (B.graph_in_action y hy)
  have hA : ContDiffAt ℝ 2 B.A p := (B.action_analytic p hp).contDiffAt
  have hSym (u z : FieldInput) : H u z = H z u := (hA.isSymmSndFDerivAt (by simp)).eq u z
  let z := coordinates 2 w
  let u := fderiv ℝ B.w q z
  have hsplit : W = ((z,0) : FieldInput) + (0,u) := by simp [W, stationarySliceChartDirection, q, z, u]
  have hres : H W (0,a) = 0 := stationaryChart_auxiliary_hessian B hy hbranch.smooth hw a
  have hpair : L W = 2 * c.hbar * (pairAmp (toAmp c w) (f t)).im :=
    actualWait_reduced_euler_load_eq_pair e B hr hmatch hd hi hfields hcoords hJ hf ht hw hm hs
  change H (V + ((0,a) : FieldInput)) (z,0) - L (z,0) = H V (z,0) - _
  rw [map_add, add_apply, hSym (0,a) (z,0), ← hpair, hsplit, map_add]
  rw [hsplit, map_add, add_apply, hSym (0,u) (0,a), ha u] at hres
  linarith only [hres]

end QG.Scalar.Fields
