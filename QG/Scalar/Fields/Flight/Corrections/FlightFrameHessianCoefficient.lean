import QG.Scalar.Fields.Flight.Corrections.FlightFrameGraphEntries
import QG.Scalar.Fields.Flight.Columns.FlightFrameLagrangian

/-! Every entry of the full stationary Hessian is its flat
rate pairing plus a coefficient with all translated strong jets. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open scoped ContDiff BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set E}
  {f g : E → Function3}

open private rimRateDensity rimPair rimRateForm rimRateDensity_hessian
  from QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfigJet

local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)

private def hessianTerm (c : Constants) (u v p : Jet) (i j : RateIndex) : ℝ :=
  let D := fun w => rateEntry c (DensityValues.ofCoords w) i j
  fderiv ℝ (fderiv ℝ D) p.1 u.1 v.1 * p.2 i * p.2 j
    + fderiv ℝ D p.1 v.1 * u.2 i * p.2 j + fderiv ℝ D p.1 v.1 * p.2 i * u.2 j
    + fderiv ℝ D p.1 u.1 * v.2 i * p.2 j + fderiv ℝ D p.1 u.1 * p.2 i * v.2 j
    + v.2 i * u.2 j * D p.1 + u.2 i * v.2 j * D p.1

private theorem hessian_sum (c : Constants) (u v p : Jet)
    (hp : 0 < (DensityValues.ofCoords p.1).metric.det) :
    fderiv ℝ (fderiv ℝ (flightFrameLagrangian c)) p u v =
      ∑ i, ∑ j, hessianTerm c u v p i j := by
  change fderiv ℝ (fderiv ℝ (rimRateDensity c)) p u v = _
  rw [rimRateDensity_hessian c hp]
  simp only [rimPair,rimRateForm,hessianTerm,Finset.sum_add_distrib]

private theorem hessian_fixed {c : Constants} (B : StationaryEnergy c) (u v : Jet) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ {I : Set E} {y : E → Amp}, IsOpen I →
      (∀ t ∈ I, SmoothEnergy (y t) ∧ xNorm 2 (y t) ≤ r) →
      (∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ y) I) →
      let A := fderiv ℝ (fderiv ℝ (flightFrameLagrangian c))
      FlightFrameAtInfinity I (fun t x => A (flightFrameBase c (y t) (B.lift (y t)) x) u v)
        (A (flatValues.coords,0) u v) := by
  filter_upwards [flight_frame_graph_entries (E := E) B u.1 v.1,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds B.positive)] with r h hr
  intro I y hI hy hcoord A
  let p (t : E) := flightFrameBase c (y t) (B.lift (y t))
  let z : Jet := (flatValues.coords,0)
  have hB (t) (ht : t ∈ I) : inBall B.radius (y t) ∧ SmoothEnergy (y t) :=
    ⟨⟨(hy t ht).1 2,(hy t ht).2.trans_lt hr⟩,(hy t ht).1⟩
  have hD (t) (ht : t ∈ I) (x) : 0 < (DensityValues.ofCoords (p t x).1).metric.det :=
    ((B.constrained (y t) (hB t ht).1 (hB t ht).2).1.margins x).1.det_pos
  have hZ : 0 < (DensityValues.ofCoords z.1).metric.det := by
    change 0 < (1:Mat3).det
    simp
  have hR (i : RateIndex) : FlightFrameAtInfinity I (fun t x => (p t x).2 i) (z.2 i) :=
    .vanishing (flight_frame_rate_coefficient B hI hB hcoord i)
  have hc (d : ℝ) := FlightFrameAtInfinity.const (I := I) d
  have hT (i j : RateIndex) :
      FlightFrameAtInfinity I (fun t x => hessianTerm c u v (p t x) i j)
        (hessianTerm c u v z i j) := by
    obtain ⟨hF,hU,hV,hUV⟩ := h hy hcoord i j
    have h₁ := (hUV.mul (hR i)).mul (hR j)
    have h₂ := (hV.mul (hc (u.2 i))).mul (hR j)
    have h₃ := (hV.mul (hR i)).mul (hc (u.2 j))
    have h₄ := (hU.mul (hc (v.2 i))).mul (hR j)
    have h₅ := (hU.mul (hR i)).mul (hc (v.2 j))
    have h₆ := ((hc (v.2 i)).mul (hc (u.2 j))).mul hF
    have h₇ := ((hc (u.2 i)).mul (hc (v.2 j))).mul hF
    exact (((((h₁.add h₂).add h₃).add h₄).add h₅).add h₆).add h₇
  have hSum : FlightFrameAtInfinity I (fun t x => ∑ i, ∑ j, hessianTerm c u v (p t x) i j)
      (∑ i, ∑ j, hessianTerm c u v z i j) := by
    exact .sum Finset.univ fun i _ => .sum Finset.univ fun j _ => hT i j
  exact hSum.congr (fun t ht => funext fun x => hessian_sum c u v _ (hD t ht x))
    (hessian_sum c u v _ hZ)

/-- One radius suffices for all free and auxiliary jet directions.
The weight estimates of the coefficient are uniform after the
directions and compact parameter set have been fixed. -/
theorem flight_frame_hessian_coefficient {c : Constants} (B : StationaryEnergy c) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ {I : Set E} {y : E → Amp}, IsOpen I →
      (∀ t ∈ I, SmoothEnergy (y t) ∧ xNorm 2 (y t) ≤ r) →
      (∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ y) I) →
      let A := fderiv ℝ (fderiv ℝ (flightFrameLagrangian c))
      ∀ u v : Jet, FlightFrameAtInfinity I
        (fun t x => A (flightFrameBase c (y t) (B.lift (y t)) x) u v)
        (A (flatValues.coords,0) u v) := by
  let b := Module.finBasis ℝ (Jet)
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j =>
    hessian_fixed (E := E) B (b i) (b j)] with r h
  intro I y hI hy hcoords A u v
  let p := fun t => flightFrameBase c (y t) (B.lift (y t))
  let z : Jet := (flatValues.coords,0)
  let term := fun i j (w : Jet) => b.repr u i * b.repr v j * A w (b i) (b j)
  have hT (i j) : FlightFrameAtInfinity I (fun t x => term i j (p t x)) (term i j z) :=
    (FlightFrameAtInfinity.const _).mul (h i j hI hy hcoords)
  have hs (w : Jet) : A w u v = ∑ i, ∑ j, term i j w := by
    conv_lhs => rw [← b.sum_repr u,← b.sum_repr v]
    simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,Finset.mul_sum,term,mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have hSum : FlightFrameAtInfinity I (fun t x => ∑ i, ∑ j, term i j (p t x))
      (∑ i, ∑ j, term i j z) :=
    .sum Finset.univ fun i _ => .sum Finset.univ fun j _ => hT i j
  exact hSum.congr (fun t _ => funext fun x => hs (p t x)) (hs z)

end QG.Scalar.Fields
