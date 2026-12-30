import QG.Scalar.Fields.Flight.Ward.FlightFrameWardRegular
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardAngularPrice
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardGrid
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardJetCost

/-! Angular decay and mixed derivatives for the cleared reading.
Smooth one-parameter families of restored data give one finite
energy order before the mark, mode and time derivative. -/

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192


variable {ι : Type} {D : FlightFrameWardField ι}
  {f g : ι → ModeIndex → Label → QuotientPoint → ℝ}


private theorem ward_sum_curve (hf : FlightFrameWardSum D f) (hU : IsCompact D.U)
    (w : ℝ → Label)
    (hv : ∀ l a, ∀ x ∈ D.K ×ˢ Icc (0:ℝ) 4, ∀ q ∈ D.U, ∀ n : Space3,
      ContDiffAt ℝ ∞ (fun z : (Param × ℝ) × QuotientPoint × Space3 =>
        flightFrameWardEntry (D.field z.1.1 (w z.1.2)) l a (D.point (z.1.1,z.2))) (x,q,n))
    (P k N : ℕ) :
    ∃ A ≥ (0:ℝ), ∀ t ∈ Icc (0:ℝ) 4, ∀ i j, ∀ q ∈ D.U,
      (1+(j.degree:ℝ))^N * |flightFrameWardMixedJet P k (f i j (w t)) q| ≤ A := by
  induction hf with
  | zero =>
    refine ⟨0,le_rfl,?_⟩
    intro t _ i j q _
    simp [flightFrameWardMixedJet]
  | @entry E _ _ K hK p hp g hg l a d A m C hC hA =>
    obtain ⟨M,hM,est⟩ := flight_frame_ward_angular_price hK
      (D.compact.prod isCompact_Icc) hU hg (hv l a) hC hA P k N
    refine ⟨M,hM,?_⟩
    intro t ht i j q hq
    exact est (p i j) (hp i j) (D.mark i,t) ⟨D.site i,ht⟩ j d q hq
  | add hf hg ih jh =>
    obtain ⟨A,hA,fa⟩ := ih
    obtain ⟨B,hB,gb⟩ := jh
    refine ⟨A+B,add_nonneg hA hB,?_⟩
    intro t ht i j q hq
    rw [flight_frame_ward_mixed_add P k (hf.smooth i j (w t) hq) (hg.smooth i j (w t) hq)]
    exact (mul_le_mul_of_nonneg_left (abs_add_le _ _)
      (by positivity : 0 ≤ (1+(j.degree:ℝ))^N)).trans (by
        rw [mul_add]
        exact add_le_add (fa t ht i j q hq) (gb t ht i j q hq))

open Metric QG.Scalar.Geometry QG.Scalar.Measurements.Stations
open QG.Scalar.Geometry.Dirichlet (StationaryEnergy)

set_option backward.isDefEq.respectTransparency false in
theorem flight_frame_ward_energy_jets {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {χ : Test} {hχ : Completion χ}
    {τ b a : ℝ} {center : Param} {L : StationLowDomain e χ τ a}
    {B : SeedBox e hχ b τ center} (R : StationRankBox L B)
    {U : Set QuotientPoint} (hc : IsCompact U)
    (hU : ∀ q ∈ U, 0 ≤ q.1 ∧ q.1+q.2 ≤ b ∧ 0 ≤ q.2)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    {G : ↥(closedBall center B.r) → ModeIndex → Label → QuotientPoint → ℝ}
    (hG : FlightFrameWardSum (flightFrameWardGrid R hU E hLift hRadius) G) (P N : ℕ) :
    ∃ m : ℕ, ∃ A ≥ (0:ℝ), ∀ i j w, ∀ k ≤ N, ∀ q ∈ U,
      (1+(j.degree:ℝ))^N * |flightFrameWardMixedJet P k (G i j w) q| ≤
        A * xNorm m (energyData c w) := by
  let D := flightFrameWardGrid R hU E hLift hRadius
  let I := ↥(closedBall center B.r) × ModeIndex × ↥U
  let price := fun (w : Label) (k : ℕ) (i : I) =>
    (1+(i.2.1.degree:ℝ))^N * |flightFrameWardMixedJet P k (G i.1 i.2.1 w) i.2.2.val|
  have scale (r : ℝ) (hr : 0 < r) (w : Label) (k) (i : I) :
      price (r • w) k i = r * price w k i := by
    have h : G i.1 i.2.1 (r • w) = fun q => r * G i.1 i.2.1 w q :=
      funext (hG.homogeneous (fun θ => flight_frame_ward_entry_smul (B.D θ)) i.1 i.2.1 w r)
    dsimp only [price]
    rw [h,flight_frame_ward_mixed_scale,abs_mul,abs_of_pos hr,mul_left_comm]
  suffices bound : ∀ w : ℝ → Label, Canonical.TangentBuffer.SmoothFamily
        (fun t => energyData c (w t)) univ →
      ∀ k : ℕ, ∃ C ≥ (0:ℝ), ∀ t ∈ Icc (0:ℝ) 4, ∀ i, price (w t) k i ≤ C by
    obtain ⟨m,A,hA,est⟩ := flight_frame_ward_cost c N price scale bound
    exact ⟨m,A,hA,fun i j w k hk q hq => est w k hk (i,j,⟨q,hq⟩)⟩
  intro w hw k
  have hv (l : Option (Index × Index)) (a : Option ScalarModel.Four)
      (y) (hy : y ∈ D.K ×ˢ Icc (0:ℝ) 4) (q) (hq : q ∈ D.U) (n) :
      ContDiffAt ℝ ∞ (fun z : (Param × ℝ) × QuotientPoint × Space3 =>
        flightFrameWardEntry (D.field z.1.1 (w z.1.2)) l a (D.point (z.1.1,z.2))) (y,q,n) := by
    have jet := flight_frame_ward_entry_curve B E hLift hRadius hw hy.1
      (p := D.point (y.1,q,n)) (flight_frame_ward_date R hU y.1 hy.1 q hq) y.2 l a
    have hp := (D.smooth y.1 hy.1 q hq n).comp
      (f := fun z : (Param × ℝ) × QuotientPoint × Space3 => (z.1.1,z.2))
      (y,q,n) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    exact jet.comp (y,q,n) (contDiffAt_fst.prodMk hp)
  obtain ⟨C,hC,est⟩ := ward_sum_curve hG hc w hv P k N
  exact ⟨C,hC,fun t ht i => est t ht i.1 i.2.1 i.2.2.val i.2.2.property⟩

end QG.Scalar.Fields
