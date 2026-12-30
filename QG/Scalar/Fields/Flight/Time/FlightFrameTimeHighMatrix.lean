import QG.Scalar.Fields.Flight.Screen.FlightFrameAdjustmentColumn
import QG.Scalar.Fields.Flight.Columns.FlightFrameLeftMoment

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null QG.Scalar.Laboratory Boson QG.Scalar.Geometry QG.Scalar.Measurements.Stations
open Boson.TensorTests

set_option autoImplicit false

open private radial_screen_coordinate_norm_le_one from QG.Scalar.Geometry.Radial.Mesh.RadialTTCommutatorSymbol

open Filter MeasureTheory Set
open scoped ContDiff ComplexConjugate
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)
local notation "Time" => Param × ℝ
local notation "Slots" => Component → FourierLp
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Mat" => Matrix Component Component ℂ
variable {I K : Set (Time)} {U : Out} {V : In} {J : FourierLp →L[ℝ] FourierLp}

theorem flight_frame_time_high_matrix
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hJ : ∀ u : FourierLp, ⇑(J u) =ᵐ[volume] fun k => conj (u (-k)))
    (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    {n : ℕ} (hn : 1 ≤ n)
    {F : Time → Space3 → Space3 → Mat} {g : Param → ℝ → Factor}
    (hg : FlightFrameQuantizedMatrix I I n F g) (m : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ t ∈ K, ∀ {u : amplitudeSpace} {B : ℝ}, 0 ≤ B →
      (∀ i, FlightFrameMoment 2 0 m (U u i) B) →
      ∀ j, FlightFrameMoment 2 0 m (U ((-flightFramePart (g t.1 t.2)) u) j) (C * B) := by
  classical
  obtain ⟨ι, hι, i, j, p, a, q, hp, ha, _, hQuantized⟩ := hg
  let H (r : ι) := flightFrameAngularHigh (a r) n
  have hBand (r : ι) : FlightFrameBandMultiplier (H r) (flightFrameAngularBand (a r) n) n :=
    flight_frame_band_high (ha r) hn
  choose M hM using fun r => (hBand r).2.1
  choose D hD hPosition using fun r => (FlightFrameAtInfinity.vanishing (hp r)).moment hI hK hKI m
  let C := ∑ r, D r * M r
  have hM₀ (r : ι) : 0 ≤ M r := (norm_nonneg _).trans (hM r 0)
  refine ⟨C, Finset.sum_nonneg (fun r _ => mul_nonneg (hD r) (hM₀ r)), ?_⟩
  intro t ht u B _ hu b
  let P (r : ι) := flightFramePositionOp (fun x => (p r t x : ℂ))
  let S (c : Component) := flightFrameMomentumOp (fun k => screenCoordinate c k b)
  have hScreen (c : Component) {w : FourierLp} {A : ℝ} (hw : FlightFrameMoment 2 0 m w A) :
      FlightFrameMoment 2 0 m (S c w) A := by
    simpa only [one_mul] using hw.momentum (measurable_screenCoordinate c b)
      (fun k => radial_screen_coordinate_norm_le_one k c b)
  have hFirst (r : ι) :
      FlightFrameMoment 2 0 m (S (i r) (P r (J (flightFrameMomentumOp (H r) (U u (j r))))))
        ((D r * M r) * B) := by
    have hMate : FlightFrameMoment 2 0 m (J (flightFrameMomentumOp (H r) (U u (j r)))) (M r * B) := by
      simpa only [neg_zero] using ((hu (j r)).momentum (hBand r).1 (hM r)).mate hJ
    simpa only [mul_assoc] using hScreen (i r) (hPosition r t ht le_rfl hMate)
  have hSecond (r : ι) :
      FlightFrameMoment 2 0 m
        (S (j r) (flightFrameMomentumOp (fun k => conj (H r k)) (P r (J (U u (i r))))))
        ((D r * M r) * B) := by
    have hMate : FlightFrameMoment 2 0 m (J (U u (i r))) B := by
      simpa only [neg_zero] using (hu (i r)).mate hJ
    have hP := hPosition r t ht le_rfl hMate
    have hConj (k : Space3) : ‖conj (H r k)‖ ≤ M r := by
      simpa only [Complex.norm_conj] using hM r k
    rw [mul_comm (D r) (M r), mul_assoc]
    exact hScreen (j r) (hP.momentum (hBand r).conjugate.1 hConj)
  have hSum := FlightFrameMoment.sum Finset.univ (fun r _ => (hFirst r).add (hSecond r))
  have hHalf : ‖((-(1/2 : ℝ) : ℝ) : ℂ)‖ = (1/2 : ℝ) := by
    norm_num [Complex.norm_real, Real.norm_eq_abs]
  have hPrice : ‖((-(1/2 : ℝ) : ℝ) : ℂ)‖ *
      (∑ r, ((D r * M r) * B + (D r * M r) * B)) = C * B := by
    rw [hHalf, Finset.sum_add_distrib, ← Finset.sum_mul]
    dsimp only [C]
    ring
  obtain ⟨he, _, _, hQuant, _⟩ := hQuantized t.1 t.2 (hKI ht)
  have hPart := flight_frame_part_entries hI (hKI ht) hU hJ hn hp ha
    (i := i) (j := j) (q := fun r => q r t) (fun r => (hQuant r).1) u b
  rw [he, neg_apply, map_neg, Pi.neg_apply, hPart, ← neg_smul, ← hPrice]
  exact hSum.smul ((-(1/2 : ℝ) : ℝ) : ℂ)

end QG.Scalar.Fields
