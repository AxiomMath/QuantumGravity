import QG.Scalar.Fields.Flight.Columns.FlightFrameLoadRead
import QG.Scalar.Fields.Flight.Columns.FlightFrameRestoreRead
import QG.Scalar.Fields.Flight.Columns.FlightFrameAuxFourier
import QG.Scalar.Fields.Flight.Columns.FlightFrameFreeFourier
import QG.Scalar.Fields.Flight.Columns.FlightFrameWeak

/-! Restore a pair from the signed frame. One trial auxiliary, read
through the same sharp band, supplies both physical weak equations.
All estimates are on the actual field, before elimination. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace FourierTransform ContDiff ENNReal ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open Matrix QG.Geometry.Hamiltonian

local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)
local notation "Config" => Component ⊕ AuxiliarySlot
local notation "Index" => Component ⊕ ((Config) × Option Axis)

local notation "Slots" => Component → FourierLp
local notation "Trial" => AuxiliarySlot → FourierLp
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace

open private tangent_vectorField_smooth from QG.Scalar.Geometry.Flow.TangentLaws

def flightFrameRestoredQ (c : Constants) (l : ℝ) (u : Slots) : Slots :=
  fun i => (Real.sqrt c.hbar / Real.sqrt 2 / l : ℝ) • flightFrameQ l (u i + flightFrameJ (u i))

def flightFrameRestoredP (c : Constants) (l : ℝ) (u : Slots) : Slots :=
  fun i => (Real.sqrt c.hbar / Real.sqrt 2 * l : ℝ) •
    (-Complex.I • flightFrameP l (u i - flightFrameJ (u i)))

def flightFrameLoadForce (l : ℝ) (H : (Index) → FourierLp) (i : Config) : FourierLp :=
  flightFrameForce l (H (.inr (i,none))) (fun j => H (.inr (i,some j)))

/-- The physical residuals after applying the normalized derivative
and restoring its scale. Only the auxiliary equation needs the
smaller L² error, since its tests have one homogeneous derivative. -/
def FlightFrameFourierError (c : Constants) (U : Out) (V : In) (l δ L : ℝ)
    (H : (Index) → FourierLp) (w : amplitudeSpace) : Prop :=
  (∀ i j, let R := H (.inr (i,some j))
    ‖R - flightFrameBandCut l R‖ ≤ L) ∧
  (∀ i, ‖flightFrameLoadForce l H (.inr i)‖ ≤ δ^2 * L) ∧
  (∀ i, ‖U (V (fun j => flightFrameLoadForce l H (.inl j) +
    flightFrameRestoredP c l (U w) j)) i‖ ≤ L) ∧
  (∀ i, ‖U (V (fun j => H (.inl j) - flightFrameRestoredQ c l (U w) j)) i‖ ≤ L)

theorem flight_frame_fourier_tests :
    ∀ {U : Out} {V : In},
    (∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a) →
    (∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k)) →
    ∃ C ≥ (1:ℝ), ∀ {c : Constants} {y : Amp} {p : Aux},
    let z := flightFrameBase c y p
    (∀ i j, Measurable (flightFrameJetEntry c z i j) ∧
      ∃ M : ℝ, ∀ x, ‖flightFrameJetEntry c z i j x‖ ≤ M) →
    ∀ {l L δ A : ℝ}, 2 ≤ l → 0 ≤ L → 0 < δ → δ ≤ 1 → 0 ≤ A → A * δ ≤ L →
    ∀ v w : amplitudeSpace, ∀ a : Trial, (∀ i, flightFrameBandCut l (a i) = a i) →
    let f := flightFrameJetSpectrum l (flightFrameRestoredQ c l (U v)) (flightFrameRestoredP c l (U v)) a
    let H := flightFrameLoad c z f
    (∀ i, ∀ᵐ k ∂volume, ‖k‖ < 1 → ‖H (.inr (.inr i,none)) k‖ ≤ A) →
    FlightFrameFourierError c U V l δ L H w →
    FlightFrameWeak c y p (flightFrameRestore c l v) (flightFrameRestore c l w) (C * L) := by
  obtain ⟨C₁,hC₁,aux⟩ := flight_frame_aux_fourier
  intro U V hU hV
  obtain ⟨C₂,_,free⟩ := flight_frame_free_fourier hU hV
  refine ⟨max C₁ C₂,hC₁.trans (le_max_left ..),?_⟩
  intro c y p z hz l L δ A hl hL hδ hδ₁ hA hsmall v w a ha f H hLow hPrice
  have hRead (m : amplitudeSpace) (i : Component) := flight_frame_restore_read c hl m i (hU m i)
  have hv := (flight_frame_restore c (by linarith : 1 ≤ l)).1 v
  obtain ⟨d,hd⟩ := flight_frame_jet_spectrum (v := flightFrameRestore c l v)
    (q := flightFrameRestoredQ c l (U v)) (p := flightFrameRestoredP c l (U v))
      hl (fun i => (hRead v i).1) (fun i => (hRead v i).2.1) (fun i => (hRead v i).2.2) ha
  have hH := flight_frame_load_read (u := f) hv hd hz
  obtain ⟨hTail,hAux,hForce,hMom⟩ := hPrice
  refine ⟨d,fun e he => ?_,fun b hb => ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left C₁ C₂) hL) (Real.sqrt_nonneg _))
    apply aux hl hL hδ hδ₁ hA hsmall (v := fun i => H (.inr (.inr i,none)))
      (R := fun i j => H (.inr (.inr i,some j)))
      (fun i => ⟨hLow i,hAux i,hTail (.inr i)⟩) e he
    filter_upwards [hH] with x hx
    simp only [H,hx,flightFrameResponse,flightFrameVariation,flightFrameJetSlot]
    exact flight_frame_aux_read _ c _ x
  · let h := vectorField b
    have hh : SmoothEnergy h := tangent_vectorField_smooth hb
    let q := fun i => H (.inr (.inl i,none)) + flightFrameRestoredP c l (U w) i
    let r := fun i => H (.inl i) - flightFrameRestoredQ c l (U w) i
    let R := fun i j => H (.inr (.inl i,some j))
    have hf : (fun i => flightFrameForce l (q i) (R i)) =
        fun i => flightFrameLoadForce l H (.inl i) + flightFrameRestoredP c l (U w) i := by
      funext i
      unfold q R flightFrameLoadForce flightFrameForce
      abel
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right C₁ C₂) hL) (add_nonneg (xNorm_nonneg ..) (xNorm_nonneg ..)))
    apply free hl hL (q := q) (p := r) (R := R) (fun i => ⟨by rw [hf]; exact hForce i,
      hMom i,hTail (.inl i)⟩) hb
    have hq (i) : ⇑(flightFrameSpatialRead (q i)) =ᵐ[volume]
        fun x => flightFrameSpatialRead (H (.inr (.inl i,none))) x + velocity (flightFrameRestore c l w) i x := by
      dsimp only [q]
      rw [map_add]
      exact (Lp.coeFn_add _ _).trans ((hRead w i).2.1.mono fun _ he => congrArg (_ + ·) he)
    have hr (i) : ⇑(flightFrameSpatialRead (r i)) =ᵐ[volume]
        fun x => flightFrameSpatialRead (H (.inl i)) x - position (flightFrameRestore c l w) i x := by
      dsimp only [r]
      rw [map_sub]
      exact (Lp.coeFn_sub _ _).trans ((hRead w i).1.mono fun _ he => congrArg (_ - ·) he)
    filter_upwards [hH,ae_all_iff.mpr hq,ae_all_iff.mpr hr] with x hx hq' hr'
    simp only [hq',hr',R,H,hx,flightFrameResponse,flightFrameVariation,flightFrameJetSlot]
    rw [flight_frame_free_read _ c hh]
    simp only [flightFramePairing,ContinuousLinearMap.comp_apply,z,h,sub_mul,add_mul,
      Finset.sum_add_distrib,Finset.sum_sub_distrib]
    ring

end QG.Scalar.Fields
