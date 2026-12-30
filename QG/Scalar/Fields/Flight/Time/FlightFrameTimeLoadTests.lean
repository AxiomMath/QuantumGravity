import QG.Scalar.Fields.Flight.Columns.FlightFrameFourierTests

/-! The two Fourier tests applied to the whole loaded jet. This
retains a derivative source in the L² pairings. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace FourierTransform ContDiff ENNReal ComplexConjugate Matrix

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet Matrix QG.Geometry.Hamiltonian

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2200000

local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)
local notation "Config" => Component ⊕ AuxiliarySlot
local notation "Index" => Component ⊕ ((Config) × Option Axis)
local notation "Op" => FourierLp →L[ℂ] FourierLp
local notation "Slots" => Component → FourierLp
local notation "Trial" => AuxiliarySlot → FourierLp
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Data" => (Index) → FourierLp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I K : Set E}
  {c : Constants} {z : E → Space3 → Jet} {H : E → Space3 → DensityValues}

private theorem timeLoad_position (i : Component) : position (0:Amp) i = 0 := by
  funext x
  simp [position,inverseReal,realMate]

private theorem timeLoad_velocity (i : Component) : velocity (0:Amp) i = 0 := by
  funext x
  simp [velocity,inverseReal,realMate]

theorem flight_frame_time_trial_spectrum {l : ℝ} (hl : 2 ≤ l)
    {a : Trial} (ha : ∀ j, flightFrameBandCut l (a j) = a j) :
    ∃ b : Auxiliary 2, ∀ j,
      ⇑(flightFrameSpatialRead (flightFrameJetSpectrum l 0 0 a j)) =ᵐ[volume]
        fun x => flightFrameJetData 0 (realizeAux b) x j := by
  have hz : ⇑(flightFrameSpatialRead 0) =ᵐ[volume] (0:Function3) := by
    rw [map_zero]
    exact Lp.coeFn_zero _ _ _
  refine flight_frame_jet_spectrum (v := 0) (q := 0) (p := 0) hl ?_ ?_ ?_ ha
  · intro j
    rw [timeLoad_position]
    exact hz
  · intro j
    rw [timeLoad_velocity]
    exact hz
  intro j r
  rw [timeLoad_position,partialD_zero,Pi.zero_apply,map_zero,smul_zero]
  exact hz

def flightFrameTimeLoadSum (T : Data) (v : Amp) (d : Auxiliary 2) (x : Space3) : ℝ :=
  ∑ j, flightFrameSpatialRead (T j) x * flightFrameJetData v (realizeAux d) x j

theorem flight_frame_time_load_tests {U : Out} {V : In}
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k)) :
    ∃ C ≥ (1:ℝ), ∀ {c : Constants} {l L δ A : ℝ},
      2 ≤ l → 0 ≤ L → 0 < δ → δ ≤ 1 → 0 ≤ A → A * δ ≤ L →
    ∀ (T : Data) (w : amplitudeSpace),
    (∀ i, ∀ᵐ k ∂volume, ‖T (.inr (.inr i,none)) k‖ ≤ A) →
    FlightFrameFourierError c U V l δ L T w →
    (∀ d : TestAux, compactAux d →
      |∫ x, flightFrameTimeLoadSum T 0 (includeAux 2 d) x| ≤ C * L * dirichlet (testAux d)) ∧
    ∀ v : Amp, SmoothEnergy v → let z := vectorField v
      |∫ x, flightFramePairing (flightFrameRestore c l w) z x + flightFrameTimeLoadSum T z 0 x| ≤
        C * L * (xNorm 2 z + xNorm 3 v) := by
  obtain ⟨C₁,hC₁,aux⟩ := flight_frame_aux_fourier
  obtain ⟨C₂,_,free⟩ := flight_frame_free_fourier hU hV
  refine ⟨max C₁ C₂,hC₁.trans (le_max_left ..),?_⟩
  intro c l L δ A hl hL hδ hδ₁ hA hsmall T w hLow hPrice
  have hRead (i : Component) := flight_frame_restore_read c hl w i (hU w i)
  obtain ⟨hTail,hAux,hForce,hMom⟩ := hPrice
  constructor
  · intro d hd
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left C₁ C₂) hL) (Real.sqrt_nonneg _))
    apply aux hl hL hδ hδ₁ hA hsmall (v := fun i => T (.inr (.inr i,none)))
      (R := fun i j => T (.inr (.inr i,some j)))
      (fun i => ⟨(hLow i).mono fun _ h _ => h,hAux i,hTail (.inr i)⟩) d hd
    exact .of_forall fun x => by
      simp only [flightFrameTimeLoadSum,realizeAux_test,Fintype.sum_sum_type,
        Fintype.sum_prod_type,Fintype.sum_option,flightFrameJetData,timeLoad_position,
        timeLoad_velocity,partialD_zero,Pi.zero_apply,mul_zero,Finset.sum_const_zero,
        zero_add,add_zero]
  intro v hv z
  let q := fun i => T (.inr (.inl i,none)) + flightFrameRestoredP c l (U w) i
  let r := fun i => T (.inl i) - flightFrameRestoredQ c l (U w) i
  let R := fun i j => T (.inr (.inl i,some j))
  have hf : (fun i => flightFrameForce l (q i) (R i)) =
      fun i => flightFrameLoadForce l T (.inl i) + flightFrameRestoredP c l (U w) i := by
    funext i
    unfold q R flightFrameLoadForce flightFrameForce
    abel
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_max_right C₁ C₂) hL) (add_nonneg (xNorm_nonneg ..) (xNorm_nonneg ..)))
  apply free hl hL (q := q) (p := r) (R := R) (fun i => ⟨by rw [hf]; exact hForce i,
    hMom i,hTail (.inl i)⟩) hv
  have hq (i) : ⇑(flightFrameSpatialRead (q i)) =ᵐ[volume]
      fun x => flightFrameSpatialRead (T (.inr (.inl i,none))) x +
        velocity (flightFrameRestore c l w) i x := by
    dsimp only [q]
    rw [map_add]
    exact (Lp.coeFn_add _ _).trans ((hRead i).2.1.mono fun _ he => congrArg (_ + ·) he)
  have hr (i) : ⇑(flightFrameSpatialRead (r i)) =ᵐ[volume]
      fun x => flightFrameSpatialRead (T (.inl i)) x - position (flightFrameRestore c l w) i x := by
    dsimp only [r]
    rw [map_sub]
    exact (Lp.coeFn_sub _ _).trans ((hRead i).1.mono fun _ he => congrArg (_ - ·) he)
  have hzero (i : AuxiliarySlot) : auxiliarySlot (realizeAux (0:Auxiliary 2)) i = 0 := by
    rw [auxiliarySlot_realizeAux,map_zero,map_zero]
    rfl
  filter_upwards [ae_all_iff.mpr hq,ae_all_iff.mpr hr] with x hq' hr'
  simp only [flightFrameTimeLoadSum,flightFramePairing,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Fintype.sum_option,flightFrameJetData,hzero,partialD_zero,Pi.zero_apply,mul_zero,
    Finset.sum_const_zero,add_zero,hq',hr',R,z,sub_mul,add_mul,
    Finset.sum_add_distrib,Finset.sum_sub_distrib]
  ring

end QG.Scalar.Fields
