import QG.Scalar.Fields.Flight.Corrections.FlightFrameRotateError
import QG.Scalar.Fields.Flight.Corrections.FlightFrameRotateBand
import QG.Scalar.Fields.Flight.Corrections.FlightFrameRotateMove
import QG.Scalar.Fields.Flight.Corrections.FlightFrameCovariant

/-! The physical velocity commutes with each rotation fixing the
background. Comparing two approximate velocities in the sharp band
identifies the symbol, including its conjugate-linear column. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace FourierTransform ContDiff ENNReal ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

open scoped Matrix
local notation "Op" => FourierLp →L[ℂ] FourierLp
local notation "Slots" => Component → FourierLp
local notation "Block" => Matrix Component Component (Op)
local notation "Mat" => Matrix Component Component ℂ
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace

local notation "Split" => Bool → Block
local notation "Plane" => Bool → Mat
local notation "S" => flightFrameScreenOp

open Boson.TensorTests

local notation "run" => flightFrameRealAct
local notation "mix" => flightFrameRealMul


open QG.Geometry.Hamiltonian QG.Scalar.Geometry.Dirichlet QG.Geometry Canonical.BH.RegularFlow
local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)
open Canonical

local notation "Model" => Space3 → Plane
local notation "Rot" => Space3 ≃ₗᵢ[ℝ] Space3
local notation "rot" => flightFrameRotateSlots

variable {E : Type*} {U : Out} {V : In} {R : E → ℝ → Split}

private theorem compare_rotated {c : Constants} {C : Chart c} {B : StationaryEnergy c}
    (e : Canonical.Evolution C) (G : PhaseGradient B) (hg : e.grad = G.grad)
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k))
    {y : Amp} (hy : inBall e.radius y) (hG : inBall G.radius y)
    (O : Rot) (hRad : QG.Scalar.Laboratory.facePastRotateAmp O y =ᵐ[volume] y)
    {A : Split} (hA : FlightFrameHamiltonian A) {l : ℝ} (hl : 2 ≤ l)
    (hBand : ∀ u i, flightFrameBandCut l (run A u i) = run A u i) (u : Slots)
    (i : Component) :
    let D := fun a b => normAmp (flightFrameRestore c l b -
      vectorField (G.linearization y (flightFrameRestore c l a)))
    let w := fun a => (l:ℂ)^2 • V (run A a)
    ‖run A (rot O u) i - rot O (run A u) i‖ ≤
      ‖U‖ * ((Real.sqrt c.hbar)⁻¹ * (D (V (rot O u)) (w (rot O u)) + D (V u) (w u))) := by
  intro D w
  obtain ⟨Q,hQ,_⟩ := flight_frame_rotate_amplitude O
  have hVQ : V (rot O u) = Q (V u) :=
    Subtype.ext (frameRep_ext ((flight_frame_rotate_in hV O u).trans (hQ _).symm))
  let d := fun i => run A (rot O u) i - rot O (run A u) i
  let r := w (rot O u) - Q (w u)
  have hId (j : Component) : U r j = (l:ℂ)^2 • d j := by
    rw [show r = w (rot O u) - Q (w u) from rfl, map_sub, flight_frame_rotate_out hU O (hQ _)]
    simp only [w, map_smul, hA.screen hU hV, (flight_frame_rotate_linear O _ 0 _).2,
      Pi.sub_apply, Pi.smul_apply, d, smul_sub]
  have hRestore : ∀ j, flightFrameBandCut l (U r j) = U r j := by
    intro j
    rw [hId, map_smul]
    simp only [d,map_sub,hBand,flight_frame_rotate_band O hl (hBand u)]
  have hErr := flight_frame_rotate_error e G hg hy hG O hRad hQ hU hl (V u)
    (w u) (w (rot O u)) hRestore
  have hl' : 1 ≤ l := one_le_two.trans hl
  have hLe : ‖d i‖ ≤ ‖U r i‖ := by
    rw [hId, norm_smul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (zero_le_one.trans hl')]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hl')
  rw [hVQ]
  exact hLe.trans ((norm_le_pi_norm (U r) i).trans ((U.le_opNorm r).trans
    (mul_le_mul_of_nonneg_left hErr (norm_nonneg _))))

theorem flight_frame_free_covariant {c : Constants} {C : Chart c} {B : StationaryEnergy c}
    (e : Canonical.Evolution C) (G : PhaseGradient B) (hg : e.grad = G.grad)
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k))
    {t : E} {y : E → Amp} (hy : inBall e.radius (y t)) (hG : inBall G.radius (y t))
    (hRad : ∀ O : Rot, QG.Scalar.Laboratory.facePastRotateAmp O (y t) =ᵐ[volume] y t)
    (hHam : ∀ l, 2 ≤ l → FlightFrameHamiltonian (R t l))
    (hBand : ∀ l, 2 ≤ l → ∀ u i, flightFrameBandCut l (run (R t l) u i) = run (R t l) u i)
    (h : ∀ {v : E → ℝ → (Slots) → Slots},
      (∀ i, FlightFramePacket {t} (fun q l u => v q l u i)) →
      ∃ N : ℕ, ∃ C ≥ (1:ℝ), ∀ q ∈ ({t} : Set E), ∀ {l : ℝ}, 2 ≤ l →
      ∀ p : Space3, 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 → ∀ {u : Slots} {L : ℝ}, 0 ≤ L →
      (∀ i, FlightFrameMoment l p N (u i) L) →
      let w := (l:ℂ)^2 • V (run (R q l) (v q l u))
      normAmp (flightFrameRestore c l w -
        vectorField (G.linearization (y q) (flightFrameRestore c l (V (v q l u))))) ≤
        C*L*(l⁻¹)^42) :
    FlightFrameCovariant R t := by
  intro O v hv hRot i
  obtain ⟨N,C₁,hC₁,h₁⟩ := h (v := v) hv
  obtain ⟨m,C₂,hC₂,h₂⟩ := h (v := fun q l u => rot O (v q l u)) hRot
  refine ⟨max N m,‖U‖ * ((Real.sqrt c.hbar)⁻¹ * (C₂+C₁)),by positivity,?_⟩
  intro q hq l hl p hp hp' u L hL hu
  rw [Set.mem_singleton_iff] at hq
  subst q
  have h₁' := h₁ t (mem_singleton _) hl p hp hp' hL (u := u) (fun j => (hu j).lower (le_max_left ..))
  have h₂' := h₂ t (mem_singleton _) hl p hp hp' hL (u := u) (fun j => (hu j).lower (le_max_right ..))
  refine (compare_rotated e G hg hU hV hy hG O (hRad O) (hHam l hl) hl (hBand l hl)
    (v t l u) i).trans ?_
  have hSum := mul_le_mul_of_nonneg_left (add_le_add h₂' h₁')
    (inv_nonneg.mpr (Real.sqrt_nonneg c.hbar))
  exact (mul_le_mul_of_nonneg_left hSum (norm_nonneg U)).trans_eq (by ring)

end QG.Scalar.Fields
