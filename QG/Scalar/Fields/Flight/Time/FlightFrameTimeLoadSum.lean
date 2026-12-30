import QG.Scalar.Fields.Flight.Screen.FlightFramePhysicalRecovery
import QG.Scalar.Fields.Flight.Columns.FlightFrameLoadRead
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeReading

/-! The physical action load with an added single derivative source. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet
open QG.Geometry.Hamiltonian

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "Config" => Component ⊕ AuxiliarySlot
local notation "Index" => Component ⊕ ((Config) × Option Axis)
local notation "Data" => (Index) → FourierLp

theorem flight_frame_time_load_sum {c : Constants} (B : StationaryEnergy c) :
    ∃ δ > (0:ℝ), ∀ {y : Amp}, inBall B.radius y →
    SmoothEnergy y → xNorm 2 y ≤ δ →
    let z := flightFrameBase c y (B.lift y)
    let H := fderiv ℝ (fderiv ℝ B.A) (coordinates 2 y,B.w (coordinates 2 y))
    (∀ i j, Measurable (flightFrameJetEntry c z i j) ∧
      ∃ M : ℝ, ∀ x, ‖flightFrameJetEntry c z i j x‖ ≤ M) →
    ∀ (b : Auxiliary 2) (f : Data),
      (∀ j, ⇑(flightFrameSpatialRead (f j)) =ᵐ[volume] fun x => flightFrameJetData 0 (realizeAux b) x j) →
    ∀ (i : Config) (a : Axis) (g : FourierLp) (r : ℝ),
      let T := flightFrameLoad c z f + r • (Pi.single (.inr (i,some a)) g : Data)
      ∀ {v : Amp}, SmoothEnergy v → ∀ d : Auxiliary 2,
      let A := fun x => ∑ j, flightFrameSpatialRead (T j) x * flightFrameJetData v (realizeAux d) x j
      Integrable A ∧ (∫ x, A x) = H (0,b) (coordinates 2 v,d) +
        r * flightFrameTimeReading i a g (coordinates 2 v,d) := by
  obtain ⟨δ, hδ, hAction⟩ := flight_frame_stationary_action B
  refine ⟨δ, hδ, ?_⟩
  intro y hy hs hSmall z H hz b f hf i a g r T v hv d A
  let j₀ : Index := .inr (i,some a)
  let u : Data := Pi.single j₀ g
  let t := flightFrameLoad c z f
  let D := fun x => flightFrameJetData v (realizeAux d) x
  let F (x : Space3) := fderiv ℝ (fderiv ℝ (flightFrameLagrangian c)) (z x)
    (flightFrameVariation c 0 (realizeAux b) x) (flightFrameVariation c v (realizeAux d) x)
  let G (x : Space3) := flightFrameSpatialRead g x *
    partialD (Sum.elim (position v) (auxiliarySlot (realizeAux d)) i) a x
  obtain ⟨hFi, hF⟩ := hAction hy hs hSmall x_zero hv b d
  change Integrable F at hFi
  change H (coordinates 2 0,b) (coordinates 2 v,d) = ∫ x, F x at hF
  rw [coordinates_zero] at hF
  obtain ⟨_, _, hReading⟩ := flight_frame_time_reading i a
  obtain ⟨hGi, hG⟩ := (hReading g).2.2 hv d
  change Integrable G at hGi
  change (∫ x, G x) = flightFrameTimeReading i a g (coordinates 2 v,d) at hG
  have hRead := flight_frame_load_read (c := c) x_zero hf hz
  have hAdd (j : Index) : ⇑(flightFrameSpatialRead (T j)) =ᵐ[volume]
      fun x => flightFrameSpatialRead (t j) x + r * flightFrameSpatialRead (u j) x := by
    change ⇑(flightFrameSpatialRead (t j + r • u j)) =ᵐ[volume] _
    rw [map_add, map_smul]
    filter_upwards [Lp.coeFn_add (flightFrameSpatialRead (t j)) (r • flightFrameSpatialRead (u j)),
      Lp.coeFn_smul r (flightFrameSpatialRead (u j))] with x h₁ h₂
    simp only [h₁, Pi.add_apply, h₂, Pi.smul_apply, smul_eq_mul]
  have hZero : ⇑(0 : PhysicalL2) =ᵐ[volume] (0 : Space3 → ℝ) := Lp.coeFn_zero ℝ 2 volume
  have hSplit : A =ᵐ[volume] fun x => F x + r * G x := by
    filter_upwards [ae_all_iff.mpr hAdd, hRead, hZero] with x hxAdd hxRead hxZero
    have hBase : (∑ j, flightFrameSpatialRead (t j) x * D x j) = F x := by
      simp only [t, hxRead]
      exact (flight_frame_jet_total _ c hv d x).symm
    have hSource : (∑ j, flightFrameSpatialRead (u j) x * D x j) = G x := by
      rw [Finset.sum_eq_single_of_mem j₀ (Finset.mem_univ j₀)]
      · rw [show u j₀ = g by simp [u]]
        have hSlot : D x j₀ =
            partialD (Sum.elim (position v) (auxiliarySlot (realizeAux d)) i) a x := by
          cases i <;> rfl
        rw [hSlot]
      · intro j _ hj
        rw [show u j = 0 by simp [u, hj], map_zero, hxZero, Pi.zero_apply, zero_mul]
    change (∑ j, flightFrameSpatialRead (T j) x * D x j) = _
    simp only [hxAdd, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hBase, hSource]
  refine ⟨(hFi.add (hGi.const_mul r)).congr hSplit.symm, ?_⟩
  rw [integral_congr_ae hSplit, integral_add hFi (hGi.const_mul r), integral_const_mul, ← hF, hG]

end QG.Scalar.Fields
