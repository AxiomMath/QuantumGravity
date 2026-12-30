import QG.Scalar.Fields.Flight.Columns.FlightFrameLoads
import QG.Scalar.Fields.Flight.Columns.FlightFrameAuxPrice
import QG.Scalar.Fields.Flight.Columns.FlightFrameFreePrice
import QG.Scalar.Fields.Flight.Columns.FlightFrameFlux

/-! Elimination of the auxiliary and free weak tests by the
coefficient errors. Neither constant depends on the fluxes. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open scoped SchwartzMap

local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)
local notation "Flux" => 𝓢(Space3, ℝ)
local notation "Gauge" => (Flux) × (Axis → Flux) × (Axis → Axis → Flux)

open private variation_zero from QG.Scalar.Geometry.Dirichlet.PerturbNearby
open private tangent_vectorField_smooth from QG.Scalar.Geometry.Flow.TangentLaws

private theorem remove_load {f h g : Function3} (hg : Integrable g) (hz : (∫ x, g x) = 0)
    (he : ∀ x, f x - g x = h x) :
    |∫ x, f x| ≤ |∫ x, h x| := by
  by_cases hf : Integrable f
  · rw [show h = fun x => f x - g x from (funext he).symm,integral_sub hf hg,hz,sub_zero]
  · rw [integral_undef hf,abs_zero]
    exact abs_nonneg _

private theorem test_aux_load :
    ∃ C ≥ (1:ℝ), ∀ {L : ℝ}, 0 ≤ L →
    ∀ {T : Space3 → (Jet) →L[ℝ] ℝ}, FlightFrameAuxLoad T L →
    ∀ c : Constants, ∀ d : TestAux, compactAux d →
    |∫ x, T x (flightFrameVariation c 0 (testAux d) x)| ≤ C * L * dirichlet (testAux d) := by
  obtain ⟨C,hC,price⟩ := flight_frame_aux_price
  refine ⟨C,hC,?_⟩
  intro L hL T load c d hd
  obtain ⟨D,f,g,hf,hfl,hg,hgl,hx⟩ := load
  let A (x : Space3) := (T x).comp flightFrameAuxJet
  let q (i : AuxiliarySlot) (x : Space3) := A x (Pi.single (.inl i) 1) - ∑ k, partialD (D i k) k x
  let a (i : AuxiliarySlot) (k : Axis) (x : Space3) := A x (Pi.single (.inr (i,k)) 1) - D i k x
  have hPrice := price hL (q := q) (a := a) hf hfl hg hgl hx d hd
  obtain ⟨hi,hz⟩ := flight_frame_flux x_zero d hd (auxiliarySlot (testAux d))
    (fun i => .inr ⟨i,rfl⟩) D
  refine (remove_load hi hz ?_).trans hPrice
  intro x
  rw [flightFrameVariation,flight_frame_aux_read]
  simp only [q,a,A,sub_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  ring

private theorem test_free_load :
    ∃ C ≥ (1:ℝ), ∀ {L : ℝ}, 0 ≤ L → ∀ {c : Constants} {T : Space3 → (Jet) →L[ℝ] ℝ} {W : Amp},
    FlightFrameFreeLoad c T W L →
    ∀ w : Amp, SmoothEnergy w → let z := vectorField w
    |∫ x, flightFramePairing W z x + T x (flightFrameVariation c z 0 x)| ≤
      C * L * (xNorm 2 z + xNorm 3 w) := by
  obtain ⟨C,hC,price⟩ := flight_frame_free_price
  refine ⟨C,hC,?_⟩
  intro L hL c T W load w hw z
  obtain ⟨D,u,v,g,hg,hgl,hx⟩ := load
  let A (x : Space3) := (T x).comp (flightFrameFreeJet c)
  let q (i : Component) (x : Space3) := A x (Pi.single i 1,0,0) + velocity W i x -
    (∑ k, partialD (D i k) k x) - flightFrameGauge u.1 u.2.1 u.2.2 i x
  let p (i : Component) (x : Space3) := A x (0,Pi.single i 1,0) - position W i x -
    flightFrameGauge v.1 v.2.1 v.2.2 i x
  let a (i : Component) (k : Axis) (x : Space3) :=
    A x (0,0,Pi.single k (Pi.single i 1)) - D i k x
  have hPrice := price hL (q := q) (p := p) (a := a) hg hgl hx hw
  have hs : SmoothEnergy z := tangent_vectorField_smooth hw
  obtain ⟨hu,hu₀⟩ := flight_frame_gauge hs (.inl rfl) u.1 u.2.1 u.2.2
  obtain ⟨hv,hv₀⟩ := flight_frame_gauge hs (.inr rfl) v.1 v.2.1 v.2.2
  have hc : compactAux (0 : TestAux) := variation_zero
  obtain ⟨hd,hd₀⟩ := flight_frame_flux hs 0 hc (position z) (fun i => .inl ⟨i,.inl rfl⟩) D
  have add {a b : Function3} (ha : Integrable a) (hb : Integrable b)
      (ha₀ : (∫ x, a x) = 0) (hb₀ : (∫ x, b x) = 0) :
      (∫ x, a x + b x) = 0 := by rw [integral_add ha hb,ha₀,hb₀,zero_add]
  refine (remove_load (hd.add (hu.add hv)) (add hd (hu.add hv) hd₀ (add hu hv hu₀ hv₀)) ?_).trans
    hPrice
  intro x
  rw [flightFrameVariation,flight_frame_free_read _ c hs]
  simp only [flightFramePairing,q,p,a,A,z,Pi.add_apply,sub_mul,add_mul,Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  ring

theorem flight_frame_load_tests :
    ∃ C ≥ (1:ℝ), ∀ {L : ℝ}, 0 ≤ L → ∀ {c : Constants} {y : Amp} {p : Aux} {v W : Amp},
    FlightFrameResidual c y p v W L →
    ∃ a : Auxiliary 2, let H := flightFrameResponse c y p v (realizeAux a)
      (∀ d : TestAux, compactAux d →
        |∫ x, H 0 (testAux d) x| ≤ C * L * dirichlet (testAux d)) ∧
      (∀ w : Amp, SmoothEnergy w → let z := vectorField w
        |∫ x, flightFramePairing W z x + H z 0 x| ≤ C * L * (xNorm 2 z + xNorm 3 w)) := by
  obtain ⟨A,hA,aux⟩ := test_aux_load
  obtain ⟨B,_,free⟩ := test_free_load
  refine ⟨max A B,hA.trans (le_max_left ..),?_⟩
  intro L hL c y p v W h
  obtain ⟨a,hAux,hFree⟩ := h
  refine ⟨a,fun d hd => (aux hL hAux c d hd).trans ?_,fun w hw => (free hL hFree w hw).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..) hL)
      (Real.sqrt_nonneg _)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) hL)
      (add_nonneg (xNorm_nonneg _ _) (xNorm_nonneg _ _))

end QG.Scalar.Fields
