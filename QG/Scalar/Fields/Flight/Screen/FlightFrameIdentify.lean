import QG.Scalar.Fields.Flight.Screen.FlightFrameSymbol
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingProjectedSeries

noncomputable section

open Filter MeasureTheory Set
open scoped Matrix SchwartzMap

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option synthInstance.maxSize 4096

local notation "Phase" => Space3 × Space3

theorem flight_frame_identify {l Δ K : ℝ} {n r : ℕ} {S : ℕ × ℕ → ℝ}
    {y p : ℝ → Space3} {F : ℝ → Phase → ℂ} {G : ℝ → Component → Component → Phase → ℂ}
    {Z : ℝ → Matrix (Fin 3) (Fin 3) ℂ} {z : Amp} {u : ℕ → Component → MvPolynomial (Fin 3) ℂ}
    {f₀ : Component → 𝓢(Space3, ℂ)} {q : ℝ → ℕ → Component → MvPolynomial (Fin 3) ℂ}
    {m w : ℝ → amplitudeSpace} (hl : 1 ≤ l)
    (h : PilotGrazingSeriesEvolution l Δ K n r S y p F G Z z u f₀ q m w)
    {t : ℝ} (ht : |t| < Δ)
    (hF : (F t).HasTemperateGrowth) (hG : ∀ a b, (G t a b).HasTemperateGrowth) :
    HasDerivAt m (w t) t ∧ FlightFrameSeries (2*r) S l (y t) (p t) (frameRep (m t).val) ∧
      ∃ A : amplitudeSpace, FlightFrameSymbol (2*r) S l (y t) (p t) (F t) (G t) (m t) A ∧
        ‖Complex.I • w t - A‖ ≤ K*(l⁻¹)^(2*r+1) ∧ ‖Complex.I • w t - A‖ ≤ K*(l⁻¹)^10 := by
  have hTime : t ∈ Ioo (-Δ) Δ := abs_lt.mp ht
  have hScalar := h.2.1 t (Ioo_subset_Icc_self hTime)
  obtain ⟨hDeriv, A, g, f, D, hError, hError10, hg, hf, hFourier, hLeft,
    hm, _, hmScreen, hAScreen, _⟩ := h.2.2 t hTime
  let u := fun a => (f a).toLp 2 volume
  let d := fun a => (D a).toLp 2 volume
  have hProject (v : amplitudeSpace) (b : Component → 𝓢(Space3, ℂ))
      (hv : ∀ᵐ k ∂volume, frameRep v.val k =
        radialMeshFibreProjection k (fun a => faceFlatComplexFourier (b a) k)) :
      v = flightFrameProject (fun a => (b a).toLp 2 volume) := by
    have hScreen := (flight_grazing_project.choose_spec.2.2.2
      (fun a => (b a).toLp 2 volume) b (fun a => (b a).coeFn_toLp 2 volume)).1
    apply Subtype.ext
    apply frameRep_ext
    filter_upwards [hv, hScreen] with k hk hs
    exact hk.trans hs.symm
  refine ⟨hDeriv, ⟨hm, Z t, q t, g, f, hScalar, hg, hf, hmScreen⟩,
    A, ⟨Z t, q t, g, u, d, hScalar, hg, ?_, ?_, hProject _ f hmScreen,
      hProject _ D hAScreen⟩, hError, hError10⟩
  · intro a
    exact ((f a).coeFn_toLp 2 volume).trans (Eventually.of_forall (hf a))
  · intro a
    refine ((D a).coeFn_toLp 2 volume).trans (Eventually.of_forall fun x => ?_)
    rw [hLeft]
    exact pilotGrazingSymbolAction (zero_lt_one.trans_le hl) (y t) (p t)
      (F t) (G t) hF hG (2*r) g f hFourier a x

end QG.Scalar.Fields
