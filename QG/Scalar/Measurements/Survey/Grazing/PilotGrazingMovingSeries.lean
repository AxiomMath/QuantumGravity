import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingMovingHamilton
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingProjectedSeries

/-! The signed hierarchy at an arbitrary prescribed order of the physical launch. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Set Metric MeasureTheory ScalarModel ScalarModel.Null QG.Scalar.Laboratory Canonical.Stations
open Geometry.Dirichlet (StationaryEnergy)
open scoped SchwartzMap Matrix

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

local notation "Mat" => Matrix (Fin 3) (Fin 3) ℂ
local notation "Phase" => Space3 × Space3
local notation "Poly" => MvPolynomial (Fin 3) ℂ

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param} {B : SeedBox e hχ b τ center}

/-- Use the expansion supplied by `flight_frame_grazing`. The common
interval precedes the order, the symbol bounds and the resolution.
The moving chart is available before the lower symbol is specified. -/
theorem SeedPilotAnnulus.movingSeries (J : SeedPilotAnnulus B) (hτ : 0 < τ)
    {H : Harmonics} {C : ℝ} (V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse H (B.D θ) true C)
    {I : Band} (hI : I.B ≤ 7*b/8)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    (small : Bool := false) :
    ∃ Δ₀ ∈ Ioc 0 (min J.T τ), ∃ d > (0:ℝ), ∃ R ≥ (1:ℝ), ∃ T : ℕ → ℝ, (∀ n, 0 ≤ T n) ∧
    ∀ Δ ∈ Ioc 0 Δ₀, ∀ n r : ℕ, 16 ≤ r →
    ∀ {P₀ P₁ c' : ℝ}, 1 ≤ P₀ → 1 ≤ P₁ → 0 < c' →
    ∀ (order : ℕ → ℕ) (U : ℕ → ℝ), (∀ n, 0 ≤ U n) →
    ∃ K ≥ (1:ℝ), ∃ S : ℕ × ℕ → ℝ, (∀ i, 0 ≤ S i) ∧
    ∀ θ ∈ closedBall center B.r, ∀ t₀ ∈ Ioc 0 Δ, ∀ y p : ℝ → Space3,
    ScalarModel.Stations.ray (B.D θ).g 0 t₀ y p →
    (∀ t ∈ Icc 0 t₀, ‖y t‖ ∈ Ioo J.lo J.hi ∧ 1/2 ≤ ‖p t‖ ∧ ‖p t‖ ≤ 2) →
    ∃ (Y P : ℝ → Space3) (F : ℝ → Phase → ℂ) (Z : ℝ → Mat),
      EqOn Y y (Icc 0 t₀) ∧ EqOn P p (Icc 0 t₀) ∧
      ScalarModel.Stations.ray (B.D θ).g (-Δ) Δ Y P ∧
      (∀ t ∈ Icc (-Δ) Δ, ‖Y t‖ ∈ Ioo (J.lo/2) (2*J.hi) ∧ ‖P t‖ ∈ Ioo (1/4:ℝ) 4 ∧
        ∀ v ∈ ball (0:Phase) d, F t v =
          (ScalarModel.Stations.coneFrequency (B.D θ).g t (Y t+v.1) (P t+v.2) : ℂ)) ∧
      Z 0 = Complex.I • 1 ∧
      ∀ {l : ℝ}, 1 ≤ l → ∀ (z : Amp) (u : ℕ → Component → Poly) (f₀ : Component → 𝓢(Space3, ℂ)),
      (∀ i, u i sc = 0) →
      (∀ i ≤ 2*r, ∀ a, (u i a).totalDegree ≤ n+i*(2*r+2) ∧
        ∀ h, ‖AddMonoidAlgebra.coeff (u i a) h‖ ≤ P₀) →
      (∀ a x, f₀ a x = pilotGrazingSeries l (y 0) (p 0) (Complex.I • (1 : Mat)) u (2*r) a x) →
      (∀ a, (∫ k, ((1+‖k‖/l^2)^1 * ‖z k a - faceFlatComplexFourier (f₀ a) k‖)^2) ≤ (P₁*(l⁻¹)^r)^2) →
      ∀ G : ℝ → Component → Component → Phase → ℂ,
      (∀ a b i, ContinuousOn (fun t => iteratedFDeriv ℝ i (G t a b) 0) (Icc (-Δ) Δ)) →
      (∀ t ∈ Icc (-Δ) Δ, ∀ a b, PilotGrazingSymbolBounds l c' (2*r) 0 order U (G t a b)) →
      (∀ t ∈ Icc (-Δ) Δ, ∀ a, a ≠ sc → PilotGrazingCentralEntry small l (G t sc a 0)) →
      (∀ t ∈ Icc (-Δ) Δ, PilotGrazingSymbolBounds l c' (2*r) 2 order (T+U) (F t) ∧
        (Z t)ᵀ = Z t ∧ (∀ i j, ‖Z t i j‖ ≤ R) ∧
        ∀ x : Space3, (1/2:ℝ)*‖x‖^2 ≤ grazingGaussianImag (Z t) x) ∧
      ∃ q m w, PilotGrazingSeriesEvolution l Δ K n r S Y P F G Z z u f₀ q m w := by
  obtain ⟨Δ₀,hΔ₀,R,hR,d,hd,T,hT,moving⟩ := J.movingHamilton hτ V hI E hLift hRadius
  refine ⟨Δ₀,hΔ₀,d,hd,R,hR,T,hT,?_⟩
  intro Δ hΔ n r hr P₀ P₁ c' hP₀ hP₁ hc order U hU
  have hTU (i : ℕ) : 0 ≤ (T+U) i := add_nonneg (hT i) (hU i)
  have hR' : R ≤ max R P₀ := le_max_left ..
  have hP' : P₀ ≤ max R P₀ := le_max_right ..
  obtain ⟨K,hK,S,hS,solve⟩ :=
    pilotGrazingProjectedSeries n r hr hc (hP₀.trans hP') hP₁ hΔ.1 order (T+U) hTU small
  refine ⟨K,hK,S,hS,?_⟩
  intro θ hθ t₀ ht₀ y p ray strip
  obtain ⟨Y,P,v,w,F,A,D,C',Z,hY,hP,hRay,hChart,hZ,hMatrices,lower⟩ :=
    moving Δ hΔ θ hθ t₀ ht₀ y p ray strip
  refine ⟨Y,P,F,Z,hY,hP,hRay,hChart,hZ,?_⟩
  intro l hl z u f₀ hsc hu hf hError G hCont hG hRow
  obtain ⟨hConst,hCoeff,hData⟩ := lower hl (2*r) order U hU G hCont hG
  refine ⟨?_,solve hl Y P v w F G A D C' Z hZ ?_ hMatrices hConst hCoeff ?_ hRow
    z u f₀ (hsc 0) ?_ ?_ hError⟩
  · intro t ht
    obtain ⟨_,_,hF,_,_,_,symm,entries,_,imag⟩ := hData t ht
    exact ⟨hF,symm,fun i j => (entries i j).2.2,imag⟩
  · intro t ht
    exact ⟨(hChart t ht).2.1.1.le,(hChart t ht).2.1.2.le⟩
  · intro t ht
    obtain ⟨hy,hp,hF,hG',jets,symC,symZ,bounds,deriv,imag⟩ := hData t ht
    refine ⟨hy,hp,hF,hG',jets,symC,symZ,fun i j => ?_,deriv,imag⟩
    exact ⟨(bounds i j).1.trans hR',(bounds i j).2.1.trans hR',(bounds i j).2.2.trans hR'⟩
  · exact fun i hi a => ⟨(hu i hi a).1,fun h => ((hu i hi a).2 h).trans hP'⟩
  · have h0 : (0:ℝ) ∈ Icc 0 t₀ := ⟨le_rfl,ht₀.1.le⟩
    rw [hY h0,hP h0]
    exact hf

end QG.Scalar.Measurements.Stations
