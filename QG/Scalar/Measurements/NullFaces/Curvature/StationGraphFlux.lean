import QG.Scalar.Measurements.NullFaces.Curvature.SeedStokesLimit
import QG.Scalar.Measurements.NullFaces.Curvature.SeedKomarMoveSeed
import QG.Scalar.Measurements.Stations.Rays.StationIncidentSource

/-! Original and moved cone fluxes for the signed fields of the incident map. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff Topology NNReal ENNReal

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical.Null QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b : ℝ} {z : Label} {D : Diamond e b z} {positive : Bool}

open QG.Boson QG.Scalar.Fields QG.Scalar.Geometry
open scoped InnerProductSpace Matrix.Norms.Frobenius

variable {C τ : ℝ} {χ : Test} {θ : Param} {H : Harmonics}

open Metric

def stationGraphFlux (D : Diamond e b z) (T : ℝ → ℝ) (u v : Source) (δ : ℝ) : ℝ :=
  ∫ y in ball (0 : Space3) b \ ball 0 δ, seedKomarGraphDensity (fun x => T ‖x‖)
    (einsteinScalarLagrangeCurrent c D.g D.field u v) y

def stationGraphCharge (D : Diamond e b z) (T : ℝ → ℝ) (w : Source) (X : Four → Four) : ℝ → ℝ :=
  seedKomarGraphCharge (fun y => T ‖y‖) (faceKomarCutDensity c D.g D.field w X)

/-- The ordered Legendre pairing at the equator of the signed slab. -/
def stationEquatorForm (D : Diamond e b z) (v u : Source) : ℝ :=
  fullCanonicalForm (fun y => boundaryLegendreDirection c D.g D.field v (0,y))
    (fun y => boundaryLegendreDirection c D.g D.field u (0,y))

theorem stationEquatorForm_incident (U : StationEnergyFamily D positive)
    (J K : StationCompactSource D) :
    stationEquatorForm D (U.A K.slab-U.R K.slab) (U.A J.slab-U.R J.slab) =
      -(2*c.hbar*(pairAmp (U.incident J) (U.incident K)).im) := by
  rw [stationEquatorForm, fullCanonicalForm_skew, U.pair]
  rfl

private theorem stationGraphFlux_swap (D : Diamond e b z) (T : ℝ → ℝ) (u v : Source) (δ : ℝ) :
    stationGraphFlux D T u v δ = -stationGraphFlux D T v u δ := by
  have h (i : Index) (p : Four) : einsteinScalarLagrangeCurrent c D.g D.field u v i p =
      -einsteinScalarLagrangeCurrent c D.g D.field v u i p := by
    unfold einsteinScalarLagrangeCurrent
    exact (neg_sub _ _).symm
  rw [stationGraphFlux,stationGraphFlux,← integral_neg]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    simp only [seedKomarGraphDensity,h,mul_neg,Finset.sum_neg_distrib]
    abel

/-- One compact source fixes the exterior zero germ. The second signed
Green difference may be an arbitrary homogeneous probe. -/
theorem stationGraphFlux_signed (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    StationConeControl D → ∀ {Ju Ru Au Jv Rv Av : Source}, completeIn D Ju →
    Green c D.g D.field D.slab Ju Ru true → Green c D.g D.field D.slab Ju Au false →
    Green c D.g D.field D.slab Jv Rv true → Green c D.g D.field D.slab Jv Av false →
    let u := Au-Ru
    let v := Av-Rv
    ∃ (V : Set ℝ) (T : ℝ → ℝ), IsOpen V ∧ Icc 0 b ⊆ V ∧ ContDiffOn ℝ ∞ T V ∧
      MapsTo T V D.slab ∧ T 0 = D.future ∧ T b = 0 ∧
      (∀ r ∈ Icc 0 b, T r ∈ Icc 0 D.future ∧ ∃ s ∈ Icc 0 D.rim, D.q (0,s) = (T r,r)) ∧
      (∀ s ∈ Icc 0 D.rim, (D.q (0,s)).2 ∈ Icc 0 b ∧ T (D.q (0,s)).2 = (D.q (0,s)).1) ∧
      Tendsto (stationGraphFlux D T u v) (𝓝[>] 0)
        (𝓝 (stationEquatorForm D v u)) ∧
      ∀ Xs Xc : Four → Four,
        let u' := movePoints D.g D.field u Xs
        let v' := movePoints D.g D.field v Xc
        polarGauge D.q D.patch Xs u' → polarGauge D.q D.patch Xc v' →
        ∀ δ ∈ Ioc 0 b, stationGraphFlux D T u' v' δ = stationGraphFlux D T u v δ +
          (stationGraphCharge D T u Xc b - stationGraphCharge D T u Xc δ) -
          (stationGraphCharge D T v' Xs b - stationGraphCharge D T v' Xs δ) := by
  intro D hCone Ju Ru Au Jv Rv Av hJ hRu hAu hRv hAv u v
  obtain ⟨V,T,hV,hB,hT,hSlab,hTip,hRim,hGraph,hRev,hΩ,_,_,ht⟩ :=
    P.signedGreen_puncturedStokes_right hχ hz hCone hJ hRv hAv hRu hAu
  refine ⟨V,T,hV,hB,hT,hSlab,hTip,hRim,hGraph,hRev,?_,?_⟩
  · unfold stationEquatorForm
    rw [hΩ]
    exact ht.neg.congr fun δ => (stationGraphFlux_swap D T u v δ).symm
  · intro Xs Xc u' v' hs hc δ hδ
    have h := P.signedGreen_twoGauges_graph_endpoints hχ hz hRu hAu hRv hAv
      hs hc hV hB (hT.of_le (by simp)) hGraph hδ.1 hδ.2 1
    simp only [one_mul] at h
    exact h

/-- One graph realizes the amplitude pairing and the two ordered gauge moves.
The subtracted charge of the first move tests the already moved second field. -/
theorem stationGraphFlux_incident (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    StationConeControl D → ∀ (U : StationEnergyFamily D positive) (J K : StationCompactSource D),
    let u := U.A J.slab - U.R J.slab
    let v := U.A K.slab - U.R K.slab
    ∃ (V : Set ℝ) (T : ℝ → ℝ), IsOpen V ∧ Icc 0 b ⊆ V ∧ ContDiffOn ℝ ∞ T V ∧
      MapsTo T V D.slab ∧ T 0 = D.future ∧ T b = 0 ∧
      (∀ r ∈ Icc 0 b, T r ∈ Icc 0 D.future ∧ ∃ s ∈ Icc 0 D.rim, D.q (0,s) = (T r,r)) ∧
      (∀ s ∈ Icc 0 D.rim, (D.q (0,s)).2 ∈ Icc 0 b ∧ T (D.q (0,s)).2 = (D.q (0,s)).1) ∧
      Tendsto (stationGraphFlux D T u v) (𝓝[>] 0)
        (𝓝 (-(2*c.hbar*(pairAmp (U.incident J) (U.incident K)).im))) ∧
      ∀ Xs Xc : Four → Four,
        let u' := movePoints D.g D.field u Xs
        let v' := movePoints D.g D.field v Xc
        polarGauge D.q D.patch Xs u' → polarGauge D.q D.patch Xc v' →
        ∀ δ ∈ Ioc 0 b, stationGraphFlux D T u' v' δ = stationGraphFlux D T u v δ +
          (stationGraphCharge D T u Xc b - stationGraphCharge D T u Xc δ) -
          (stationGraphCharge D T v' Xs b - stationGraphCharge D T v' Xs δ) := by
  intro D hc U J K
  obtain ⟨hRu,hAu,_⟩ := U.green J.slab
  obtain ⟨hRv,hAv,_⟩ := U.green K.slab
  have h := stationGraphFlux_signed P hχ hz hc J.property hRu hAu hRv hAv
  rw [← stationEquatorForm_incident U J K]
  exact h

end QG.Scalar.Measurements.Stations
