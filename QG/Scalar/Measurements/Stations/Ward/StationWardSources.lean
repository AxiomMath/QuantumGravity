import QG.Scalar.Measurements.Stations.Ward.StationWardPrices
import QG.Scalar.Measurements.Stations.Ward.StationWardPair
import QG.Scalar.Measurements.NullFaces.Curvature.StationMasterDensity
import QG.Scalar.Measurements.NullFaces.Flux.StationIncidentPairing
import QG.Scalar.Fields.Flight.Optics.FlightConeTransport

/-! Realize the given affine density on the signed family and pass its skew pairing to energy data. -/

noncomputable section

open Filter Metric MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped ContDiff Topology InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.Canonical.Null QG.Scalar.Laboratory Fields
open Barriers (modes)
open private facePosition_tendsto from QG.Scalar.Measurements.NullFaces.Flux.FaceEnergySigma
open private toEnergy_toAmp amplitude_ae X_zero_iff from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {d M : ℝ} {T : Amp → FaceAffineL2 d}

/-- Two upper bounds on the given annular probes, tested only on smooth
finite lists. The first test sees the actual energy of the input. -/
def StationWardPrice (c : Constants) {d : ℝ} (hd : 0 < d)
    (T : Amp → FaceAffineL2 d) (M : ℝ) : Prop :=
  ∀ (G : Profile) (s : Finset ModeIndex) (hG : smoothList G (Ioo 0 d)),
    Function.support G ⊆ ↑s → ∀ f, Annular f →
    let h := faceEnergyDomain_smooth (positive := true) hd hG
    |⟪facePosition hd h,T f⟫_ℝ| ≤ M * ‖faceEnergy h‖ * normAmp (toEnergy c f) ∧
    |⟪facePosition hd h,T (toEnergy c f)⟫_ℝ| ≤ M * ‖faceEnergy h‖ * normAmp f

private theorem wardPrice_limit (hd : 0 < d) (price : StationWardPrice c hd T M)
    (G : Profile) (hG : energyDomain true d G) (f : Amp) (hf : Annular f) :
    |⟪facePosition hd hG,T f⟫_ℝ| ≤ M * ‖faceEnergy hG‖ * normAmp (toEnergy c f) ∧
    |⟪facePosition hd hG,T (toEnergy c f)⟫_ℝ| ≤ M * ‖faceEnergy hG‖ * normAmp f := by
  obtain ⟨F,s,hF,hs,lim⟩ := faceEnergy_smooth_approx hd hG
  let he (n : ℕ) := faceEnergyDomain_smooth (positive := true) hd (hF n)
  have pos := facePosition_tendsto hd hG he lim
  have bound (n : ℕ) := price _ _ (hF n) (hs n) f hf
  exact ⟨le_of_tendsto_of_tendsto'
      (pos.inner (𝕜 := ℝ) (tendsto_const_nhds (x := T f))).abs
      ((lim.norm.const_mul M).mul_const _) (fun n => (bound n).1),
    le_of_tendsto_of_tendsto'
      (pos.inner (𝕜 := ℝ) (tendsto_const_nhds (x := T (toEnergy c f)))).abs
      ((lim.norm.const_mul M).mul_const _) (fun n => (bound n).2)⟩

/-- The original diamond supplies the signs, energy density and CCR.
The bounds can use the wide chart at the same physical affine endpoint. -/
theorem stationWardSources {b τ C : ℝ} {z : Label} {χ : Test} {θ : Param}
    {D : Diamond e b z} {hχ : Completion χ} {H : Amp → FaceAffineL2 D.B}
    (hH : FlightWardOn D hχ θ τ H)
    (hReg : Canonical.Regular e (stripHistory z τ)) (strict : Strict D C true)
    (cert : FacePolarCertified D) (control : StationConeControl D)
    (E : StationEquatorFamily D)
    (hd : 0 < d) (length : D.B = d) (same : HEq H T)
    (hM : 0 ≤ M) (price : StationWardPrice c hd T M) :
    ∃ u : Profile → Amp, (∀ G, ∀ hG : energyDomain true d G,
      Amplitude (u G) ∧ Amplitude (toEnergy c (u G)) ∧
      normAmp (toEnergy c (u G)) ≤ M * ‖faceEnergy hG‖ ∧
      ∀ f, Annular f → (pairAmp f (u G)).im = ⟪facePosition hd hG,T f⟫_ℝ) ∧
      ∀ G, energyDomain true d G → ∀ F, energyDomain true d F →
        2 * (pairAmp (u G) (u F)).im = faceSigma d G F := by
  subst d
  cases eq_of_heq same
  rcases hH with ⟨P,hz,rfl,ward⟩
  obtain ⟨W,V,_,hV,dense⟩ := stationMaster_density P hχ hz strict (by simp) cert control E
  have pair := stationWardPair P hχ hz hReg strict cert control W
    (fun J => ⟨V J,hV J modes⟩) H ward
  have skew := stationIncident_pairing P hχ hz strict (by simp) cert control W
  have weight (J : StationCompactSource (P.realize hχ hz)) :
      Amplitude (toEnergy c (W.incident J)) := by
    apply amplitude_ae (amplitude_neg ((X_zero_iff _).mp ((W.core J.slab).1 0)))
    filter_upwards [toEnergy_toAmp c (W.v J.slab)] with k hk
    change -W.v J.slab k = Real.sqrt (c.hbar * ‖k‖) • (-toAmp c (W.v J.slab) k)
    rw [smul_neg]
    exact congrArg Neg.neg hk.symm
  refine stationWardPrices hd hM (W.read_energy modes) W.incident_valid weight
    ?_ skew H pair (wardPrice_limit hd price)
  intro G hG ε hε
  obtain ⟨J,hJ,he⟩ := dense modes G hG ε hε
  exact ⟨⟨J,hJ⟩,he⟩

end QG.Scalar.Measurements.Stations
