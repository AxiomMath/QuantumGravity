import QG.Scalar.Fields.Flight.Optics.FlightPhysicalTests
import QG.Scalar.Measurements.NullFaces.Flux.FaceHalfDensity
import QG.Scalar.Measurements.NullFaces.Flux.FaceEnergySigma

/-! The signed incident pairing determined by the prescribed Ward read. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Null QG.Scalar.Laboratory
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Fields
open Barriers (modes)
open private facePosition_tendsto from QG.Scalar.Measurements.NullFaces.Flux.FaceEnergySigma

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

theorem faceEnergy_smooth_approx {positive : Bool} {d : ℝ}
    (hd : 0 < d) {G : Profile} (hG : energyDomain positive d G) :
    ∃ (F : ℕ → Profile) (s : ℕ → Finset ModeIndex) (hF : ∀ n, smoothList (F n) (Ioo 0 d)),
      (∀ n, Function.support (F n) ⊆ ↑(s n)) ∧
      Tendsto (fun n => faceEnergy (faceEnergyDomain_smooth (positive := positive) hd (hF n)))
        atTop (𝓝 (faceEnergy hG)) := by
  classical
  have hApprox (n : ℕ) := faceEnergy_core hd hG.1.1 hG.2.1 hG.2.2
    (ε := (1/((n:ℝ)+1))^2) (by positivity)
  choose F hFinite hF hError using hApprox
  refine ⟨F, fun n => (hFinite n).toFinset, hF, fun n => by simp, ?_⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) _ tendsto_one_div_add_atTop_nhds_zero_nat
  intro n
  apply le_of_sq_le_sq _ (by positivity)
  rw [dist_comm, faceEnergy_dist_sq hd]
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top (hError n).le

theorem stationWardPair {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {τ b C : ℝ} {z : Label} {χ : Test} {θ : Param}
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    (hd : Canonical.Regular e (stripHistory z τ)) :
    let D := P.realize hχ hz
    let hb := D.regular.2.2.2.2.2.2.1
    Strict D C true → FacePolarCertified D → StationConeControl D →
    ∀ W : StationEnergyFamily D true,
    (∀ J : StationCompactSource D, ∃ U : SeedMasterMove P hχ hz (W.A J.slab-W.R J.slab),
      W.read modes J.val = U.read modes) →
    ∀ T : Amp → FaceAffineL2 D.B, FlightWardRead P hχ hz T →
    ∀ (J : StationCompactSource D) (f : Amp), Annular f →
      (pairAmp f (W.incident J)).im = ⟪facePosition hb (W.read_energy modes J), T f⟫_ℝ := by
  intro D hb hStrict hCert hc W hMaster T hT J f hf
  obtain ⟨w, hw, K, R, A, hR, hA, hWard, V, hTest⟩ := hT f hf
  obtain ⟨g, M, _, hRead, hg, hDeriv⟩ := flight_modal_read P hχ hz hStrict hCert hR hA V modes
  obtain ⟨u, hSum⟩ := flight_affine_sum hb (Z := fun j => deriv (g j))
    (fun j s hs => (hDeriv j s hs).1.continuousAt.continuousWithinAt)
    (fun j s hs => (hDeriv j s hs).2.1)
  let hJ := W.read_energy modes J
  obtain ⟨F, s, hF, hSupport, hEnergy⟩ := faceEnergy_smooth_approx hb hJ
  let hDom (n : ℕ) := faceEnergyDomain_smooth (positive := true) hb (hF n)
  have hSmoothPairing (n : ℕ) : ⟪facePosition hb (hDom n),u⟫_ℝ =
      ⟪facePosition hb (hDom n),T f⟫_ℝ := by
    rw [← (hSum (hDom n)).tsum_eq, ← hTest (F n) (s n) (hF n) (hSupport n),
      tsum_eq_sum (s := s n)]
    · apply Finset.sum_congr rfl
      intro j _
      apply intervalIntegral.integral_congr_Ioo_of_le hb.le
      intro t ht
      exact congrArg (F n j t * ·)
        ((hRead j).eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2)).deriv_eq.symm
    · intro j hj
      have hZero : F n j = 0 := Function.notMem_support.mp fun h => hj (hSupport n h)
      simp [hZero]
  have hPosition := facePosition_tendsto hb hJ hDom hEnergy
  have hu : Tendsto (fun n => ⟪facePosition hb (hDom n),u⟫_ℝ) atTop
      (𝓝 ⟪facePosition hb hJ,u⟫_ℝ) := hPosition.inner tendsto_const_nhds
  have hTf : Tendsto (fun n => ⟪facePosition hb (hDom n),T f⟫_ℝ) atTop
      (𝓝 ⟪facePosition hb hJ,T f⟫_ℝ) := hPosition.inner tendsto_const_nhds
  have hPairing := tendsto_nhds_unique hu (hTf.congr fun n => (hSmoothPairing n).symm)
  obtain ⟨U, hU⟩ := hMaster J
  have hFlux := flight_green_flux P hχ hz hStrict hCert hc W J U hU hR hA V g hRead hg
    _ (hSum hJ)
  rw [hWard] at hFlux
  have hEquator := stationEquatorForm_probe (P.future_mem.1.trans P.future_mem.2) rfl hd W J w
  rw [hw, ← hFlux, hPairing] at hEquator
  exact (mul_left_cancel₀ (ne_of_gt (mul_pos two_pos c.quantum)) hEquator).symm

end QG.Scalar.Measurements.Stations
