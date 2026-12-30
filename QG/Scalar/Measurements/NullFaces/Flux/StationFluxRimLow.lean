import QG.Scalar.Measurements.NullFaces.Flux.StationFluxRimLowDipole
import QG.Scalar.Measurements.NullFaces.Flux.StationFluxLow
import QG.Scalar.Measurements.NullFaces.Flux.StationFluxShear
import QG.Scalar.Measurements.NullFaces.Flux.SeedVacuumEnergyRim

/-! The low scalar flux on the original signed Green solutions, including the literal rim. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param Duo ModeIndex QuotientPoint angular Dlow movePoints)
open QG.Canonical.Null (Diamond Bondi Strict completeIn polarGauge rawEven φr φu c₁ lowW)
open QG.Scalar.Barriers (modes)
open scoped Topology

namespace QG.Scalar.Laboratory

open private stationFluxRimLow_weight_dipole SeedDiamondRawInputs.signedGreen_stationFluxRimLow_dipole
  from QG.Scalar.Measurements.NullFaces.Flux.StationFluxRimLowDipole
open private seedPhysicalAffineRead_eval from QG.Scalar.Measurements.NullFaces.MasterFields.SeedPhysicalPolarRead
open private stationFluxLowRead_div from QG.Scalar.Measurements.NullFaces.Flux.StationFluxLowRead
open private stationFluxLow_eqOn_skew from QG.Scalar.Measurements.NullFaces.Flux.StationFluxLowWronskian
open private vacuumEnergy_low_read vacuumEnergy_scalar_derivs from
  QG.Scalar.Measurements.NullFaces.Flux.SeedVacuumEnergyRim
open private SeedDiamondRawInputs.lowFace_coefficients from QG.Scalar.Measurements.NullFaces.Charts.SeedLowFaceInverse

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b B : ℝ} {χ : Test} {θ : Param}

private theorem stationFluxRimLow_integral_congr {r : ℝ} {f g F G : ℝ → ℝ}
    (hF : EqOn f F (Ioc 0 r)) (hG : EqOn g G (Ioc 0 r)) :
    (∫ s in Ioc 0 r, stationFluxLowSkew f g s) =
      ∫ s in Ioc 0 r, stationFluxLowSkew F G s := by
  rw [integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo (stationFluxLow_eqOn_skew hF hG)

private theorem stationFluxRimLow_positive_read (D : Diamond e b z)
    (h u : Source) (Y : ModeIndex → ℝ → Duo) {j : ModeIndex}
    (hs : j.type = .scalar) (hj : j.degree < 2) :
    EqOn (fun r => Real.sqrt c.hbar * seedPhysicalAffineRead D modes h u Y j (D.affine r))
      (stationFluxLowRead D true modes u j) (Ioc 0 D.rim) := by
  intro r hr
  have hDiv := stationFluxLowRead_div D (H := modes) (v := u) true j r
  have hRead : seedPhysicalAffineRead D modes h u Y j (D.affine r) =
      stationFluxLowRead D true modes u j r / Real.sqrt c.hbar := by
    rw [seedPhysicalAffineRead_eval D modes h u Y j hr,ite_eq_right (by simp [hs]),
      ite_eq_right (not_le.mpr hj)]
    by_cases hm : j.degree = 0 <;> simpa [hm] using hDiv
  change Real.sqrt c.hbar * seedPhysicalAffineRead D modes h u Y j (D.affine r) =
    stationFluxLowRead D true modes u j r
  rw [hRead]
  field_simp [(Real.sqrt_pos.2 c.quantum).ne']

private theorem stationFluxRimLow_vacuum_weight (P : SeedDiamondRawInputs e 0 τ b)
    {shape : ℝ} (hχ : Completion χ) (hz : Seed c χ (0,shape) 0) :
    seedFluxRimWeight (P.realize hχ hz) 2 = 0 := by
  let D := P.realize hχ hz
  have hr : D.rim ∈ Ioc 0 D.rim := ⟨P.rim_pos,le_rfl⟩
  obtain ⟨hφr,hφu⟩ := vacuumEnergy_scalar_derivs P hχ hz D.rim hr
  obtain ⟨δ,hδ,_,hVac,_⟩ := P.vacuum_incoming
  have hZero : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ,hδ⟩
  obtain ⟨_,hk,hV,_⟩ := hVac 0 hZero D.rim (P.arc (Ioc_subset_Icc_self hr)) hr.1.le
  change D.k (0,D.rim) = 1 at hk
  change D.V (0,D.rim) = D.rim at hV
  change seedFluxRimWeight D 2 = 0
  change φr D D.rim = 0 at hφr
  change φu D D.rim = 0 at hφu
  unfold seedFluxRimWeight
  dsimp only
  rw [hk,hV,hφr,hφu]
  field_simp [hr.1.ne']
  ring

/-- In both low scalar modes the raw and action-normalized affine fluxes differ
by the rim weight times the skew product of the original displacements. -/
theorem SeedDiamondRawInputs.signedGreen_stationFluxRimLow_integral
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) (positive : Bool) :
    let D := P.realize hχ hz
    Strict D B positive → (positive = false → z = 0 ∧ θ.1 = 0) →
    ∀ {Ju Ru Au Jv Rv Av : Source},
      completeIn D Ju → Green c D.g D.field D.slab Ju Ru true → Green c D.g D.field D.slab Ju Au false →
      completeIn D Jv → Green c D.g D.field D.slab Jv Rv true → Green c D.g D.field D.slab Jv Av false →
      ∀ {ξ η : Four → Four},
        let u := movePoints D.g D.field (Au-Ru) ξ
        let v := movePoints D.g D.field (Av-Rv) η
        polarGauge D.q D.patch ξ u → polarGauge D.q D.patch η v →
        Bondi D u.1 → Bondi D v.1 →
        ∀ (j : ModeIndex), j.type = .scalar → j.degree < 2 →
        ∀ (Y Z : ModeIndex → ℝ → Duo),
        let F (r : ℝ) := Real.sqrt c.hbar * seedPhysicalAffineRead D modes (Au-Ru) u Y j (D.affine r)
        let G (r : ℝ) := Real.sqrt c.hbar * seedPhysicalAffineRead D modes (Av-Rv) v Z j (D.affine r)
        let p : QuotientPoint := (0,D.rim)
        let X₁ := P.polarLieCoordinate ξ
        let X₂ := P.polarLieCoordinate η
        let β₁ := seedPolarLieBeta modes j X₁ p
        let α₁ := seedPolarLieAlpha modes j X₁ p
        let β₂ := seedPolarLieBeta modes j X₂ p
        let α₂ := seedPolarLieAlpha modes j X₂ p
        (∫ r in Ioc 0 D.rim, stationFluxLowSkew (stationFluxMode D u j) (stationFluxMode D v j) r) -
          (∫ r in Ioc 0 D.rim, stationFluxLowSkew F G r) =
          seedFluxRimWeight D (angular j) * (β₁ * α₂ - α₁ * β₂) := by
  intro D hStrict hVac Ju Ru Au Jv Rv Av hJu hRu hAu hJv hRv hAv ξ η u v
    hGaugeU hGaugeV hBondiU hBondiV j hScalar hj Y Z F G p X₁ X₂ β₁ α₁ β₂ α₂
  let y (r : ℝ) := rawEven D modes u j r 1
  let w (r : ℝ) := rawEven D modes v j r 1
  have hRawU : stationFluxMode D u j = y := funext (stationFluxMode_eq_rawEven_scalar D u hScalar)
  have hRawV : stationFluxMode D v j = w := funext (stationFluxMode_eq_rawEven_scalar D v hScalar)
  have hMono (hm : j.degree = 0) : β₁ * α₂ - α₁ * β₂ = 0 := by
    have hβ₁ : β₁ = angular j * D.rim * seedPolarLieY modes j X₁ p / 2 :=
      (P.signedGreen_lowRimProjectedGauge hχ hz hJu hRu hAu hGaugeU hBondiU modes j).self_of_nhds.2.2.2
    have hβ₂ : β₂ = angular j * D.rim * seedPolarLieY modes j X₂ p / 2 :=
      (P.signedGreen_lowRimProjectedGauge hχ hz hJv hRv hAv hGaugeV hBondiV modes j).self_of_nhds.2.2.2
    rw [hβ₁,hβ₂]
    simp [angular,hm]
  rw [hRawU,hRawV]
  cases positive with
  | false =>
    obtain ⟨hZero,hSeed⟩ := hVac rfl
    subst z
    rcases θ with ⟨amp,shape⟩
    change amp = 0 at hSeed
    subst amp
    have hVacRead (h v : Source) (W : ModeIndex → ℝ → Duo) :
        EqOn (fun r => Real.sqrt c.hbar * seedPhysicalAffineRead D modes h v W j (D.affine r))
          (fun r => rawEven D modes v j r 1) (Ioc 0 D.rim) := by
      intro r hr
      have hRead := vacuumEnergy_low_read P hχ hz modes h v W j (by simp [hScalar]) hj r hr
      change seedPhysicalAffineRead D modes h v W j (D.affine r) =
        rawEven D modes v j r 1 / Real.sqrt c.hbar at hRead
      change Real.sqrt c.hbar * seedPhysicalAffineRead D modes h v W j (D.affine r) =
        rawEven D modes v j r 1
      rw [hRead]
      field_simp [(Real.sqrt_pos.2 c.quantum).ne']
    rw [stationFluxRimLow_integral_congr (hVacRead (Au-Ru) u Y) (hVacRead (Av-Rv) v Z),sub_self]
    by_cases hm : j.degree = 0
    · rw [hMono hm,mul_zero]
    · have hd : j.degree = 1 := by omega
      have ha : angular j = 2 := by norm_num [angular,hd]
      rw [ha,stationFluxRimLow_vacuum_weight P hχ hz,zero_mul]
  | true =>
    have hReduced := stationFluxRimLow_integral_congr
      (stationFluxRimLow_positive_read D (Au-Ru) u Y hScalar hj)
      (stationFluxRimLow_positive_read D (Av-Rv) v Z hScalar hj)
    change (∫ r in Ioc 0 D.rim, stationFluxLowSkew F G r) = _ at hReduced
    rw [hReduced]
    have hFlux := (P.signedGreen_stationFluxLow_integral hχ hz true hStrict hJu hRu hAu
      hJv hRv hAv hGaugeU hGaugeV hBondiU hBondiV modes j hj).2.2
    dsimp only at hFlux
    rw [hFlux]
    by_cases hm : j.degree = 0
    · rw [hMono hm]
      simp [hm]
    · have hd : j.degree = 1 := by omega
      have ha : angular j = 2 := by norm_num [angular,hd]
      have hU := SeedDiamondRawInputs.signedGreen_stationFluxRimLow_dipole P hχ hz hStrict hJu hRu hAu hGaugeU hBondiU j hd
      have hV := SeedDiamondRawInputs.signedGreen_stationFluxRimLow_dipole P hχ hz hStrict hJv hRv hAv hGaugeV hBondiV j hd
      change y D.rim = c₁ D D.rim / D.rim * β₁ + D.rim * φu D D.rim * α₁ ∧
        Dlow (c₁ D) y D.rim = -(lowW D D.rim / c₁ D D.rim) * α₁ at hU
      change w D.rim = c₁ D D.rim / D.rim * β₂ + D.rim * φu D D.rim * α₂ ∧
        Dlow (c₁ D) w D.rim = -(lowW D D.rim / c₁ D D.rim) * α₂ at hV
      have hr : D.rim ∈ Ioc 0 D.rim := ⟨P.rim_pos,le_rfl⟩
      have hC : c₁ D D.rim ≠ 0 := (SeedDiamondRawInputs.lowFace_coefficients P hχ hz hStrict D.rim hr).2.1.2
      simp only [not_true_eq_false, ite_false, hm, ha]
      rw [stationFluxRimLow_weight_dipole D hr.1]
      change Dlow (c₁ D) y D.rim * w D.rim - y D.rim * Dlow (c₁ D) w D.rim = _
      rw [hU.1,hU.2,hV.1,hV.2]
      field_simp [hC,hr.1.ne']
      ring

end QG.Scalar.Laboratory
