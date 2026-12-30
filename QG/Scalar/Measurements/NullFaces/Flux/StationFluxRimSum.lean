import QG.Scalar.Measurements.NullFaces.Flux.StationFluxOdd
import QG.Scalar.Measurements.NullFaces.Flux.StationFluxHigh
import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxRimHigh
import QG.Scalar.Measurements.NullFaces.Flux.StationFluxRimLow
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Group the two high even copies of each harmonic inside the signed flux sum. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param Duo ModeIndex Species QuotientPoint angular movePoints energyDomain)
open QG.Canonical.Null (Bondi Strict completeIn polarGauge rawEven NullData)
open QG.Scalar.Barriers (modes)
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1500000

private def stationFluxRimSwap (j : ModeIndex) : ModeIndex :=
  match j.type with
  | .odd => j
  | .polar => ⟨.scalar,j.degree,j.component,fun h => (h rfl).elim⟩
  | .scalar =>
    if hd : 2 ≤ j.degree then ⟨.polar,j.degree,j.component,fun _ => hd⟩ else j

private theorem stationFluxRimSwap_involutive : Function.Involutive stationFluxRimSwap := by
  rintro ⟨s,d,i,h⟩
  cases s with
  | odd => rfl
  | polar =>
    have hd : 2 ≤ d := h (by decide)
    simp [stationFluxRimSwap,hd]
  | scalar =>
    by_cases hd : 2 ≤ d
    · have hInner : stationFluxRimSwap ⟨.scalar,d,i,h⟩ =
          ⟨.polar,d,i,fun _ => hd⟩ := by simp [stationFluxRimSwap,hd]
      rw [hInner]
      rfl
    · simp [stationFluxRimSwap,hd]

private def stationFluxRimSwapEquiv : ModeIndex ≃ ModeIndex where
  toFun := stationFluxRimSwap
  invFun := stationFluxRimSwap
  left_inv := stationFluxRimSwap_involutive
  right_inv := stationFluxRimSwap_involutive

private theorem stationFluxRimSwap_scalar {j : ModeIndex}
    (h : j.type = .scalar) (hd : 2 ≤ j.degree) :
    (stationFluxRimSwap j).type = .polar ∧
      (stationFluxRimSwap j).degree = j.degree ∧
      (stationFluxRimSwap j).component.val = j.component.val := by
  have hSwap : stationFluxRimSwap j = ⟨.polar,j.degree,j.component,fun _ => hd⟩ := by
    simp [stationFluxRimSwap,h,hd]
  rw [hSwap]
  exact ⟨rfl,rfl,rfl⟩

private theorem stationFluxRimSum_group {f w : ModeIndex → ℝ} {L : ℝ}
    (hf : HasSum f L)
    (hOdd : ∀ j, j.type = .odd → f j = 0)
    (hLow : ∀ j, j.type = .scalar → j.degree < 2 → f j = w j)
    (hHigh : ∀ j, j.type = .scalar → 2 ≤ j.degree → f j + f (stationFluxRimSwap j) = w j) :
    HasSum (fun j => if j.type = .scalar then w j else 0) L := by
  classical
  let g := ({j : ModeIndex | j.type = .polar} : Set ModeIndex).indicator f
  have hg : Summable g := hf.summable.norm.of_norm_bounded fun j => by
    by_cases h : j.type = .polar <;> simp [g,h]
  have hTransfer : HasSum (fun j => g (stationFluxRimSwap j)) (∑' j, g j) :=
    stationFluxRimSwapEquiv.hasSum_iff.mpr hg.hasSum
  have hGroup : HasSum (fun j => f j - g j + g (stationFluxRimSwap j)) L := by
    simpa only [sub_add_cancel] using (hf.sub hg.hasSum).add hTransfer
  refine hGroup.congr_fun fun j => ?_
  cases h : j.type with
  | odd => simp [stationFluxRimSwap,g,h,hOdd j h]
  | polar => simp [stationFluxRimSwap,g,h]
  | scalar =>
    by_cases hd : 2 ≤ j.degree
    · have hp := (stationFluxRimSwap_scalar h hd).1
      simpa [g,h,hp] using (hHigh j h hd).symm
    · simpa [stationFluxRimSwap,g,h,hd] using (hLow j h (Nat.lt_of_not_ge hd)).symm

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b B : ℝ} {χ : Test} {θ : Param}

/-- The integrated raw-minus-affine mode series sums to the literal scalar
rim terms, pairing the two high even copies at their common harmonic. -/
theorem SeedDiamondRawInputs.signedGreen_stationFluxRim_hasSum
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) (positive : Bool) :
    let D := P.realize hχ hz
    Strict D B positive → (positive = false → z = 0 ∧ θ.1 = 0) → FacePolarCertified D →
    ∀ {Ju Ru Au Jv Rv Av : Source},
      completeIn D Ju → Green c D.g D.field D.slab Ju Ru true → Green c D.g D.field D.slab Ju Au false →
      completeIn D Jv → Green c D.g D.field D.slab Jv Rv true → Green c D.g D.field D.slab Jv Av false →
      ∀ {ξ η : Four → Four},
        let u := movePoints D.g D.field (Au-Ru) ξ
        let v := movePoints D.g D.field (Av-Rv) η
        polarGauge D.q D.patch ξ u → polarGauge D.q D.patch η v →
        Bondi D u.1 → Bondi D v.1 →
        ∀ (Y Z : ModeIndex → ℝ → Duo),
        (∀ j, Y j 0 = 0 ∧
          (∀ r ∈ Icc 0 D.rim, ∀ m : ℕ, ContDiffAt ℝ m (Y j) r) ∧
          ∀ r ∈ Ioc 0 D.rim, Y j =ᶠ[𝓝 r] rawEven D modes u j) →
        (∀ j, Z j 0 = 0 ∧
          (∀ r ∈ Icc 0 D.rim, ∀ m : ℕ, ContDiffAt ℝ m (Z j) r) ∧
          ∀ r ∈ Ioc 0 D.rim, Z j =ᶠ[𝓝 r] rawEven D modes v j) →
        let F := seedPhysicalAffineRead D modes (Au-Ru) u Y
        let G := seedPhysicalAffineRead D modes (Av-Rv) v Z
        NullData D modes positive (Au-Ru) F → energyDomain positive D.B F →
        NullData D modes positive (Av-Rv) G → energyDomain positive D.B G →
        let raw (j : ModeIndex) := stationFluxLowSkew (stationFluxMode D u j) (stationFluxMode D v j)
        let red (j : ModeIndex) := stationFluxLowSkew
          (fun r => Real.sqrt c.hbar * F j (D.affine r))
          (fun r => Real.sqrt c.hbar * G j (D.affine r))
        (∀ j, IntegrableOn (raw j) (Ioc 0 D.rim)) →
        (∀ j, IntegrableOn (red j) (Ioc 0 D.rim)) →
        ∀ L : ℝ,
        HasSum (fun j => (∫ r in Ioc 0 D.rim, raw j r) - (∫ r in Ioc 0 D.rim, red j r)) L →
        let p : QuotientPoint := (0,D.rim)
        let X₁ := P.polarLieCoordinate ξ
        let X₂ := P.polarLieCoordinate η
        let α₁ (j : ModeIndex) := seedPolarLieAlpha modes j X₁ p
        let β₁ (j : ModeIndex) := seedPolarLieBeta modes j X₁ p
        let α₂ (j : ModeIndex) := seedPolarLieAlpha modes j X₂ p
        let β₂ (j : ModeIndex) := seedPolarLieBeta modes j X₂ p
        HasSum (fun j : ModeIndex =>
          if j.type = .scalar then seedFluxRimWeight D (angular j) * (β₁ j * α₂ j - α₁ j * β₂ j)
          else 0) L := by
  intro D hStrict hVac hCert Ju Ru Au Jv Rv Av hJu hRu hAu hJv hRv hAv ξ η u v
    hGaugeU hGaugeV hBondiU hBondiV Y Z hY hZ F G hF hEF hG hEG raw red hRaw hRed L hSum
    p X₁ X₂ α₁ β₁ α₂ β₂
  refine stationFluxRimSum_group hSum ?_ ?_ ?_
  · intro j hj
    exact sub_eq_zero.mpr (P.signedGreen_stationFluxOdd_integral hχ hz hRu hAu hRv hAv
      hGaugeU hGaugeV hBondiU hBondiV hF hEF hG hEG j hj (hRaw j) (hRed j))
  · intro j hs hd
    exact P.signedGreen_stationFluxRimLow_integral hχ hz positive hStrict hVac hJu hRu hAu
      hJv hRv hAv hGaugeU hGaugeV hBondiU hBondiV j hs hd Y Z
  · intro j hs hd
    let k := stationFluxRimSwap j
    obtain ⟨hk,hDegree,hComponent⟩ := stationFluxRimSwap_scalar hs hd
    have hHigh := P.stationFluxHigh_integral hχ hz hCert (Au-Ru) u (Av-Rv) v Y Z hY hZ
      j k hs hk hd hDegree.symm hComponent.symm
    have hRim := P.signedGreen_fluxEvenBoundary_rim hχ hz hCert hJu hRu hAu hJv hRv hAv
      hGaugeU hBondiU hGaugeV hBondiV modes j hd (hY j).2.1 (hZ j).2.1 (hY j).2.2 (hZ j).2.2
    change ((∫ r in Ioc 0 D.rim, raw j r) + (∫ r in Ioc 0 D.rim, raw k r)) -
      ((∫ r in Ioc 0 D.rim, red j r) + (∫ r in Ioc 0 D.rim, red k r)) = _ at hHigh
    change _ = seedFluxRimWeight D (angular j) * (β₁ j * α₂ j - α₁ j * β₂ j) at hRim
    rw [← hRim,← hHigh]
    change (∫ r in Ioc 0 D.rim, raw j r) - (∫ r in Ioc 0 D.rim, red j r) +
      ((∫ r in Ioc 0 D.rim, raw k r) - (∫ r in Ioc 0 D.rim, red k r)) = _
    ring

end QG.Scalar.Laboratory
