import QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeWhiteNativePrice
import QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceGerm

/-! The white contraction of the literal quotient at an admitted high-band point. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

open ScalarModel Boson QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry
open ScalarModel.BH (Schedule units)

variable {s : Schedule} {j : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} [Fintype ι]

/-- The full screened white basis contracts the Hessian of the literal
translated quotient at each admitted high-band point. The energy
extension of the cutoff-weighted contraction is twice continuously
differentiable. The prices retain the two derivatives of the same cutoff. -/
theorem physicalTrace_priced_installed_cutoff (S : Stage s j)
    (hModes : S.modes = (nativeRadialMeshSpeciesCoordinates s j).modes)
    (F : Amp → ℝ) (β : NativeCollarEnergySpace S → ℝ) (hβ : ContDiff ℝ 4 β)
    (B : ℕ → ℝ) (hB : ∀ m ≤ 4, ∀ p, ‖iteratedFDeriv ℝ m β p‖ ≤ B m)
    (hInactive : ∀ p, nativeCollarPower S p ≤ S.edge → β p = 0)
    (basis : OrthonormalBasis ι ℝ (NativeCollarEnergySpace S))
    (rep : E → Amp) (hRep : ∀ z, Amplitude (rep z))
    (hEnergy : ∀ z, Amplitude (toEnergy units (scalar (rep z))))
    (hNorm : ∀ z, normAmp (toEnergy units (scalar (rep z))) ≤ ‖z‖)
    (hAdd : ∀ u v, rep (u + v) =ᵐ[volume] rep u + rep v)
    (hSmul : ∀ (r : ℝ) u, rep (r • u) =ᵐ[volume] (r : ℂ) • rep u)
    (Q : Space3 → E →L[ℝ] NativeCollarEnergySpace S)
    (hQMeas : AEStronglyMeasurable Q volume)
    {K : ℝ} (hK : 0 ≤ K) (hQ : ∀ y, ‖Q y‖ ≤ K)
    (hQEq : ∀ y z, Q y z = nativeCollarProjectedLabel S (DS.translate y (rep z)))
    (QH : Space3 → screenSpace →L[ℝ] NativeCollarEnergySpace S)
    (hQHMeas : AEStronglyMeasurable QH volume)
    (hQHCont : ∀ w, Continuous (fun y => QH y w))
    {KH : ℝ} (hKH : 0 ≤ KH) (hQH : ∀ y, ‖QH y‖ ≤ KH)
    (hQHEq : ∀ y w, QH y w = nativeCollarProjectedLabel S (DS.translate y (frameRep w)))
    (U : E →L[ℝ] screenSpace →L[ℝ] screenSpace)
    (white : HilbertBasis ℕ ℝ screenSpace)
    (Pplus : E →L[ℝ] E) (χ : ℝ → ℝ) (e : E → ℝ)
    (hχ : ContDiff ℝ 2 χ) (he : ContDiff ℝ 2 e) :
    let literal (w : screenSpace) := ∫ y : Space3,
      (regularEnergyProbePower S.probe (DS.translate y (frameRep w))) ^ 2 *
        regularEnergyLocalQuotient S.probe S.cutoff F (regularEnergyNativeFree S)
          (S.project (DS.translate y (frameRep w)))
    ∃ A : ((Fin S.count × Bool) × (Fin S.count × Bool)) →
        PhysicalTraceIndex ι → PhysicalTraceSummand (volume : Measure Space3) E screenSpace,
      let C (z : E) := ∑ i, ∑ k, (A i k).integral U z
      let a := χ ∘ e
      let T (z : E) := a (Pplus z) ^ 2 / 2 * C (Pplus z)
      ContDiff ℝ 2 T ∧ (∀ i k, physicalTraceNativeSummandPriced S B K KH (A i k)) ∧
      (∀ z, let v := Pplus z
        let a₀ := ‖a v‖
        let a₁ := ‖fderiv ℝ a v‖
        let a₂ := ‖iteratedFDeriv ℝ 2 a v‖
        let C₀ := ∑ i, ∑ k, (A i k).valuePrice U v
        let C₁ := ∑ i, ∑ k, (A i k).slopePrice U v
        let C₂ := ∑ i, ∑ k, (A i k).secondPriceBound U v
        ‖T z‖ ≤ a₀ ^ 2 / 2 * C₀ ∧
        ‖fderiv ℝ T z‖ ≤ (a₀ * a₁ * C₀ + a₀ ^ 2 / 2 * C₁) * ‖Pplus‖ ∧
        ‖iteratedFDeriv ℝ 2 T z‖ ≤
          (a₀ ^ 2 * C₂ / 2 + 2 * a₀ * a₁ * C₁ + (a₁ ^ 2 + a₀ * a₂) * C₀) * ‖Pplus‖ ^ 2) ∧
      (ContDiff ℝ 2 (physicalTraceNativeSmoothExterior S β) ∧
        ∀ (white : HilbertBasis ℕ ℝ screenSpace) (z : E) (w : screenSpace),
          rep (Pplus z) =ᵐ[volume] frameRep w →
          let Fs := physicalTraceNativeSmoothExterior S β
          HasSum (fun n => a (Pplus z) ^ 2 / 2 * ((4 : ℝ)⁻¹ *
            (fderiv ℝ (fderiv ℝ Fs) w (white n) (U (Pplus z) (white n)) +
              fderiv ℝ (fderiv ℝ Fs) w (U (Pplus z) (white n)) (white n) +
              fderiv ℝ (fderiv ℝ Fs) w (U (Pplus z) (white n)) (U (Pplus z) (white n)))))
            (T z)) ∧
      ∀ (z : E) (w : screenSpace) (u : Amp), 2 ≤ s.band j →
        rep (Pplus z) =ᵐ[volume] frameRep w →
        frameRep w =ᵐ[volume] registeredTrace_highBand (s.band j) u →
        (∀ y ∈ closedBall (0 : Space3) (s.band j),
          β =ᶠ[𝓝 (nativeCollarProjectedLabel S (DS.translate y u))]
            nativeCollarLiteralQuotient S F) →
        (∀ y ∉ closedBall (0 : Space3) (s.band j),
          probePower S.probe (S.project (DS.translate y u)) ≤ S.edge / 2) →
        HasSum (fun n => a (Pplus z) ^ 2 / 2 * ((4 : ℝ)⁻¹ *
          (fderiv ℝ (fderiv ℝ literal) w (white n) (U (Pplus z) (white n)) +
            fderiv ℝ (fderiv ℝ literal) w (U (Pplus z) (white n)) (white n) +
            fderiv ℝ (fderiv ℝ literal) w (U (Pplus z) (white n)) (U (Pplus z) (white n)))))
          (T z) := by
  intro literal
  obtain ⟨hSmooth, A, hC, hPrice, h₀, h₁, h₂, hTrace⟩ :=
    physicalTrace_priced_native_contracted S basis β hβ B hB
      rep hRep hEnergy hNorm hAdd hSmul Q hQMeas hK hQ
      QH hQHMeas hKH hQH hQHEq U white
  let C (z : E) := ∑ i, ∑ k, (A i k).integral U z
  let a := χ ∘ e
  have ha : ContDiff ℝ 2 a := hχ.comp he
  refine ⟨A, (physicalTrace_cutoff_second Pplus χ e C hχ he hC 0).1, hPrice, ?_, ?_, ?_⟩
  · intro z v a₀ a₁ a₂ C₀ C₁ C₂
    refine ⟨?_, ?_, ?_⟩
    · rw [norm_mul, norm_div, norm_pow, Real.norm_ofNat]
      exact mul_le_mul_of_nonneg_left (h₀ v) (by positivity)
    · obtain ⟨D, hD, _, hPrice⟩ := registeredTrace_hessian_cutoff Pplus a C z
        (fderiv ℝ a v) (fderiv ℝ C v) ((ha.differentiable (by decide)) v).hasFDerivAt
        ((hC.differentiable (by decide)) v).hasFDerivAt
      rw [hD.fderiv]
      exact hPrice.trans (by
        gcongr
        · exact h₀ v
        · exact h₁ v)
    · refine (physicalTrace_cutoff_second Pplus χ e C hχ he hC z).2.trans ?_
      change (a₀ ^ 2 * ‖iteratedFDeriv ℝ 2 C v‖ / 2 +
        2 * a₀ * a₁ * ‖fderiv ℝ C v‖ + (a₁ ^ 2 + a₀ * a₂) * ‖C v‖) * ‖Pplus‖ ^ 2 ≤ _
      gcongr
      · exact h₂ v
      · exact h₁ v
      · exact h₀ v
  · refine ⟨hSmooth, ?_⟩
    intro white z w hRepW
    have hW (y : Space3) : Q y (Pplus z) = QH y w := by
      rw [hQEq, hQHEq, physicalTrace_translate_projected_congr S y hRepW]
    exact (hTrace white (Pplus z) w hW hRepW).mul_left (a (Pplus z) ^ 2 / 2)
  · intro z w u hb hRepW hHigh hIn hExt
    have hW (y : Space3) : Q y (Pplus z) = QH y w := by
      rw [hQEq, hQHEq, physicalTrace_translate_projected_congr S y hRepW]
    have hGerm := physicalTrace_amplitude_germ S hModes hb β F u w hHigh QH hQHEq hQH
      (hQHCont w) hInactive hIn hExt
    exact (physicalTrace_literal_germ_cutoff Pplus χ e C hχ he hC z w _ literal hGerm U white
      (hTrace white (Pplus z) w hW hRepW)).2

end QG.Scalar.Fields
