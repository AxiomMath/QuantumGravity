import QG.Scalar.Measurements.Survey.Apparatus.PilotReciprocalFrameOscillator

/-! Construct the actual endpoint tensor bank and its infrared estimate. -/

noncomputable section

open MeasureTheory Set
open scoped Classical ENNReal Topology

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel Approximation Boson Boson.Labels Canonical Canonical.StationSources

set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- The specified literal reciprocal array determines a physical
endpoint frame. The constants precede the aperture and finite array.
Span inclusion for the infrared proof follows from the construction. -/
theorem grazingSelectedReciprocalFrame
    (χ : ContDiffBump (0 : Space3)) (b : Test) {H : Set Space3}
    (hH : IsCompact H) (hb : ∀ y ∉ H, b y = 0)
    {J B r ρ α Z V U : ℝ} (hJ : 0 ≤ J) (hB : 0 ≤ B)
    (hr : 0 < r) (hρ : 0 < ρ) (hα : 0 < α)
    (hZ : 0 ≤ Z) (hV : 0 ≤ V) (hU : 0 ≤ U) :
    ∃ R ≥ 0, ∃ C ≥ 0, ∃ A ≥ 0,
      ∀ {c : Constants} {x : Realized c} {w : Field x}
        (shear : Shear c) (sector : Sectors x.H) (white : WhiteBasis)
        (_ : x.θ.boundary = shear.boundary sector white)
        {I : Type} [Fintype I] (n : I → Fin 3 → ℤ),
      Function.Injective n → (∀ i j, n i ≠ -n j) →
      ∀ (a : Fin 3 → ℝ) (z κ : Space3) {L d K width : ℝ} (hd : 0 < d), 0 < L → 1 ≤ K →
      d ≤ 1 → 1 ≤ K * d ^ 2 → 0 < width → d ≤ J * width → width + Real.sqrt width ≤ 1 →
      3 * (C * Real.sqrt width + A / (K * width)) ≤ (r ^ 2 * ρ * α ^ 2) / 2 →
      let μ := (volume : Measure Space3).restrict (grazingOriginalCube a d)
      let ξ := fun p : I × Bool => grazingReciprocalSite (2 * Real.pi / d) (grazingSignedSite n p)
      ∀ (hann : ∀ y ∈ grazingDilatedSupport H z d, χ.rOut < ‖y‖),
      z ∈ Metric.closedBall 0 Z → r ≤ ‖z‖ → χ.rOut ≤ ‖z‖ →
      (∀ᵐ y ∂μ, y ∈ Metric.closedBall 0 Z ∧ ‖y - z‖ ≤ J * width ∧ χ.rOut ≤ ‖y‖) →
      (∀ᵐ y ∂μ, (fun t => b (d⁻¹ • (t - z))) =ᶠ[𝓝 y] (fun _ => 1)) →
      (∀ p, ρ * K ≤ ‖ξ p‖ ∧ ‖ξ p‖ ≤ V * K) →
      (∀ p, α * K * Real.sqrt width ≤ ‖grazingAngularPart z (ξ p)‖ ∧
        ‖grazingAngularPart z (ξ p)‖ ≤ U * K * Real.sqrt width) →
      (∀ i, ‖grazingReciprocalSite (2 * Real.pi / d) (n i) - κ‖ ≤ B * K * d) →
      ∀ cap : ℝ,
      let T := grazingLiteralReciprocalTT χ b hH hb z hd K width hann n
      let m := Fintype.card (I × Bool)
      ∃ (G : Fin m → TT) (frame : OscFrame w (Fin m)) (cut : Op x.H),
        (∀ i j, flat (G i, 0) (G j, 0) = if i = j then 1 else 0) ∧
        (∀ j, tensorSite (G j) ⊆ grazingDilatedSupport H z d) ∧
        Submodule.span ℝ (Set.range G) = Submodule.span ℝ (Set.range T) ∧
        (⋃ j, tensorSite (G j)) = (⋃ p, tensorSite (T p)) ∧
        Module.finrank ℝ (Submodule.span ℝ (Set.range G)) = m ∧
        ∀ coefficients : ℝ → Fin m → Bool → ℝ,
          let E : BumpFrame w := ⟨m, G, frame, cut, coefficients⟩
          (∀ j, E.frame.q j = dilate L (E.q K j) ∧ E.frame.p j = dilate L (E.p K j)) ∧
          (∀ a v, E.cut (E.frame.V a v) = if (∑ j, (a j : ℝ)) ≤ cap then E.frame.V a v else 0) ∧
          GrazingTensorInfrared E K R := by
  obtain ⟨g, hg, C, hC, A, hA, rawGram⟩ := grazingLiteralReciprocalTT_rawGram χ J hr hρ hα hZ hV hU
  obtain ⟨S, hS, envelopes⟩ := grazingLiteralReciprocalTT_envelopes χ b hH hb Z V J hJ
  obtain ⟨R, hR, infrared⟩ := grazingInstalled_infrared_of_reciprocalSpan S hS
    (η := ρ / 2) (by positivity) hB hg
  refine ⟨R, hR, C, hC, A, hA, ?_⟩
  intro c x w shear sector white boundary I _ n hn hopp a z κ L d K width hd hL hK₁ hd₁ hScale hWidth hJWidth
    small precision μ ξ hann hz hzr hzχ hμ hFlat hξ hang cover cap T m
  have hK : 0 < K := zero_lt_one.trans_le hK₁
  have hKd : 1 ≤ K * d :=
    hScale.trans (mul_le_mul_of_nonneg_left (by nlinarith [mul_le_of_le_one_right hd.le hd₁]) hK.le)
  have lower := rawGram n hn hopp a hd hK₁ hWidth small precision b hH hb z hann hz hzr hzχ hμ hFlat hξ hang
  have support (p : I × Bool) : tensorSite (T p) ⊆ grazingDilatedSupport H z d := by
    apply iUnion_subset
    intro i
    apply iUnion_subset
    intro j
    exact grazingLiteralTT_support χ b hH hb z _ hd K width p.2 hann i j
  obtain ⟨G, ortho, hspan, supportG, dim⟩ := grazingTT_gramCorrected T
    (grazingTT_linearIndependent_of_rawGram T hg lower) (grazingDilatedSupport_compact hH z d).isClosed support
  obtain ⟨frame, cut, axes, hcut⟩ := grazingOscillator_of_gram shear sector white boundary G ortho hL hK cap
  refine ⟨G, frame, cut, ortho, supportG, hspan, grazingTT_support_union_eq G T hspan,
    dim, fun coefficients => ?_⟩
  let E : BumpFrame w := ⟨m, G, frame, cut, coefficients⟩
  refine ⟨axes, hcut, ?_⟩
  have span (j : Fin m) : ((E.tensor j, 0) : Slice) ∈
      Submodule.span ℝ (Set.range fun p => ((T p, 0) : Slice)) := by
    change tensorSlot (G j) ∈ Submodule.span ℝ (Set.range (tensorSlot ∘ T))
    rw [Set.range_comp, ← Submodule.map_span, ← hspan]
    exact ⟨G j, Submodule.subset_span (Set.mem_range_self j), rfl⟩
  have signedFalse (i : I) : ξ (i, false) = grazingReciprocalSite (2 * Real.pi / d) (n i) := rfl
  have hi (i : I) := hξ (i, false)
  have hzNorm : ‖z‖ ≤ Z := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  obtain ⟨ePlus, eMinus, plus, minus, profile⟩ := envelopes z hd hann n hzNorm hd₁ hK hKd hWidth hJWidth
    (fun i => by simpa only [signedFalse i] using (hi i).2)
  exact infrared E (Fintype.equivFin (I × Bool)) T n hn hL hK hd hd₁ hScale axes span lower
    κ z ePlus eMinus (fun p => cover p.1)
    (fun p => by
      rw [show 2 * (ρ / 2) = ρ by ring]
      simpa only [signedFalse p.1] using (hi p.1).1)
    plus minus profile

end QG.Scalar.Laboratory.NativePilotAdmission
