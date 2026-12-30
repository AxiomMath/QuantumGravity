import QG.Scalar.Measurements.Survey.Apparatus.PilotSelectedAngularRank
import QG.Scalar.Measurements.Survey.Apparatus.PilotSelectedReciprocalNarrowFrame

/-! Both angular witnesses on the already selected paired-tail reciprocal frame. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal Topology

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel Approximation Boson Boson.Labels Canonical Canonical.StationSources
open QG.Scalar.Barriers (modes)

set_option autoImplicit false
set_option maxHeartbeats 3500000

/-- The same corrected endpoint has the paired-frequency, angular and
norm estimates with their original physical factors. -/
theorem grazingSelectedReciprocalFrame_withPairedAndAngularTails
    (χ : ContDiffBump (0 : Space3)) (b : Test) {H : Set Space3}
    (hH : IsCompact H) (hb : ∀ y ∉ H, b y = 0)
    {J B r ρ α Z V U η σ δ₀ δ κ₀ : ℝ} (hJ : 0 ≤ J) (hB : 0 ≤ B)
    (hr : 0 < r) (hρ : 0 < ρ) (hα : 0 < α)
    (hZ : 0 ≤ Z) (hV : 0 ≤ V) (hU : 0 ≤ U)
    (hη : 0 < η) (hσ : 0 < σ) (hδ₀ : 0 < δ₀) (hδ : 0 < δ) (hκ₀ : 0 < κ₀)
    (decayOrder angularOrder : ℕ) :
    ∃ R ≥ 0, ∃ C ≥ 0, ∃ A ≥ 0, ∃ M ≥ 0, ∃ D ≥ 0, ∃ Dband ≥ 0, ∃ Dinv ≥ 0, ∃ Dfreq ≥ 0,
      ∃ g > 0, ∃ Dangular ≥ 0,
      ∀ {c : Constants} {x : Realized c} {w : Field x}
        (shear : Shear c) (sector : Sectors x.H) (white : WhiteBasis)
        (_ : x.θ.boundary = shear.boundary sector white)
        {I : Type} [Fintype I] (n : I → Fin 3 → ℤ),
      Function.Injective n → (∀ i j, n i ≠ -n j) →
      ∀ (a : Fin 3 → ℝ) (z κ : Space3) {L ε : ℝ}, (hε : 0 < ε) →
      let d := δ*ε^4
      let K := κ₀*(ε^9)⁻¹
      let width := ε^4
      let hd : 0 < d := by dsimp only [d]; positivity
      0 < L → 1 ≤ K → d ≤ 1 → 1 ≤ K * d ^ 2 →
      d ≤ J * width → width + Real.sqrt width ≤ 1 →
      ∀ N : ℕ, 0 < N → σ * (N:ℝ)^(9/4 : ℝ) ≤ K → δ₀ / (N:ℝ) ≤ d →
      ∀ radius : ℝ, (B + η) * K * d ≤ radius →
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
          GrazingTensorInfrared E K R ∧ GrazingTensorHigh E K M ∧
            GrazingTensorHighTail E K (V + 1) (D / (K * d ^ 2)^decayOrder) ∧
            GrazingTensorPairedTail E K κ radius (Dband / (K * d ^ 2)^decayOrder) ∧
            GrazingTensorPairedInverseTail E K κ radius (Dinv / (K * d ^ 2)^decayOrder) ∧
            (∀ j, let ε := ‖fieldScale c.hbar‖ * Real.sqrt c.hbar *
                    (Dfreq / (K * d ^ 2)^decayOrder)
                  frequencyTail ε (pairedCarriers κ radius) (E.q K j) ∧
                    frequencyTail ε (pairedCarriers κ radius) (E.p K j)) ∧
            (∀ v : Fin E.n → Bool → ℝ,
              let N := ‖grazingQuadratureVector v‖
              let F := 2 * ‖fieldScale c.hbar‖ * Real.sqrt c.hbar
              let J₀ := 2 * ‖(Real.sqrt 2 : ℂ)⁻¹‖ * Real.sqrt c.hbar
              normAmp (PilotSettings.synthesis (E.q K) (E.p K) v) ≤ F * (Real.sqrt M + R) * N ∧
                normAmp (grazingEnergySynthesis E K v) ≤ J₀ * (M + 1) * Real.sqrt K * N ∧
                xNorm 1 (grazingEnergySynthesis E K v) ≤
                  J₀ * (M ^ 2 + M) * (K * Real.sqrt K) * N) ∧
            (E.n : ℝ) ≤
              (((8*Real.pi/3) * (2*B/(2*Real.pi)+2)^3) * (κ₀*δ^2)^3) * (ε^3)⁻¹ ∧
            ∀ j,
              let band := grazingOddAnnulus (K*ε^2) (r*α) (Z*U)
              let cost := ‖fieldScale c.hbar‖ * Real.sqrt c.hbar *
                ((Dangular*ε^(2*angularOrder+2)) * Real.sqrt (E.n : ℝ) / g)
              angularTail modes cost band (E.q K j) ∧ angularTail modes cost band (E.p K j) := by
  obtain ⟨R, hR, Cp, hCp, Ap, hAp, M, hM, D, hD,
    Dband, hDband, Dinv, hDinv, Dfreq, hDfreq, paired⟩ :=
    grazingSelectedReciprocalFrame_withPairedTail χ b hH hb hJ hB hr hρ hα hZ hV hU
      hη hσ hδ₀ decayOrder
  obtain ⟨g, hg, Cg, hCg, Ag, hAg, gram⟩ :=
    grazingLiteralReciprocalTT_rawGram χ J hr hρ hα hZ hV hU
  obtain ⟨Dangular, hDangular, angular⟩ :=
    grazingInstalledReciprocal_angularRank χ b hH hb (Z := Z) (U := U)
      hr hα hV hB hδ hκ₀ angularOrder
  refine ⟨R, hR, max Cp Cg, hCp.trans (le_max_left _ _), max Ap Ag, hAp.trans (le_max_left _ _),
    M, hM, D, hD, Dband, hDband, Dinv, hDinv, Dfreq, hDfreq, g, hg, Dangular, hDangular, ?_⟩
  intro c x w shear sector white boundary I _ n hn hopp a z κ L ε hε d K width hd
    hL hK₁ hd₁ hScale hWidthJ small N hN hKN hdN radius hRadius precision μ ξ hann
    hz hzr hzχ hμ hFlat hξ hang cover cap T m
  have hK : 0 < K := zero_lt_one.trans_le hK₁
  have hWidth : 0 < width := by dsimp only [width]; positivity
  have hε₁ : ε ≤ 1 := le_of_not_gt fun h =>
    (not_lt_of_ge ((le_add_of_nonneg_right (Real.sqrt_nonneg width)).trans small))
      (one_lt_pow₀ h (by decide : 4 ≠ 0))
  have hdSq : d^2 ≤ d := by
    simpa only [pow_two, mul_one] using (mul_le_mul_of_nonneg_left hd₁ hd.le)
  have hKd : 1 ≤ K*d := hScale.trans (mul_le_mul_of_nonneg_left hdSq hK.le)
  have hPrice {C A : ℝ} (hC : C ≤ max Cp Cg) (hA : A ≤ max Ap Ag) :
      3*(C*Real.sqrt width + A/(K*width)) ≤ (r^2*ρ*α^2)/2 :=
    (show 3*(C*Real.sqrt width + A/(K*width)) ≤
      3*(max Cp Cg * Real.sqrt width + max Ap Ag/(K*width)) by gcongr).trans precision
  obtain ⟨G, frame, cut, ortho, supportG, hspan, supportUnion, dim, hFrame⟩ :=
    paired shear sector white boundary n hn hopp a z κ hd hL hK₁ hd₁ hScale hWidth hWidthJ small
      N hN hKN hdN radius hRadius (hPrice (le_max_left _ _) (le_max_left _ _))
      hann hz hzr hzχ hμ hFlat hξ hang cover cap
  have lower := gram n hn hopp a hd hK₁ hWidth small
    (hPrice (le_max_right _ _) (le_max_right _ _)) b hH hb z hann hz hzr hzχ hμ hFlat hξ hang
  refine ⟨G, frame, cut, ortho, supportG, hspan, supportUnion, dim, fun coefficients => ?_⟩
  let E : BumpFrame w := ⟨m, G, frame, cut, coefficients⟩
  obtain ⟨axes, hcut, hi, hh, ht, hnarrow, hinverse, hfreq, hSynthesis⟩ := hFrame coefficients
  have span (j : Fin E.n) : ((E.tensor j, 0) : Slice) ∈
      Submodule.span ℝ (Set.range fun p => ((T p, 0) : Slice)) := by
    change tensorSlot (G j) ∈ Submodule.span ℝ (Set.range (tensorSlot ∘ T))
    rw [Set.range_comp, ← Submodule.map_span, ← hspan]
    exact ⟨G j, Submodule.subset_span (Set.mem_range_self j), rfl⟩
  have hξ₀ (i : I) : ξ (i, false) = grazingReciprocalSite (2*Real.pi/d) (n i) := rfl
  have hzNorm : ‖z‖ ≤ Z := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hAngular := angular E (Fintype.equivFin (I × Bool)) n hn z κ hε hε₁ hL hg hKd hScale
    hann hzr hzNorm (fun i => by simpa only [hξ₀ i] using (hξ (i,false)).2)
    (fun i => by simpa only [hξ₀ i] using hang (i,false)) cover axes span lower
  exact ⟨axes, hcut, hi, hh, ht, hnarrow, hinverse, hfreq, hSynthesis, hAngular⟩

end QG.Scalar.Laboratory.NativePilotAdmission
