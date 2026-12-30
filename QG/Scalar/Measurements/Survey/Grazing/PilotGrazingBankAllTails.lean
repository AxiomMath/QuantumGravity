import QG.Scalar.Measurements.Survey.Apparatus.PilotSelectedAngularRank
import QG.Scalar.Measurements.Survey.Apparatus.PilotReciprocalFrequencyFields

/-! One corrected reciprocal basis and one oscillator installation for all tail orders. -/

noncomputable section

open MeasureTheory Set
open scoped Classical ENNReal Topology

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel Approximation Boson Boson.Labels Canonical Canonical.StationSources
open QG.Scalar.Barriers (modes)

set_option autoImplicit false
set_option maxHeartbeats 5000000

/-- Apply the estimates on the literal reciprocal span after installing
the Gram-corrected basis, so every order uses the same tensors and axes. -/
theorem grazingSelectedReciprocalFrame_withAllPairedAndAngularTails
    (χ : ContDiffBump (0 : Space3)) (b : Test) {H : Set Space3}
    (hH : IsCompact H) (hb : ∀ y ∉ H, b y = 0)
    {J B r ρ α Z V U η σ δ₀ δ κ₀ : ℝ} (hJ : 0 ≤ J) (hB : 0 ≤ B)
    (hr : 0 < r) (hρ : 0 < ρ) (hα : 0 < α)
    (hZ : 0 ≤ Z) (hV : 0 ≤ V) (hU : 0 ≤ U)
    (hη : 0 < η) (hσ : 0 < σ) (hδ₀ : 0 < δ₀) (hδ : 0 < δ) (hκ₀ : 0 < κ₀) :
    ∃ R ≥ 0, ∃ C ≥ 0, ∃ A ≥ 0, ∃ M ≥ 0, ∃ g > 0,
      ∃ D Dband Dinv Dfreq Dangular Dlow : ℕ → ℝ,
      (∀ m, 0 ≤ D m ∧ 0 ≤ Dband m ∧ 0 ≤ Dinv m ∧ 0 ≤ Dfreq m ∧ 0 ≤ Dangular m ∧ 0 ≤ Dlow m) ∧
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
            (∀ angularOrder j,
              let band := grazingOddAnnulus (K*ε^2) (r*α) (Z*U)
              let cost := ‖fieldScale c.hbar‖ * Real.sqrt c.hbar *
                ((Dangular angularOrder*ε^(2*angularOrder+2)) * Real.sqrt (E.n : ℝ) / g)
              angularTail modes cost band (E.q K j) ∧ angularTail modes cost band (E.p K j)) ∧
            ∀ decayOrder,
              GrazingTensorHighTail E K (V + 1) (D decayOrder / (K * d ^ 2)^decayOrder) ∧
              GrazingTensorPairedTail E K κ radius (Dband decayOrder / (K * d ^ 2)^decayOrder) ∧
              GrazingTensorPairedInverseTail E K κ radius (Dinv decayOrder / (K * d ^ 2)^decayOrder) ∧
              (∀ v q, ‖q‖ < (ρ/2)*K → ∀ i,
                (K*Real.sqrt K)*‖grazingTensorFourier E v q i‖ ≤
                  (Dlow decayOrder / (K*d)^decayOrder)*grazingSlotNorm v) ∧
              ∀ j,
                let tail := ‖fieldScale c.hbar‖ * Real.sqrt c.hbar *
                  (Dfreq decayOrder / (K * d ^ 2)^decayOrder)
                frequencyTail tail (pairedCarriers κ radius) (E.q K j) ∧
                  frequencyTail tail (pairedCarriers κ radius) (E.p K j) := by
  obtain ⟨g, hg, C, hC, A, hA, rawGram⟩ := grazingLiteralReciprocalTT_rawGram χ J hr hρ hα hZ hV hU
  obtain ⟨S, hS, envelopes⟩ := grazingLiteralReciprocalTT_envelopes χ b hH hb Z V J hJ
  obtain ⟨R, hR, infrared⟩ := grazingInstalled_infrared_of_reciprocalSpan S hS
    (η := ρ / 2) (by positivity) hB hg
  choose M hM D hD high using fun order => grazingInstalled_high_of_reciprocalSpan S hS hV hB hg order
  choose Dangular hDangular angular using fun order =>
    grazingInstalledReciprocal_angularRank χ b hH hb (Z := Z) (U := U) hr hα hV hB hδ hκ₀ order
  let Q := (σ^4 * δ₀^9)⁻¹
  let countC := Real.sqrt ((8 * Real.pi / 3) * (2 * B / (2 * Real.pi) + 2)^3)
  have hρ' : 0 < ρ / 2 := by positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  choose Dband hDband narrow using fun order =>
    grazingInstalled_pairedTail_of_reciprocalSpan S hS hV hB hg hη (Q := Q) hQ order
  choose Dstrong hDstrong strong using fun order =>
    grazingInstalled_pairedTail_of_reciprocalSpan S hS hV hB hg hη (Q := Q) hQ (order + 18)
  choose Dlow hDlow low using fun order =>
    grazingInstalled_lowPointwise_of_modulatedBank S hS hρ' (C := countC) (Real.sqrt_nonneg _) hg order
  let Dinv (order : ℕ) := Real.sqrt ((ρ/2)⁻¹ * (Q^4 * Dstrong order)^2 +
    ((Fintype.card ScalarModel.Component : ℝ) * grazingInfraredBallMass) * (ρ/2)^2 * (Dlow order)^2)
  let Dfreq (order : ℕ) := max (Q^4 * Dstrong order) (Dinv order)
  have hDfreq (order : ℕ) : 0 ≤ Dfreq order :=
    (Real.sqrt_nonneg _ : 0 ≤ Dinv order).trans (le_max_right _ _)
  refine ⟨R,hR,C,hC,A,hA,M 0,hM 0,g,hg,D,Dband,Dinv,Dfreq,Dangular,Dlow,
    fun m => ⟨hD m,hDband m,Real.sqrt_nonneg _,hDfreq m,hDangular m,hDlow m⟩,?_⟩
  intro c x w shear sector white boundary I _ n hn hopp a z κ L ε hε d K width hd hL hK₁ hd₁
    hScale hJWidth small N hN hKN hdN radius hRadius precision μ ξ hann hz hzr hzχ hμ hFlat hξ hang cover cap T m
  have hWidth : 0 < width := by dsimp only [width]; positivity
  have hε₁ : ε ≤ 1 := le_of_not_gt fun h =>
    (not_lt_of_ge ((le_add_of_nonneg_right (Real.sqrt_nonneg width)).trans small))
      (one_lt_pow₀ h (by decide : 4 ≠ 0))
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
  let index := Fintype.equivFin (I × Bool)
  have hInfrared : GrazingTensorInfrared E K R :=
    infrared E index T n hn hL hK hd hd₁ hScale axes span lower κ z ePlus eMinus
      (fun p => cover p.1) (fun p => by
        rw [show 2 * (ρ / 2) = ρ by ring]
        simpa only [signedFalse p.1] using (hi p.1).1) plus minus profile
  have hHi (p : I × Bool) :
      ‖grazingReciprocalSite (2*Real.pi/d) (n p.1)‖ ≤ V*K :=
    by simpa only [signedFalse p.1] using (hi p.1).2
  have hHigh := (high 0 E index T n hn hL hK₁ hd hd₁ hScale axes span lower
    κ z ePlus eMinus (fun p => cover p.1) hHi plus minus profile).1
  have hAngular (order : ℕ) := angular order E index n hn z κ hε hε₁ hL hg hKd hScale
    hann hzr hzNorm (fun i => hHi (i,false))
    (fun i => by simpa only [signedFalse i] using hang (i,false)) cover axes span lower
  have hFee := grazingPilotScale_envelopeFee (show 0 < (N:ℝ) by exact_mod_cast hN)
    hσ hδ₀ hKN hdN
  have span' (j : Fin E.n) : ((E.tensor j, 0) : Slice) ∈
      Submodule.span ℝ (Set.range fun k => (((T ∘ index.symm) k, 0) : Slice)) := by
    rw [show (Set.range fun k => (((T ∘ index.symm) k, 0) : Slice)) =
      (Set.range fun p => ((T p, 0) : Slice)) from
      index.symm.surjective.range_comp (fun p => ((T p, 0) : Slice))]
    exact span j
  obtain ⟨correct, install⟩ := grazingInstalled_correction_of_span E (T ∘ index.symm) span'
  let label (j : Fin E.n) := (n (index.symm j).1, (index.symm j).2)
  have labelInj : Function.Injective label := by
    intro a b hab
    apply index.symm.injective
    exact Prod.ext (hn (congrArg Prod.fst hab))
      (congrArg (fun p : (Fin 3 → ℤ) × Bool => p.2) hab)
  have count := grazingReciprocalSlots_card label labelInj κ (δ := 2 * Real.pi)
    (by positivity) hB hK hd hScale (fun j => cover (index.symm j).1)
  let site (j : Fin E.n) := grazingReciprocalSite (2 * Real.pi / d) (n (index.symm j).1)
  refine ⟨hInfrared,hHigh,grazingSynthesis_of_tensorBounds E hL hK (hM 0) hR axes hHigh hInfrared,
    (hAngular 0).1,fun order => (hAngular order).2,?_⟩
  intro decayOrder
  have hTail := (high decayOrder E index T n hn hL hK₁ hd hd₁ hScale axes span lower
    κ z ePlus eMinus (fun p => cover p.1) hHi plus minus profile).2
  have hNarrow := narrow decayOrder E index T n hn hL hK₁ hd hd₁ hScale hFee axes span lower
    κ z ePlus eMinus (fun p => cover p.1) hHi plus minus profile radius hRadius
  have hStrong := strong decayOrder E index T n hn hL hK₁ hd hd₁ hScale hFee axes span lower
    κ z ePlus eMinus (fun p => cover p.1) hHi plus minus profile radius hRadius
  have hLow := low decayOrder E (T ∘ index.symm) hL hK hd hd₁ axes count
    (grazingRawGram_reindex index T lower) correct install z site (ePlus ∘ index.symm)
    (eMinus ∘ index.symm) (fun j => by
      rw [show 2 * (ρ / 2) = ρ by ring]
      exact (hi (index.symm j).1).1)
    (fun j => plus (index.symm j)) (fun j => minus (index.symm j)) (fun j => profile (index.symm j))
  have hInverse := grazingPairedInverseTail_of_low E κ decayOrder hK hd hd₁ hScale
    hρ' hQ (hDlow decayOrder) (hDstrong decayOrder) hFee hStrong hLow
  have hPositive := grazingPairedTail_normalized E κ decayOrder hK hd (hDstrong decayOrder) hFee hStrong
  have hP : 0 < (K * d^2)^decayOrder := by positivity
  have qp (j : Fin E.n) :=
    grazingFrequencyTail_of_weighted E κ hK₁
      (div_nonneg (mul_nonneg (pow_nonneg hQ _) (hDstrong decayOrder)) hP.le)
      (div_nonneg (Real.sqrt_nonneg _ : 0 ≤ Dinv decayOrder) hP.le) hPositive hInverse j
  have paired (j : Fin E.n) :
      let ε := ‖fieldScale c.hbar‖ * Real.sqrt c.hbar * (Dfreq decayOrder / (K * d^2)^decayOrder)
      frequencyTail ε (pairedCarriers κ radius) (E.q K j) ∧
        frequencyTail ε (pairedCarriers κ radius) (E.p K j) := by
    obtain ⟨hq, hp⟩ := qp j
    refine ⟨⟨hq.1,hq.2.trans ?_⟩, ⟨hp.1,hp.2.trans ?_⟩⟩
    · exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (le_max_left _ _) hP.le) (by positivity)
    · exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (le_max_right _ _) hP.le) (by positivity)
  exact ⟨hTail,hNarrow,hInverse,hLow,paired⟩

end QG.Scalar.Laboratory.NativePilotAdmission
