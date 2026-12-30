import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourVelocityLaws

/-! The ordinary velocity of a physical shell is supported on its radial region. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Scattering Fields
open private idealColourPower_one_add from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourTranslatePolynomial
open private idealColourPolar_comm from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourExtractPolynomial
open private idealColourPolar_two idealColourAmp_ae_zero from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourVelocityPolar
open private idealColourVelocityBra idealColourVelocityBra_smul idealColourVelocity_pair
  idealColourLinearSymbol_bra from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourVelocityRiesz
open private idealColourVelocity_eq_of_pair idealColourPower_one_sub from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourVelocityLaws
open private idealColourContact_selfAdjoint from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourSymbolBlocks
open private idealColourLocalRegion_measurable from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourLocalContact
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {H : Hilbert} {c : Constants} {N : ℕ}

private theorem idealColourVelocityBra_zero (S : Sectors H) (R : Op H) {X : Amp} (hX : Amplitude X) :
    idealColourVelocityBra S R X 0 = 0 := by
  simpa only [zero_smul, map_zero, zero_mul] using
    idealColourVelocityBra_smul S R hX zero_amplitude (0 : ℂ)

private theorem idealColourVelocityBra_odd_test (S : Sectors H) (R : Op H) {X a : Amp}
    (hX : Amplitude X) (ha : Amplitude a) :
    2 * idealColourVelocityBra S R X a =
      idealColourSymbol S R (X+a) X - idealColourSymbol S R (X-a) X := by
  have hOne : datedGapPower S 1 (X+a) - datedGapPower S 1 (X-a) = (2 : ℂ) • datedGapPower S 1 a := by
    rw [idealColourPower_one_add S hX ha, idealColourPower_one_sub S hX ha, two_smul]
    abel
  unfold idealColourVelocityBra idealColourSymbol
  rw [add_sub_add_comm, ← inner_sub_left, ← inner_sub_left, ← idealColourPolar_two S hX ha,
    hOne, idealColourPolar_comm S X]
  simp only [inner_smul_left, map_ofNat, mul_add]

private theorem idealColourVelocityBra_eq_of_test_agreement
    (P : WickVertexCubeFamily N) (R : WickShellRamp) (ρ : ℝ → ℝ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors H) (n : ℕ) (B : Op H)
    (hB : ∀ x y : H.E, ⟪x, B y⟫_ℂ = (Real.sqrt (idealColourCutRadius w n) : ℂ) *
      (idealColourContact P R ρ w S 0 n x y + conj (idealColourContact P R ρ w S 0 n y x)))
    {X a b : Amp} (hX : Amplitude X) (ha : Amplitude a) (hb : Amplitude b)
    (h : EqOn a b (idealColourLocalRegion w n)) :
    idealColourVelocityBra S (wickVertexDyadic_physicalSymmetry S B) X a =
      idealColourVelocityBra S (wickVertexDyadic_physicalSymmetry S B) X b := by
  apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
  have hPlus : EqOn (X+a) (X+b) (idealColourLocalRegion w n) := fun k hk => congrArg (X k + ·) (h hk)
  have hMinus : EqOn (X-a) (X-b) (idealColourLocalRegion w n) := fun k hk => congrArg (X k - ·) (h hk)
  rw [idealColourVelocityBra_odd_test S _ hX ha, idealColourVelocityBra_odd_test S _ hX hb,
    idealColourLocal_symbol_eq P R ρ hρ₀ hρ₁ w S n B hB
      (amplitude_add hX ha) (amplitude_add hX hb) hX hX hPlus (fun _ _ => rfl),
    idealColourLocal_symbol_eq P R ρ hρ₀ hρ₁ w S n B hB
      (amplitude_sub hX ha) (amplitude_sub hX hb) hX hX hMinus (fun _ _ => rfl)]

/-- The shell velocity is supported almost everywhere on the radial region.
It agrees with the velocity computed from the restricted centre and has the
same bound using only the amplitude norm on that region. -/
theorem idealColourVelocity_shell_local
    (P : WickVertexCubeFamily N) (R : WickShellRamp) (ρ : ℝ → ℝ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors H) (n : ℕ) (B : Op H)
    (hB : ∀ x y : H.E, ⟪x, B y⟫_ℂ = (Real.sqrt (idealColourCutRadius w n) : ℂ) *
      (idealColourContact P R ρ w S 0 n x y + conj (idealColourContact P R ρ w S 0 n y x)))
    {X : Amp} (hX : Amplitude X) :
    let A := wickVertexDyadic_physicalSymmetry S B
    let g := idealColourVelocity S c A hX
    (∀ᵐ k ∂volume, k ∉ idealColourLocalRegion w n → g k = 0) ∧
      (g =ᵐ[volume] idealColourVelocity S c A (idealColourLocalCenter_amplitude w n hX).1) ∧
      normAmp g ≤ (4/c.hbar)*‖A‖*(normAmp (idealColourLocalCenter w n X))^2 := by
  intro A g
  let J := idealColourLocalRegion w n
  have hA : IsSelfAdjoint A := wickVertexDyadic_physicalSymmetry_selfAdjoint S _
    (idealColourContact_selfAdjoint _ _ _ hB)
  have hg : Amplitude g := idealColourVelocity_amplitude S c A hX
  let outside := Jᶜ.indicator g
  have hOutside : Amplitude outside := amplitude_indicator hg (idealColourLocalRegion_measurable w n).compl
  have hJ : EqOn outside 0 J := fun k hk => indicator_of_notMem (show k ∉ Jᶜ from by simpa using hk) _
  have hPair : pairAmp outside g = 0 := by
    change pairAmp outside (idealColourVelocity S c A hX) = 0
    rw [idealColourVelocity_pair S c A hX hOutside,
      idealColourVelocityBra_eq_of_test_agreement P R ρ hρ₀ hρ₁ w S n B hB hX hOutside zero_amplitude hJ,
      idealColourVelocityBra_zero S A hX, mul_zero]
  have hSelf : pairAmp outside outside = pairAmp outside g := by
    apply integral_congr_ae
    apply ae_of_all
    intro k
    by_cases hk : k ∈ J
    · simp [outside, hk]
    · simp [outside, hk]
  have hInner : ⟪ampLp outside, ampLp outside⟫_ℂ = 0 :=
    (ampLp_inner hOutside hOutside).trans (hSelf.trans hPair)
  have hOut := inner_self_eq_zero.mp hInner
  have hNorm : normAmp outside = 0 := by rw [← ampLp_norm hOutside, hOut, norm_zero]
  have hSupport : ∀ᵐ k ∂volume, k ∉ J → g k = 0 := by
    filter_upwards [idealColourAmp_ae_zero hOutside hNorm] with k hk hnot
    simpa only [outside, indicator_of_mem (show k ∈ Jᶜ from hnot), Pi.zero_apply] using hk
  let Z := idealColourLocalCenter w n X
  let hZ := (idealColourLocalCenter_amplitude w n hX).1
  let gZ := idealColourVelocity S c A hZ
  have hgZ : Amplitude gZ := idealColourVelocity_amplitude S c A hZ
  have hEqual : g =ᵐ[volume] gZ := by
    apply idealColourVelocity_eq_of_pair hg hgZ
    intro a ha
    have hLin := (idealColourLocal_symbols P R ρ hρ₀ hρ₁ w S n B hB hX ha zero_amplitude).2.1
    change idealColourLinearSymbol S A Z a 0 = idealColourLinearSymbol S A X a 0 at hLin
    rw [idealColourLinearSymbol_bra S hA, idealColourLinearSymbol_bra S hA,
      idealColourVelocityBra_zero S A hZ, idealColourVelocityBra_zero S A hX,
      map_zero, add_zero, add_zero] at hLin
    change pairAmp a (idealColourVelocity S c A hX) = pairAmp a (idealColourVelocity S c A hZ)
    rw [idealColourVelocity_pair S c A hX ha, idealColourVelocity_pair S c A hZ ha, hLin]
  refine ⟨hSupport, hEqual, ?_⟩
  rw [← ampLp_norm hg, ampLp_congr hg hgZ hEqual, ampLp_norm hgZ]
  exact idealColourVelocity_norm S c A hZ

end QG.Scalar.Dynamics.Radiation
