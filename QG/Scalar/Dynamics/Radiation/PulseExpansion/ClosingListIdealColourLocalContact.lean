import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourShell

/-! The individual shell contact depends only on the labels on its physical annulus. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Removal Scattering Fields
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private weightAmp_budget from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private idealColourContact_cartesian idealColourContact_reverse_zero from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourSymbolBlocks
open private cartesianShellContact cartesianShellContact_supported from QG.Scalar.Fields.Returns.Closing.RareReturnMaximalOpeningGraph
open private datedGap_contact_congr datedGap_raw_empty from QG.Scalar.Scattering.DatedPackets.DatedGapSpectator
open private wickVertexCubeKernelWave from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCubeKernel
open private idealColourPower_wave from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourTranslatePolynomial

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {N : ℕ} {H : Hilbert}

/-- The lab-momentum annulus used to localize the centre of an original shell. -/
def idealColourLocalRegion (w : SplittingWindows N c) (n : ℕ) : Set Space3 :=
  {k | ‖k‖ ∈ Icc (1/(24*idealColourCutRadius w n*wickVertexDyadicStageLength (w.J n)))
    (6/idealColourCutRadius w n)}

/-- The centre restricted by the literal radial indicator. -/
def idealColourLocalCenter (w : SplittingWindows N c) (n : ℕ) (X : Amp) : Amp :=
  (idealColourLocalRegion w n).indicator X

private theorem idealColourLocalRegion_measurable (w : SplittingWindows N c) (n : ℕ) :
    MeasurableSet (idealColourLocalRegion w n) := measurableSet_Icc.preimage measurable_norm

/-- The compact annulus supplies the graph weight for a centre that is only an amplitude. -/
theorem idealColourLocalCenter_amplitude (w : SplittingWindows N c) (n : ℕ)
    {X : Amp} (hX : Amplitude X) :
    Amplitude (idealColourLocalCenter w n X) ∧
      Amplitude (weightAmp (softConcentrationWeight c 255) (idealColourLocalCenter w n X)) := by
  let J := idealColourLocalRegion w n
  let W := softConcentrationWeight c 255
  let F := J.indicator W
  let r := idealColourCutRadius w n
  have hJ : MeasurableSet J := idealColourLocalRegion_measurable w n
  have hW : Measurable W := by
    change Measurable (fun k : Space3 => (1+‖k‖)^255 * Real.sqrt (c.hbar*‖k‖))
    fun_prop
  have hF : Measurable F := hW.indicator hJ
  have hEq : weightAmp W (J.indicator X) = weightAmp F X := by
    funext k
    by_cases hk : k ∈ J <;> simp [F, weightAmp, hk]
  refine ⟨amplitude_indicator hX hJ, ?_⟩
  change Amplitude (weightAmp W (J.indicator X))
  rw [hEq]
  have hOne : weightAmp (fun _ => 1) X = X := by
    funext k
    simp [weightAmp]
  have h1 : Amplitude (weightAmp (fun _ => 1) X) := by rwa [hOne]
  let C := (7 : ℝ)^255 * Real.sqrt (c.hbar*6)
  apply (weightAmp_budget hX hF h1 (by positivity : 0 ≤ C) (fun k => ?_)).1
  by_cases hk : k ∈ J
  · have hk' : ‖k‖ ≤ 6/r := (show ‖k‖ ∈ Icc _ (6/r) from hk).2
    have hr : 1 ≤ r := idealColourCut_radius_one w n
    have hNorm : ‖k‖ ≤ 6 := hk'.trans (div_le_self (by norm_num) hr)
    rw [show F k = W k from indicator_of_mem hk _, abs_one, mul_one]
    dsimp only [W, softConcentrationWeight, C]
    rw [abs_of_nonneg (by positivity)]
    gcongr <;> linarith [c.quantum]
  · rw [show F k = 0 from indicator_of_notMem hk _, abs_zero, abs_one, mul_one]
    positivity

private theorem idealColourLocalRegion_contains (w : SplittingWindows N c) (n : ℕ) :
    wickVertexPhysicalShell (idealColourCutRadius w n) (wickVertexDyadicStageLength (w.J n)) ⊆
      idealColourLocalRegion w n := by
  let r := idealColourCutRadius w n
  let ℓ := wickVertexDyadicStageLength (w.J n)
  have hr : 0 < r := zero_lt_one.trans_le (idealColourCut_radius_one w n)
  have hℓ : 0 < ℓ := zero_lt_one.trans_le (idealColourCut_stage w n).1
  intro k hk
  change ‖k‖ ∈ Icc (1/(4*r*ℓ)) r⁻¹ at hk
  change ‖k‖ ∈ Icc (1/(24*r*ℓ)) (6/r)
  refine ⟨?_, hk.2.trans ?_⟩
  · apply le_trans _ hk.1
    apply one_div_le_one_div_of_le (by positivity)
    have h := mul_nonneg hr.le hℓ.le
    nlinarith
  · rw [← one_div]
    gcongr
    norm_num

/-- A zero-spectator contact between coherent powers is unchanged when the
bra and ket labels agree on the radial region containing all three active legs. -/
theorem idealColourLocal_contact_eq
    (P : WickVertexCubeFamily N) (R : WickShellRamp) (ρ : ℝ → ℝ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors H) (n : ℕ)
    {f f' g g' : Amp} (hf : Amplitude f) (hf' : Amplitude f') (hg : Amplitude g) (hg' : Amplitude g')
    (hF : EqOn f f' (idealColourLocalRegion w n)) (hG : EqOn g g' (idealColourLocalRegion w n)) :
    idealColourContact P R ρ w S 0 n (datedGapPower S 2 f) (datedGapPower S 1 g) =
      idealColourContact P R ρ w S 0 n (datedGapPower S 2 f') (datedGapPower S 1 g') := by
  let r := idealColourCutRadius w n
  let ℓ := wickVertexDyadicStageLength (w.J n)
  have hr : 0 < r := zero_lt_one.trans_le (idealColourCut_radius_one w n)
  have hℓ : 0 < ℓ := zero_lt_one.trans_le (idealColourCut_stage w n).1
  rw [idealColourContact_cartesian P R ρ hρ₀ hρ₁, idealColourContact_cartesian P R ρ hρ₀ hρ₁]
  apply integral_congr_ae
  refine (datedGap_contact_congr c R ρ ℓ r (idealColourPower_wave S 2 hf)
    (idealColourPower_wave S 1 hg)).trans (EventuallyEq.trans ?_
    (datedGap_contact_congr c R ρ ℓ r (idealColourPower_wave S 2 hf') (idealColourPower_wave S 1 hg')).symm)
  apply ae_of_all
  intro p
  let q := wickVertexContactMomenta p
  by_cases hc : relativeEntry_wickShellGapCutoff R ρ c.hbar ℓ 1 (r • q) = 0
  · simp only [cartesianShellContact, show wickVertexContactMomenta p = q from rfl, hc,
      Complex.ofReal_zero, zero_mul, Finset.sum_const_zero]
  have hSupport (j : Fin 3) : wickVertexMomenta q j ∈ idealColourLocalRegion w n :=
    idealColourLocalRegion_contains w n (cartesianShellContact_supported c R ρ hρ₀ hρ₁ hℓ hr q hc j)
  have hPair : modeProd f (regularPairChart p.2) = modeProd f' (regularPairChart p.2) := by
    unfold modeProd
    apply Finset.prod_congr rfl
    intro j _
    fin_cases j
    · exact congrFun (hF (hSupport 0)) _
    · exact congrFun (hF (hSupport 1)) _
  have hSingle (d : Spins 1) : modeProd g ((fun _ => p.2.1), d) = modeProd g' ((fun _ => p.2.1), d) := by
    unfold modeProd
    apply Finset.prod_congr rfl
    intro j _
    exact congrFun (hG (hSupport 2)) _
  have hWave (d : Spins 1) :
      wickVertexCubeKernelWave (exponentialSector f 2) (exponentialSector g 1) d p =
      wickVertexCubeKernelWave (exponentialSector f' 2) (exponentialSector g' 1) d p := by
    simp only [wickVertexCubeKernelWave, datedGap_raw_empty (d := 2), datedGap_raw_empty (d := 1), hPair, hSingle]
  simp only [cartesianShellContact, hWave]

end QG.Scalar.Dynamics.Radiation
