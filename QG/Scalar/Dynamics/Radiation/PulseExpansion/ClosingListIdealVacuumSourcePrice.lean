import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealVacuumSource
import QG.Scalar.Dynamics.Radiation.SoftModes.PulseRegionPrice

/-! A common annular price and spectral cap for the driven vacuum column. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ContDiff Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields QG.Spectral
open private radialSubpower_const radialSubpower_mul radialSubpower_rpow
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private freePrice_add from QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrices

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {H : Hilbert} {c : Constants} {N : ℕ}

private theorem idealVacuumSource_cap_mono (E : Spectrum H) {u : H.E} {a b : ℝ}
    (hab : a ≤ b) (ha : E.P (Iic a) u = u) : E.P (Iic b) u = u := by
  calc
    _ = E.P (Iic b) (E.P (Iic a) u) := congrArg _ ha.symm
    _ = u := by
      change (E.P (Iic b) * E.P (Iic a)) u = u
      rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic,
        inter_eq_right.mpr (Iic_subset_Iic.mpr hab), ha]

private theorem idealVacuumSource_scaled_graph (S : Sectors H) (c : Constants)
    {L B : ℝ} (hL : 0 < L) (hB : 0 ≤ B) {u : H.E}
    (hCap : (S.fock c.hbar).energy.P (Iic (B/L)) u = u) (m : ℕ) :
    (S.fock (L*c.hbar)).energy.graphBound m u ((1+B)^m * ‖u‖) := by
  let E := (S.fock c.hbar).energy
  have hMeas : Measurable (fun e : ℝ => powerSymbol m (L*e)) := (powerMeas m).comp (by fun_prop)
  have hCarried : ∀ᵐ e ∂E.law u, e ∈ Iic (B/L) := by
    rw [← hCap, projLaw E measurableSet_Iic]
    exact ae_restrict_mem measurableSet_Iic
  obtain ⟨z, hz, hzN⟩ := graphOfDomination hMeas bbOne.1 (graphOne E u)
    (show 0 ≤ (1+B)^m by positivity) (by
      filter_upwards [positiveAE (S.energyScale c.quantum).nonnegative u, hCarried] with e he₀ he
      have hUpper : L*e ≤ B := by
        simpa only [mul_comm] using (le_div_iff₀ hL).mp (show e ≤ B/L from he)
      have hBase : 0 ≤ 1+L*e := by positivity
      rw [powerSymbol, Real.rpow_natCast, Complex.norm_real,
        Real.norm_of_nonneg (pow_nonneg hBase _), Pi.one_apply, norm_one, mul_one]
      exact pow_le_pow_left₀ hBase (add_le_add_right hUpper 1) m)
  exact ⟨z, (pulse_scaled_energy_graph S c L m u z).mpr hz, hzN⟩

/-- The vacuum source costs a subpower norm and is supported below a subpower
multiple of the inverse dilation. One dilation tail works at every graph order. -/
theorem idealVacuumSource_price
    (P : WickVertexCubeFamily N) (R : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors H) {B : ℕ → Op H} (hB : PulseContacts P R ρ w S B)
    (V : ℕ → ℕ → Op H)
    (hV : ∀ k n : ℕ, let d := (2*w.C₁+1)*((k : ℝ)+1)
      IdealColourCutRow P R ρ w S d n (idealColourCutReferenceCap w d n)
        (idealColourCutReferenceProfile w d n) (V k n))
    (p : ℕ) {F : ℝ} (hF : 1 ≤ F) :
    ∃ (G : ℝ → ℝ) (G' : ℕ → ℝ → ℝ), subpower atTop id G 0 ∧
      (∀ m, subpower atTop id (G' m) 0) ∧
      ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ ∀ (i : Fin 2) (M : ℕ)
        (U : (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E),
        (∀ v : (idealColourEnergyPower S c).domain,
          Tendsto (fun k => idealColourCutReferencePrefix w S V i M k (v : H.E)) atTop (𝓝 (U v))) →
        ∀ {u : Amp} (hu : Amplitude u) (huW : Amplitude (weightAmp (softConcentrationWeight c 255) u)),
        (∀ k ∉ pulseRegion L p, u k = 0) → normAmp u ≤ F*L →
        let f := idealColourQuadratic S c U hu huW (idealVacuumSource_vacuum S c)
        ‖f‖ ≤ |G L| ∧ (S.fock c.hbar).energy.P (Iic (|G L|/L)) f = f ∧
          ∀ m : ℕ, (S.fock (L*c.hbar)).energy.graphBound m f (|G' m L|) := by
  obtain ⟨T, K, hK, hT, hBand⟩ := pulse_contact_bands P R hρ hρ₀ hρ₁ w S hB V hV
  let C (L : ℝ) := K*F*pulsePrefixPrice L p
  let W (L : ℝ) := pulseShellWidth w * pulseWidth L^(p+1)
  let G (L : ℝ) := C L + W L
  let G' (m : ℕ) (L : ℝ) := (1+|G L|)^m * |G L|
  have hG : subpower atTop id G 0 :=
    freePrice_add (radialSubpower_mul (radialSubpower_const _) (pulsePrefixPrice_subpower p))
      (radialSubpower_mul (radialSubpower_const _) (pulseWidth_pow (p+1)))
  have hAbs : subpower atTop id (fun L => |G L|) 0 := by
    intro ε hε
    simpa only [abs_abs] using hG ε hε
  refine ⟨G, G', hG, ?_, ?_⟩
  · intro m
    have hB : subpower atTop id (fun L => 1+|G L|) 0 := freePrice_add (radialSubpower_const 1) hAbs
    apply radialSubpower_mul _ hAbs
    simp only [← Real.rpow_natCast]
    exact radialSubpower_rpow (Nat.cast_nonneg m) hB (Eventually.of_forall fun _ => by positivity)
  filter_upwards [eventually_ge_atTop (1 : ℝ), pulseWidth_eventually p] with L hL hSize
  refine ⟨hL, ?_⟩
  intro i M U hU u hu huW hSupp hNorm f
  let J := wickVertexDyadic_colourBlockPrefix w.d i M
  let J' := J.filter fun n => (idealColourLocalRegion w n ∩ pulseRegion L p).Nonempty
  let Ω := idealVacuumSource_vacuum S c
  let E := (S.fock c.hbar).energy
  let Qn (n : ℕ) := idealColourQuadratic S c (T n) hu huW
  let rate (n : ℕ) := wickVertexDyadicStageLength (w.J n)^122 * (idealColourCutRadius w n)⁻¹
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hF₀ : 0 ≤ F := zero_le_one.trans hF
  have hC₀ : 0 ≤ C L := mul_nonneg (mul_nonneg hK hF₀)
    (zero_le_one.trans (pulsePrefixPrice_one hL p))
  have hW₀ : 0 ≤ W L := mul_nonneg (zero_le_one.trans (pulseShellWidth_one w))
    (pow_nonneg (zero_le_one.trans (pulseWidth_one hL)) _)
  have hGC : C L ≤ |G L| := (le_add_of_nonneg_right hW₀).trans (le_abs_self _)
  have hGW : W L ≤ |G L| := (le_add_of_nonneg_left hC₀).trans (le_abs_self _)
  have hVac (d : ℝ) (hd : 0 ≤ d) : E.P (Iic d) (Ω : H.E) = (Ω : H.E) := by
    have hv : Graph E.operator (Ω : H.E) ((0 : ℝ) • (Ω : H.E)) := by
      change Graph (S.fock c.hbar).energy.operator (S.fock c.hbar).o ((0 : ℝ) • (S.fock c.hbar).o)
      simpa only [zero_smul] using vacuum_energy (S.fock c.hbar)
    apply projectionFixed E measurableSet_Iic
    exact ((eigenLaw E 0 (Ω : H.E)).mp hv).mono fun e he => by simpa only [he, mem_Iic] using hd
  have hQsum : f = ∑ n ∈ J, Qn n Ω := by
    dsimp only [f, Qn, J, Ω]
    rw [← idealColourShell_sum_eq_prefix w S V T hT i M U hU,
      idealColourQuadratic_sum, LinearMap.sum_apply]
  have hBandN (n : ℕ) := (hBand n).2.2.2 hu huW
  have hShellNorm (n : ℕ) : ‖Qn n Ω‖ ≤ K*pulseShellCost w n u := by
    have hr : 0 < idealColourCutRadius w n := (hBandN n).radius
    have hCap := (hBandN n).cap 1 le_rfl Ω (hVac _ (by positivity))
    simpa only [mul_one, Ω, idealVacuumSource_vacuum, Subtype.coe_mk, S.vac_norm] using hCap
  have hDead (n : ℕ) (he : ¬ (idealColourLocalRegion w n ∩ pulseRegion L p).Nonempty) :
      Qn n Ω = 0 := by
    apply norm_le_zero_iff.mp
    exact (hShellNorm n).trans_eq (by simp [pulseShellCost, pulseRegion_unused hSupp he])
  have hRateN (n : ℕ) : 0 ≤ rate n := by
    dsimp only [rate]
    positivity [idealColourCut_radius_one w n, (idealColourCut_stage w n).1]
  have hJI : J' ⊆ pulseIndices w L p i := by
    intro n hn
    obtain ⟨hn, he⟩ := Finset.mem_filter.mp hn
    have h := (pulseRegion_shell w hL hSize he).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,
      (wickVertexDyadic_mem_colourBlockPrefix.mp hn).2, he⟩
    exact Nat.lt_iff_add_one_le.mpr (Nat.le_floor (by simpa using h))
  have hRate : (∑ n ∈ J', rate n) ≤ pulsePrefixPrice L p / L :=
    (Finset.sum_le_sum_of_subset_of_nonneg hJI (fun n _ _ => hRateN n)).trans
      (pulseIndices_rate w hL hSize i)
  have hPrice : ‖f‖ ≤ |G L| := by
    calc
      _ ≤ ∑ n ∈ J, ‖Qn n Ω‖ := by rw [hQsum]; exact norm_sum_le _ _
      _ = ∑ n ∈ J', ‖Qn n Ω‖ := (Finset.sum_subset (Finset.filter_subset _ _) (by
        intro n hn hn'
        rw [hDead n (fun he => hn' (Finset.mem_filter.mpr ⟨hn, he⟩)), norm_zero])).symm
      _ ≤ ∑ n ∈ J', K * (rate n * normAmp u) := Finset.sum_le_sum fun n _ =>
        (hShellNorm n).trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pulseLocal_norm w n hu) (hRateN n)) hK)
      _ = K * ((∑ n ∈ J', rate n) * normAmp u) := by rw [Finset.sum_mul, Finset.mul_sum]
      _ ≤ K * ((pulsePrefixPrice L p/L) * (F*L)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hRate hNorm (Real.sqrt_nonneg _)
          (by positivity [pulsePrefixPrice_one hL p])) hK
      _ = C L := by dsimp only [C]; field_simp
      _ ≤ _ := hGC
  have hShellCap (n : ℕ) : E.P (Iic (|G L|/L)) (Qn n Ω) = Qn n Ω := by
    by_cases he : (idealColourLocalRegion w n ∩ pulseRegion L p).Nonempty
    · have hR := (pulseRegion_shell w hL hSize he).2.2.2.1
      have hr : 0 < idealColourCutRadius w n := (hBandN n).radius
      have hWidth := pulseShellWidth_one w
      have hBound : (pulseShellWidth w-1)/idealColourCutRadius w n ≤ |G L|/L := by
        apply le_trans _ (div_le_div_of_nonneg_right hGW hL₀.le)
        rw [div_le_div_iff₀ hr hL₀]
        have hMul := mul_le_mul_of_nonneg_left ((div_le_iff₀ hr).mp hR)
          (zero_le_one.trans hWidth)
        dsimp only [W]
        nlinarith
      apply idealVacuumSource_cap_mono E hBound
      simpa only [zero_add] using (hBandN n).transfer 0 Ω (hVac 0 le_rfl)
    · rw [hDead n he, map_zero]
  have hCap : E.P (Iic (|G L|/L)) f = f := by
    rw [hQsum, map_sum]
    exact Finset.sum_congr rfl fun n _ => hShellCap n
  refine ⟨hPrice, hCap, fun m => ?_⟩
  obtain ⟨z, hz, hzN⟩ := idealVacuumSource_scaled_graph S c hL₀ (abs_nonneg (G L)) hCap m
  refine ⟨z, hz, hzN.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left hPrice (by positivity)).trans (le_abs_self (G' m L))

end QG.Scalar.Dynamics.Radiation
