import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealVacuumDefectAlgebra
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealVacuumSource
import QG.Scalar.Dynamics.Radiation.SoftModes.PulseRegionPrice

/-! The pointwise forced defect on the laboratory annulus. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ContDiff Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields QG.Spectral
open private idealVacuumDefect_bound from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealVacuumDefectAlgebra
open private idealVacuumSource_vacuum_power from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealVacuumSource
open private pulseCentre_zero from QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInnerGenerator
open private toAmp_zero from QG.Scalar.Fields.Operators.Restart
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private radialSubpower_const radialSubpower_mul from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private freePrice_add from QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrices

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {H : Hilbert} {c : Constants} {x : Realized c} {N : ℕ}

private def idealVacuumDefect_cost (w : SplittingWindows N c) (p : ℕ) (L : ℝ) : ℝ :=
  pulsePrefixPrice L p * (pulseShellWidth w + pulseWidth L^(p+1))

private theorem idealVacuumDefect_cost_subpower (w : SplittingWindows N c) (p : ℕ) :
    subpower atTop id (idealVacuumDefect_cost w p) 0 :=
  radialSubpower_mul (pulsePrefixPrice_subpower p)
    (freePrice_add (radialSubpower_const _) (pulseWidth_pow _))

private theorem idealVacuumDefect_cost_nonneg (w : SplittingWindows N c) (p : ℕ)
    {L : ℝ} (hL : 1 ≤ L) : 0 ≤ idealVacuumDefect_cost w p L :=
  mul_nonneg (zero_le_one.trans (pulsePrefixPrice_one hL p))
    (add_nonneg (zero_le_one.trans (pulseShellWidth_one w))
      (pow_nonneg (zero_le_one.trans (pulseWidth_one hL)) _))

private theorem idealVacuumDefect_prefix_cost (w : SplittingWindows N c) {L : ℝ} {p : ℕ}
    (hL : 1 ≤ L) (hSize : 6*pulseWidth L^p ≤ L) (i : Fin 2) (M : ℕ) {u : Amp}
    (hu : Amplitude u) (hSupp : ∀ k ∉ pulseRegion L p, u k = 0) :
    pulseQuadraticCost w L u (wickVertexDyadic_colourBlockPrefix w.d i M) ≤
      idealVacuumDefect_cost w p L / L * normAmp u := by
  let J := wickVertexDyadic_colourBlockPrefix w.d i M
  let J' := J.filter fun n => (idealColourLocalRegion w n ∩ pulseRegion L p).Nonempty
  have hIJ : J' ⊆ pulseIndices w L p i := by
    intro n hn
    obtain ⟨hn, he⟩ := Finset.mem_filter.mp hn
    have h := (pulseRegion_shell w hL hSize he).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,
      (wickVertexDyadic_mem_colourBlockPrefix.mp hn).2, he⟩
    exact Nat.lt_iff_add_one_le.mpr (Nat.le_floor (by simpa using h))
  have hZero (n : ℕ) (hn : n ∈ J) (hn' : n ∉ J') :
      pulseShellCost w n u * (pulseShellWidth w + idealColourCutRadius w n/L) = 0 := by
    have he : ¬ (idealColourLocalRegion w n ∩ pulseRegion L p).Nonempty :=
      fun he => hn' (Finset.mem_filter.mpr ⟨hn, he⟩)
    simp [pulseShellCost, pulseRegion_unused hSupp he]
  have hNonneg (n : ℕ) : 0 ≤ pulseShellCost w n u *
      (pulseShellWidth w + idealColourCutRadius w n/L) :=
    mul_nonneg (pulseShellCost_nonnegative w n u)
      (add_nonneg (zero_le_one.trans (pulseShellWidth_one w)) (div_nonneg
        (zero_le_one.trans (idealColourCut_radius_one w n)) (zero_le_one.trans hL)))
  calc
    _ = pulseQuadraticCost w L u J' := (Finset.sum_subset (Finset.filter_subset _ _) hZero).symm
    _ ≤ pulseQuadraticCost w L u (pulseIndices w L p i) :=
      Finset.sum_le_sum_of_subset_of_nonneg hIJ (fun n _ _ => hNonneg n)
    _ ≤ _ := (pulseIndices_cost w hL hSize i hu).trans_eq (by
      dsimp only [idealVacuumDefect_cost]
      rw [div_eq_mul_inv, div_eq_mul_inv]
      ring)

private theorem idealVacuumDefect_affine_graph (S : Sectors H) (h p : ℝ)
    {Y : H.E} {B b : ℝ} (hb : |b| ≤ 1) (hY : (S.fock h).energy.graphBound p Y B) :
    (S.fock h).energy.graphBound p (S.vac + b • Y) (1+B) := by
  let E := (S.fock h).energy
  obtain ⟨z, hz, hzN⟩ := hY
  have hv := idealVacuumSource_vacuum_power S h p
  refine ⟨S.vac + b • z, graphMem.mpr ?_, ?_⟩
  · have hs := (E.power p).graph.smul_mem (b : ℂ) (graphMem.mp hz)
    simpa only [Prod.smul_mk, Prod.mk_add_mk, Complex.coe_smul] using
      (E.power p).graph.add_mem (graphMem.mp hv) hs
  · exact (norm_add_le _ _).trans (add_le_add (S.vac_norm.le) (by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans hzN))

private theorem idealVacuumDefect_scaled_lab (S : Sectors H) (c : Constants) {L : ℝ}
    (hL : 1 ≤ L) (m : ℕ) {u : H.E} {B : ℝ}
    (hu : (S.fock (L*c.hbar)).energy.graphBound m u B) :
    (S.fock c.hbar).energy.graphBound m u B := by
  let E := (S.fock c.hbar).energy
  obtain ⟨z, hz, hzN⟩ := hu
  have hm : Measurable (fun e : ℝ => powerSymbol m (L*e)) := (powerMeas m).comp (by fun_prop)
  obtain ⟨a, ha, haN⟩ := graphOfDomination (powerMeas (m : ℝ)) hm
    ((pulse_scaled_energy_graph S c L m u z).mp hz) zero_le_one (by
      filter_upwards [positiveAE (S.energyScale c.quantum).nonnegative u] with e he
      have hLe : e ≤ L*e := le_mul_of_one_le_left he hL
      have hL₀ := zero_le_one.trans hL
      rw [powerSymbol, powerSymbol, Real.rpow_natCast, Real.rpow_natCast, one_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (by positivity) (add_le_add_right hLe 1) m)
  exact ⟨a, ha, (by simpa only [one_mul] using haN : ‖a‖ ≤ ‖z‖).trans hzN⟩

/-- The driven defect has a relative quadratic price and an arbitrary
inverse-dilation cut error on both signed colours. -/
theorem idealVacuumOrbit_pointwise_defect
    (P : WickVertexCubeFamily N) (R : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors x.H) {B₀ : ℕ → Op x.H}
    (hB₀ : PulseContacts P R ρ w S B₀) (V : ℕ → ℕ → Op x.H)
    (hV : ∀ k n : ℕ, let d := (2*w.C₁+1)*((k : ℝ)+1)
      IdealColourCutRow P R ρ w S d n (idealColourCutReferenceCap w d n)
        (idealColourCutReferenceProfile w d n) (V k n))
    (T : ℕ → Fin 2 → (idealColourEnergyPower S c).domain →ₗ[ℂ] x.H.E)
    (hT : ∀ M i (v : (idealColourEnergyPower S c).domain),
      Tendsto (fun k => idealColourCutReferencePrefix w S V i M k (v : x.H.E)) atTop (𝓝 (T M i v)))
    (U : Fin 2 → ℕ → ℕ → Op x.H) (hApprox : PulseColourApprox S w U T)
    (p j : ℕ) (A : ℕ → ℝ) {F : ℝ} (hF : 1 ≤ F) {G : ℝ → ℝ} (hG : subpower atTop id G 0) :
    ∃ K : ℝ → ℝ, subpower atTop id K 0 ∧
      ∀ᶠ L : ℝ in atTop, ∀ M : ℕ, ∀ᶠ k : ℕ in atTop, ∀ i : Fin 2,
        let A₀ := idealColourFinitePrefix w S U i M k
        let J := wickVertexDyadic_colourBlockPrefix w.d i M
        let R₀ := pulseContactBlock S B₀ J
        let E := (S.fock (L*c.hbar)).energy
        ∀ {b : ℝ}, |b| ≤ 1 →
        ∀ {u X : Amp} (hu : Amplitude u) (huW : Amplitude (weightAmp (softConcentrationWeight c 255) u))
          (hX : Amplitude X) (_hXW : Amplitude (weightAmp (softConcentrationWeight c 255) X)),
        (∀ η ∉ pulseRegion L p, u η = 0) → (∀ η ∉ pulseRegion L p, X η = 0) →
        normAmp u ≤ F*L → normAmp X ≤ F*L*|b| → normAmp (X - b • u) ≤ |G L| * L*b^2 →
        ∀ {y : Amp}, PulseCentre c L A y → X = dilate L (L • toAmp c y) →
        ∀ {g : Amp}, Amplitude g →
          Amplitude (weightAmp (labelWeight 1) (idealColourVelocity S c R₀ hX - g)) →
          normAmp (weightAmp (labelWeight 1) (idealColourVelocity S c R₀ hX - g)) ≤ b^2 →
        let f := idealColourQuadratic S c (T M i) hu huW (idealVacuumSource_vacuum S c)
        let r := (idealColourSymbol S R₀ X X).re
        ∀ {Y : x.H.E}, ‖Y‖ ≤ |G L| → E.graphBound 1 Y (|G L|) →
          E.graphBound (pulseCutOrder j) Y (|G L|) →
        let v := S.vac + b • Y
        ∀ {z : x.H.E},
          (∃ Z : Spectrum x.H, Stone Z (fun s => S.displacement (s • g)) ∧ Graph Z.operator v z) →
          ‖idealVacuumOrbit_defect S A₀ (-1/c.hbar) X r b f v z‖ ≤ |K L| * (b^2+L^(-(j:ℝ))) := by
  obtain ⟨C, hC, hPrefix⟩ := pulse_prefix_price P R hρ hρ₀ hρ₁ w S hB₀ V hV
  obtain ⟨C₀, hC₀, hDefect⟩ := idealVacuumDefect_bound S c
  let κ : ℝ := -1/c.hbar
  let B (L : ℝ) := 1+|G L|
  let Qprice (L : ℝ) := (C * idealVacuumDefect_cost w p L) * ((1+F)*|G L|)
  let K (L : ℝ) := |κ| * Qprice L + C₀ * B L + (2*|κ|) * B L
  have hAbs : subpower atTop id (fun L => |G L|) 0 := by
    intro ε hε
    simpa only [abs_abs] using hG ε hε
  have hB : subpower atTop id B 0 := freePrice_add (radialSubpower_const _) hAbs
  have hQprice : subpower atTop id Qprice 0 :=
    radialSubpower_mul (radialSubpower_mul (radialSubpower_const _) (idealVacuumDefect_cost_subpower w p))
      (radialSubpower_mul (radialSubpower_const _) hAbs)
  refine ⟨K, freePrice_add (freePrice_add (radialSubpower_mul (radialSubpower_const _) hQprice)
    (radialSubpower_mul (radialSubpower_const _) hB))
    (radialSubpower_mul (radialSubpower_const _) hB), ?_⟩
  filter_upwards [hApprox A j, eventually_ge_atTop (1 : ℝ), pulseWidth_eventually p] with L hApproxL hL hSize
  intro M
  filter_upwards [hApproxL M] with k hk
  intro i A₀ J R₀ E b hb u X hu huW hX hXW huSupp hXSupp _ hXNorm hDiffNorm y hy hXL
    g hg hδW hδN f r Y hYNorm hYFirst hYTop v z hz
  let Ω := idealVacuumSource_vacuum S c
  let D := S.displacement X
  let B₁ := B L
  let ε := L^(-(j:ℝ))
  let v₀ := (S.scaling L).symm v
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hB₁ : 0 ≤ B₁ := by dsimp only [B₁, B]; positivity
  have hF₀ : 0 ≤ F := zero_le_one.trans hF
  have hCost₀ := idealVacuumDefect_cost_nonneg w p hL
  obtain ⟨hGraph, hSelf, hSymbol, hQuad⟩ := hPrefix i M (T M i) (hT M i)
  have hvN : ‖v‖ ≤ B₁ := by
    change ‖S.vac + b • Y‖ ≤ _
    refine (norm_add_le _ _).trans (add_le_add S.vac_norm.le ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans hYNorm
  have hv₀N : ‖v₀‖ ≤ B₁ := by
    dsimp only [v₀]
    rwa [LinearIsometryEquiv.norm_map]
  have hVFirst : E.graphBound 1 v B₁ := idealVacuumDefect_affine_graph S (L*c.hbar) 1 hb hYFirst
  have hVTop : E.graphBound (pulseCutOrder j) v B₁ :=
    idealVacuumDefect_affine_graph S (L*c.hbar) (pulseCutOrder j) hb hYTop
  have hV₀Top : (S.fock c.hbar).energy.graphBound (pulseCutOrder j) v₀
      (B₁*(L^(181/200:ℝ))^(pulseCutOrder j)) := by
    obtain ⟨a, ha, haN⟩ := rareReturn_ordered_scaledPrice S c hL₀ hVTop
    refine ⟨a, ha, haN.trans (le_mul_of_one_le_right hB₁ ?_)⟩
    exact one_le_pow₀ (Real.one_le_rpow hL (by norm_num))
  have hLeft := hk i hv₀N hV₀Top (pulseCentre_zero hL hy)
  have hRight := hk i hv₀N hV₀Top hy
  dsimp only [v₀] at hLeft hRight
  simp only [toAmp_zero, smul_zero, S.displacement_zero, LinearIsometryEquiv.apply_symm_apply] at hLeft
  simp only [S.scaling_displacement hL₀ (line_valid hy.amplitude L), ← hXL,
    LinearIsometryEquiv.apply_symm_apply] at hRight
  obtain ⟨hv, hCut₀⟩ := hLeft
  obtain ⟨hvD, hCut₁⟩ := hRight
  let vD : (idealColourEnergyPower S c).domain := ⟨v, hv⟩
  have hYLab : Y ∈ (idealColourEnergyPower S c).domain := by
    obtain ⟨a, ha, _⟩ := idealVacuumDefect_scaled_lab S c hL (pulseCutOrder j) hYTop
    have hm : (253 : ℝ) ≤ (pulseCutOrder j : ℝ) := by
      exact_mod_cast (show 253 ≤ pulseCutOrder j by unfold pulseCutOrder; omega)
    obtain ⟨_, hLab, _⟩ := powerMono (S.energyScale c.quantum).nonnegative hm ha
    exact hLab.choose
  let YD : (idealColourEnergyPower S c).domain := ⟨Y, hYLab⟩
  let QX := idealColourQuadratic S c (T M i) hX hXW
  have huSub : Amplitude (X - b • u) := amplitude_sub hX (line_valid hu b)
  have huSubW : Amplitude (weightAmp (softConcentrationWeight c 255) (X - b • u)) := by
    rw [weightAmp_sub, weightAmp_real_smul]
    exact amplitude_sub hXW (line_valid huW b)
  have hSubSupp (η : Space3) (hη : η ∉ pulseRegion L p) : (X - b • u) η = 0 := by
    change X η - b • u η = 0
    rw [hXSupp η hη, huSupp η hη, smul_zero, sub_zero]
  let QSub := idealColourQuadratic S c (T M i) huSub huSubW
  have hQSub : QSub Ω = QX Ω - b • f :=
    idealColourQuadratic_centre_sub_smul S c (T M i) hGraph hSymbol b hX hXW hu huW huSub huSubW Ω
  have hvSplit : vD = Ω + b • YD := Subtype.ext rfl
  have hQSmul : QX (b • YD) = b • QX YD := by
    rw [← Complex.coe_smul b YD, map_smul, Complex.coe_smul]
  have hQId : QX vD - b • f = QSub Ω + b • QX YD := by
    rw [hvSplit, map_add, hQSmul, hQSub]
    abel
  have hQSubN : ‖QSub Ω‖ ≤ C * idealVacuumDefect_cost w p L * (|G L| * b^2) := by
    calc
      _ ≤ C * pulseQuadraticCost w L (X-b • u) J * ‖S.vac‖ :=
        hQuad hL₀ huSub huSubW Ω (idealVacuumSource_vacuum_power S (L*c.hbar) 1)
      _ ≤ C * (idealVacuumDefect_cost w p L / L * normAmp (X-b • u)) := by
        rw [S.vac_norm, mul_one]
        exact mul_le_mul_of_nonneg_left (idealVacuumDefect_prefix_cost w hL hSize i M huSub hSubSupp) hC
      _ ≤ C * (idealVacuumDefect_cost w p L / L * (|G L| * L*b^2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDiffNorm (div_nonneg hCost₀ hL₀.le)) hC
      _ = _ := by field_simp
  have hQXN : ‖QX YD‖ ≤ (C * idealVacuumDefect_cost w p L) * F * |b| * |G L| := by
    obtain ⟨a, ha, haN⟩ := hYFirst
    calc
      _ ≤ C * pulseQuadraticCost w L X J * ‖a‖ := hQuad hL₀ hX hXW YD ha
      _ ≤ C * (idealVacuumDefect_cost w p L / L * (F*L*|b|)) * |G L| := by
        have hQ : pulseQuadraticCost w L X J ≤ idealVacuumDefect_cost w p L / L * (F*L*|b|) :=
          (idealVacuumDefect_prefix_cost w hL hSize i M hX hXSupp).trans
            (mul_le_mul_of_nonneg_left hXNorm (div_nonneg hCost₀ hL₀.le))
        exact mul_le_mul (mul_le_mul_of_nonneg_left hQ hC) haN (norm_nonneg _)
          (by positivity)
      _ = _ := by field_simp
  have hQRes : ‖QX vD - b • f‖ ≤ Qprice L * b^2 := by
    rw [hQId]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact (add_le_add hQSubN (mul_le_mul_of_nonneg_left hQXN (abs_nonneg b))).trans_eq (by
      dsimp only [Qprice]
      rw [← sq_abs b]
      ring)
  obtain ⟨z₁, hz₁, hz₁N⟩ := hVFirst
  have h := hDefect hL hSelf hGraph hSymbol hX hXW hg hδW vD hvD
    (b := b) (f := f) hz₁ hz hCut₀ hCut₁
  refine h.trans ?_
  have hStonePrice :
      C₀ * normAmp (weightAmp (labelWeight 1) (idealColourVelocity S c R₀ hX - g)) * ‖z₁‖ ≤
        (C₀ * B₁) * b^2 := by
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hδN hC₀.le) hz₁N (norm_nonneg _)
      (mul_nonneg hC₀.le (sq_nonneg b))).trans_eq (by ring)
  have hAll := add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add hQRes
      (show ε*B₁+ε*B₁ ≤ ε*B₁+ε*B₁ from le_rfl)) (abs_nonneg κ)) hStonePrice
  refine hAll.trans ?_
  change |κ| * (Qprice L*b^2 + (ε*B₁+ε*B₁)) + (C₀*B₁)*b^2 ≤ _
  refine le_trans (show _ ≤ K L*(b^2+ε) from ?_) ?_
  · have hQ₀ : 0 ≤ Qprice L := by dsimp only [Qprice]; positivity
    dsimp only [K, B₁]
    nlinarith [mul_nonneg (mul_nonneg (abs_nonneg κ) hQ₀) (Real.rpow_nonneg hL₀.le (-(j:ℝ))),
      mul_nonneg (mul_nonneg hC₀.le hB₁) (Real.rpow_nonneg hL₀.le (-(j:ℝ))),
      mul_nonneg (mul_nonneg (abs_nonneg κ) hB₁) (sq_nonneg b)]
  · exact mul_le_mul_of_nonneg_right (le_abs_self _) (add_nonneg (sq_nonneg _) (Real.rpow_nonneg hL₀.le _))

end QG.Scalar.Dynamics.Radiation
