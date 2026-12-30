import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseWickPrefix
import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInnerGenerator
import QG.Scalar.Fields.Operators.OrdinaryGraphLinear

/-! Cancellation against the scalar equation and the actual ordinary
velocity. The small error of a finite centre expansion is allowed in
the ordinary laboratory label norm. -/

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields QG.Spectral

variable {H : Hilbert} {c : Constants} {N : ℕ} {S : Sectors H}

theorem pulse_first_lab_graph {L : ℝ} (hL : 1 ≤ L) {v z : H.E}
    (h : Graph ((S.fock (L*c.hbar)).energy.power 1) v z) :
    (S.fock c.hbar).energy.graphBound 1 v ‖z‖ := by
  let E := (S.fock c.hbar).energy
  have hm : Measurable (fun e : ℝ => powerSymbol 1 (L*e)) := (powerMeas 1).comp (by fun_prop)
  have hG := (pulse_scaled_energy_graph S c L 1 v z).mp h
  have hB : ∀ᵐ e ∂E.law v, ‖powerSymbol 1 e‖ ≤ 1 * ‖powerSymbol 1 (L*e)‖ := by
    filter_upwards [positiveAE (S.energyScale c.quantum).nonnegative v] with e he
    have hL₀ := zero_le_one.trans hL
    rw [powerSymbol,powerSymbol,Real.rpow_one,Real.rpow_one,one_mul,Complex.norm_real,
      Complex.norm_real,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
    exact add_le_add_right (le_mul_of_one_le_left he hL) _
  have h := graphOfDomination (powerMeas 1) hm hG zero_le_one hB
  rw [one_mul] at h
  exact h

/-- The velocity discrepancy in the screened one-mode norm. The
scalar is taken at the moving centre itself. -/
def PulseSymbolTest (S : Sectors H) (c : Constants) (A : Op H)
    (L : ℝ) (X g : Amp) (r : ℝ) : Prop :=
  ∃ hX : Amplitude X, Amplitude (weightAmp (softConcentrationWeight c 255) X) ∧
    r = (idealColourSymbol S A X X).re ∧
    let δ := idealColourVelocity S c A hX - g
    Amplitude (weightAmp (labelWeight 1) δ) ∧
      normAmp (weightAmp (labelWeight 1) δ) ≤ L^(-(3:ℝ))

set_option maxHeartbeats 1000000 in
private theorem pulse_wick_insertions (S : Sectors H) (c : Constants) :
    ∀ᶠ L : ℝ in atTop,
    ∀ {U : (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E} {A : Op H},
      IdealColourGraphBound S c U → IsSelfAdjoint A → IdealColourCoherentSymbol S U A →
    ∀ {X g : Amp} {r Q : ℝ}, Amplitude g → PulseSymbolTest S c A L X g r →
      (∀ (hX : Amplitude X) (hW : Amplitude (weightAmp (softConcentrationWeight c 255) X)),
        ∀ (v : (idealColourEnergyPower S c).domain) {z : H.E},
          Graph ((S.fock (L*c.hbar)).energy.power 1) (v:H.E) z →
          ‖(-1/c.hbar : ℝ) • idealColourQuadratic S c U hX hW v‖ ≤ Q * ‖z‖) →
      PulseWickShift S c U L X g r Q (L^(-(2:ℝ))) := by
  obtain ⟨C,hC,hOrd⟩ := marked_ordinary_stone_graph_price S c.quantum
  filter_upwards [eventually_ge_atTop C,eventually_ge_atTop (1:ℝ)] with L hLC hL
  intro U A hU hA hSym X g r Q hg test hQuad v z y hv hw hz hy
  obtain ⟨hX,hW,hr,hδW,hδN⟩ := test
  let v₀ : (idealColourEnergyPower S c).domain := ⟨v,hv⟩
  let κ := -1/c.hbar
  have hκ : κ ≠ 0 := div_ne_zero (by norm_num) c.quantum.ne'
  let g₀ := idealColourVelocity S c A hX
  have hg₀ : Amplitude g₀ := idealColourVelocity_amplitude S c A hX
  let δ := g₀-g
  have hδ := amplitude_sub hg₀ hg
  obtain ⟨Y,hY,hy⟩ := hy
  obtain ⟨Y₀,hY₀⟩ := stone_exists _ (ordinary_line S hg₀) (ordinary_continuous S hg₀)
  obtain ⟨D,hD⟩ := stone_exists _ (ordinary_line S hδ) (ordinary_continuous S hδ)
  obtain ⟨a,ha,haN⟩ := pulse_first_lab_graph (S := S) (c := c) hL hz
  obtain ⟨e,he,heN⟩ := hOrd hδ hδW hD ha
  have hSum : Stone Y₀ (fun t => S.displacement (t • (g+δ))) := by
    rw [show g+δ = g₀ by unfold δ; abel]
    exact hY₀
  have hYsum := ordinary_graph_add S hg hδ hY hD hSum hy he
  have hScalar : (r:ℂ) = idealColourSymbol S A X X := by rw [hr,idealColourSymbol_self_real S hA]
  obtain ⟨u,hu,hEq⟩ := idealColourQuadratic_cancel S c U hX hW hU hSym hg₀ hY₀ hScalar
    (fun ha hb => idealColourVelocity_symbol S c hA hX ha hb) v₀
  rw [graphUnique hu hYsum] at hEq
  let q := idealColourQuadratic S c U hX hW v₀
  have hDis : (S.displacement X).symm (U ⟨S.displacement X v,hw⟩) =
      U v₀ + r • v + κ⁻¹ • (y+e) + q := by
    have hMem : S.displacement ((1:ℝ) • X) (v₀ : H.E) ∈ (idealColourEnergyPower S c).domain := by
      rw [one_smul]
      exact hw
    rw [idealColourConjugated_apply S c U hX hW 1 v₀ hMem] at hEq
    simpa only [one_smul] using hEq
  refine ⟨q,κ⁻¹ • e,?_,hQuad hX hW v₀ hz,?_⟩
  · apply (S.displacement X).symm.injective
    rw [map_sub,map_sub,hDis,LinearIsometryEquiv.symm_apply_apply,
      LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.symm_apply_apply,smul_add]
    dsimp only [v₀,κ]
    abel
  · change ‖κ • (κ⁻¹ • e)‖ ≤ _
    rw [smul_smul,mul_inv_cancel₀ hκ,one_smul]
    have hL₀ := zero_lt_one.trans_le hL
    refine heN.trans ?_
    calc
      _ ≤ L*L^(-(3:ℝ))*‖z‖ := by gcongr; exact Real.sqrt_nonneg _
      _ = _ := by
        nth_rw 1 [← Real.rpow_one L]
        rw [← Real.rpow_add hL₀, show (1:ℝ)+ -3 = -2 by norm_num]

/-- It suffices to solve the one-mode equation and price the active
centre on the original radial intervals, uniformly in the prefix. -/
theorem pulse_wick_shift
    (P : WickVertexCubeFamily N) (R : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors H) {B : ℕ → Op H} (hB : PulseContacts P R ρ w S B)
    (V : ℕ → ℕ → Op H)
    (hV : ∀ k n : ℕ, let d := (2*w.C₁+1)*((k : ℝ)+1)
      IdealColourCutRow P R ρ w S d n (idealColourCutReferenceCap w d n)
        (idealColourCutReferenceProfile w d n) (V k n)) :
    ∃ K ≥ (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ (i : Fin 2) (M : ℕ)
      (U : (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E),
      (∀ v : (idealColourEnergyPower S c).domain,
        Tendsto (fun k => idealColourCutReferencePrefix w S V i M k (v : H.E)) atTop (𝓝 (U v))) →
      let J := wickVertexDyadic_colourBlockPrefix w.d i M
      ∀ {X g : Amp} {r Q : ℝ}, Amplitude g → PulseSymbolTest S c (pulseContactBlock S B J) L X g r →
        pulseQuadraticCost w L X J ≤ Q →
        PulseWickShift S c U L X g r (K*Q) (L^(-(2:ℝ))) := by
  obtain ⟨C,hC,hPre⟩ := pulse_prefix_price P R hρ hρ₀ hρ₁ w S hB V hV
  refine ⟨|-1/c.hbar| * C,by positivity,?_⟩
  filter_upwards [pulse_wick_insertions S c,eventually_gt_atTop (0:ℝ)] with L hIns hL
  intro i M U hU J X g r Q hg hSym hQ
  obtain ⟨hG,hA,hS,hPrice⟩ := hPre i M U hU
  refine hIns hG hA hS hg hSym ?_
  intro hX hW v z hz
  rw [norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (hPrice hL hX hW v hz) (abs_nonneg _)).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ (by positivity)) (norm_nonneg _)

end QG.Scalar.Dynamics.Radiation
