import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickMovingLowResidual
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourVelocityRiesz
import QG.Scalar.Fields.Operators.OrdinaryGraphLinear

/-! Combining the pointwise commutators for the actual moving generator. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields
open private ordinaryStone_exists from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {H : Hilbert}

/-- Combine the undisplaced cut, the extracted quadratic, the low-energy
cut error and the excess Stone velocity at one date of the moving path. -/
theorem idealColourFinite_moving_commutator_join (S : Sectors H) (c : Constants)
    {A₀ : Op H} (hA₀ : IsSelfAdjoint A₀)
    (U : (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E) (hU : IdealColourGraphBound S c U)
    {A : Op H} (hA : IsSelfAdjoint A) (hSymbol : IdealColourCoherentSymbol S U A)
    {X g : Amp} (hX : Amplitude X) (hXW : Amplitude (weightAmp (softConcentrationWeight c 255) X))
    (hg : Amplitude g) (hgW : Amplitude (weightAmp (labelWeight 1) g))
    (hδW : Amplitude (weightAmp (labelWeight 1) (idealColourVelocity S c A hX - g)))
    (q : ℕ) {d B C ε : ℝ} (hd : 0 ≤ d) (hB : 0 ≤ B) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hErr : d^q * ε ≤ B)
    (hLow : ∀ u : (idealColourEnergyPower S c).domain,
      (S.fock c.hbar).energy.P (Iic d) u = (u : H.E) →
      let D := S.displacement X
      ∃ huD : D (u : H.E) ∈ (idealColourEnergyPower S c).domain,
        ‖A₀ u - U u‖ ≤ ε * ‖(u : H.E)‖ ∧
        ‖A₀ (D (u : H.E)) - U ⟨D (u : H.E), huD⟩‖ ≤ ε * ‖(u : H.E)‖)
    (hWDom : let W := (S.fock c.hbar).energy.bounded (wickVertexDyadic_homogeneousCut (q : ℝ) (d^q))
      ∀ v : (idealColourEnergyPower S c).domain, W (v : H.E) ∈ (idealColourEnergyPower S c).domain)
    (hAComm : let W := (S.fock c.hbar).energy.bounded (wickVertexDyadic_homogeneousCut (q : ℝ) (d^q))
      ∀ v : (idealColourEnergyPower S c).domain, ‖W (A₀ v) - A₀ (W (v : H.E))‖ ≤ C * ‖W (v : H.E)‖)
    (hQSym : let Q := idealColourQuadratic S c U hX hXW
      ∀ u v : (idealColourEnergyPower S c).domain, ⟪Q u, (v : H.E)⟫_ℂ = ⟪(u : H.E), Q v⟫_ℂ)
    (hQComm : let W := (S.fock c.hbar).energy.bounded (wickVertexDyadic_homogeneousCut (q : ℝ) (d^q))
      let Q := idealColourQuadratic S c U hX hXW
      ∀ v : (idealColourEnergyPower S c).domain,
        ‖W (Q v) - Q ⟨W (v : H.E), hWDom v⟩‖ ≤ C * (B * ‖(v : H.E)‖ + ‖W (v : H.E)‖))
    (hδComm : let W := (S.fock c.hbar).energy.bounded (wickVertexDyadic_homogeneousCut (q : ℝ) (d^q))
      let δ := idealColourVelocity S c A hX - g
      ∀ {Z : Spectrum H}, Stone Z (fun s => S.displacement (s • δ)) →
        (idealColourEnergyPower S c).domain ≤ Z.operator.domain ∧
        ∀ v : (idealColourEnergyPower S c).domain, ∀ {z zw : H.E},
          Graph Z.operator v z → Graph Z.operator (W (v : H.E)) zw →
          ‖W z - zw‖ ≤ C * (B * ‖(v : H.E)‖ + ‖W (v : H.E)‖))
    (v : (idealColourEnergyPower S c).domain)
    {Y : Spectrum H} (hY : Stone Y (fun s => S.displacement (s • g)))
    {y yw : H.E} (hy : Graph Y.operator v y)
    (hyw : Graph Y.operator ((S.fock c.hbar).energy.bounded
      (wickVertexDyadic_homogeneousCut (q : ℝ) (d^q)) (v : H.E)) yw) :
    let D := S.displacement X
    let W := (S.fock c.hbar).energy.bounded (wickVertexDyadic_homogeneousCut (q : ℝ) (d^q))
    let κ : ℝ := -1/c.hbar
    ‖W (κ • D.symm (A₀ (D (v : H.E))) - y) -
      (κ • D.symm (A₀ (D (W (v : H.E)))) - yw)‖ ≤
      (|κ| * (2*C+8) + C) * (B * ‖(v : H.E)‖ + ‖W (v : H.E)‖) := by
  intro D W κ
  let E := (S.fock c.hbar).energy
  let V := (idealColourEnergyPower S c).domain
  let Q := idealColourQuadratic S c U hX hXW
  let f := idealColourVelocity S c A hX
  let δ := f-g
  let r := (idealColourSymbol S A X X).re
  have hE : E.nonnegative := (S.energyScale c.quantum).nonnegative
  have hκ : κ ≠ 0 := div_ne_zero (by norm_num) c.quantum.ne'
  have hf : Amplitude f := idealColourVelocity_amplitude S c A hX
  have hδ : Amplitude δ := amplitude_sub hf hg
  have hadd : g+δ = f := by dsimp only [δ]; abel
  have hfW : Amplitude (weightAmp (labelWeight 1) f) := by
    rw [← hadd, show weightAmp (labelWeight 1) (g+δ) =
      weightAmp (labelWeight 1) g + weightAmp (labelWeight 1) δ by
        funext k i
        simp only [weightAmp, Pi.add_apply, smul_add]]
    exact amplitude_add hgW hδW
  obtain ⟨F, hF⟩ := ordinaryStone_exists S hf
  obtain ⟨Z, hZ⟩ := ordinaryStone_exists S hδ
  have hFsum : Stone F (fun t => S.displacement (t • (g+δ))) := by rw [hadd]; exact hF
  obtain ⟨_, _, hPrice⟩ := marked_ordinary_stone_graph_price S c.quantum
  have hFDom : V ≤ F.operator.domain := by
    intro u hu
    have hu' : Graph (E.power 253) u (idealColourEnergyPower S c ⟨u, hu⟩) := ⟨hu, rfl⟩
    obtain ⟨u₁, hu₁, _⟩ := powerMono hE (by norm_num : (1 : ℝ) ≤ 253) hu'
    obtain ⟨a, ha, _⟩ := hPrice hf hfW hF hu₁
    exact ha.choose
  obtain ⟨hZDom, hZPrice⟩ := hδComm hZ
  let vw : V := ⟨W (v : H.E), hWDom v⟩
  obtain ⟨z, hz⟩ := graphExists.mp (hZDom v.property)
  obtain ⟨zw, hzw⟩ := graphExists.mp (hZDom vw.property)
  have hFull := ordinary_graph_add S hg hδ hY hZ hFsum hy hz
  have hFullw := ordinary_graph_add S hg hδ hY hZ hFsum hyw hzw
  let R (u : V) (a : H.E) := D.symm (A₀ (D (u : H.E))) - A₀ u - r • (u : H.E) - κ⁻¹ • a - Q u
  have hResidualLow (u : V) (hu : E.P (Iic d) u = (u : H.E))
      {a : H.E} (ha : Graph F.operator u a) : ‖R u a‖ ≤ (2*ε) * ‖(u : H.E)‖ := by
    obtain ⟨huD, huCut, huDCut⟩ := hLow u hu
    obtain ⟨b, hb, hCancel⟩ := idealColourQuadratic_cancel S c U hX hXW hU hSymbol hf hF
      (idealColourSymbol_self_real S hA X) (fun ha hb => idealColourVelocity_symbol S c hA hX ha hb) u
    have hOne : S.displacement ((1 : ℝ) • X) (u : H.E) ∈ V := by
      simpa only [one_smul] using huD
    rw [graphUnique hb ha, idealColourConjugated_apply S c U hX hXW 1 u hOne] at hCancel
    have hConj : D.symm (U ⟨D (u : H.E), huD⟩) = U u + r • (u : H.E) + κ⁻¹ • a + Q u := by
      simpa only [one_smul] using hCancel
    have hDiff : R u a = D.symm (A₀ (D (u : H.E)) - U ⟨D (u : H.E), huD⟩) - (A₀ u - U u) := by
      dsimp only [R]
      rw [map_sub, hConj]
      abel
    rw [hDiff]
    calc
      _ ≤ ‖D.symm (A₀ (D (u : H.E)) - U ⟨D (u : H.E), huD⟩)‖ + ‖A₀ u - U u‖ := norm_sub_le _ _
      _ ≤ ε * ‖(u : H.E)‖ + ε * ‖(u : H.E)‖ := by
        rw [LinearIsometryEquiv.norm_map]
        exact add_le_add huDCut huCut
      _ = _ := by ring
  obtain ⟨_, hResidual⟩ := idealColourFinite_moving_residual_low_commutator E hE D hA₀ r κ
    hFDom Q hQSym q hd (mul_nonneg (by norm_num) hε) hResidualLow v
  let P := B * ‖(v : H.E)‖ + ‖W (v : H.E)‖
  let Aerr := W (A₀ v) - A₀ (W (v : H.E))
  let Qerr := W (Q v) - Q vw
  let Rerr := W (R v (y+z)) - R vw (yw+zw)
  have hAC : ‖Aerr‖ ≤ C*P :=
    (hAComm v).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (mul_nonneg hB (norm_nonneg _))) hC)
  have hQC : ‖Qerr‖ ≤ C*P := hQComm v
  have hRC : ‖Rerr‖ ≤ 8*P := by
    calc
      _ ≤ 4*d^q*(2*ε)*‖(v : H.E)‖ := hResidual hFull hFullw
      _ = 8*((d^q*ε)*‖(v : H.E)‖) := by ring
      _ ≤ 8*(B*‖(v : H.E)‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hErr (norm_nonneg _)) (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (by norm_num)
  have hZC : ‖W z - zw‖ ≤ C*P := hZPrice v hz hzw
  have hExpose (u : V) (a b : H.E) :
      κ • D.symm (A₀ (D (u : H.E))) - a =
        κ • (A₀ u + r • (u : H.E) + Q u + R u (a+b)) + b := by
    simp only [R, smul_add, smul_sub, smul_smul, mul_inv_cancel₀ hκ, one_smul]
    abel
  have hId : W (κ • D.symm (A₀ (D (v : H.E))) - y) -
      (κ • D.symm (A₀ (D (W (v : H.E)))) - yw) =
      κ • (Aerr + Qerr + Rerr) + (W z - zw) := by
    change W (κ • D.symm (A₀ (D (v : H.E))) - y) -
      (κ • D.symm (A₀ (D (vw : H.E))) - yw) = _
    rw [hExpose v y z, hExpose vw yw zw]
    simp only [Aerr, Qerr, Rerr, map_add, map_real_smul W W.continuous, smul_add, smul_sub]
    abel
  rw [hId]
  change ‖_‖ ≤ (|κ| * (2*C+8) + C) * P
  calc
    _ ≤ ‖κ • (Aerr + Qerr + Rerr)‖ + ‖W z - zw‖ := norm_add_le _ _
    _ ≤ |κ| * (C*P + C*P + 8*P) + C*P := by
      rw [norm_smul, Real.norm_eq_abs]
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) hZC
      exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hAC hQC)) hRC)
    _ = _ := by ring

end QG.Scalar.Dynamics.Radiation
