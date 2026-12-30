import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedCopyAgreement
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedGramShell

/-! Remove the intermediate free cutoffs in the original ordered word
on incoming tests with the full word's energy headroom. -/

noncomputable section
open Set MeasureTheory QG.Recognition
open scoped Polynomial

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
open QG.Scalar.Fields
open private trialWeightedGramWindowed from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialStageGram
open private trialOrderedOneGram trialOrderedReserveGram
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedGramWord
open private trialOrderedHeight trialOrderedBiasCorrection trialOrderedDamping trialOrderedGuard
  trialOrderedLegWidth trialOrderedLegWidth_nonneg
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick
open private trialOrderedExterior from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedGramShell

section Gram

variable {c : Constants} (x : Realized c) {V : Set Space3} (hV : MeasurableSet V)
    {g θ θ' w : Space3 → ℝ} (hg : Measurable g) (hθc : Continuous θ)
    (hθ'm : Measurable θ') (hθ : ∀ k, θ k ∈ Icc 0 1) (hθ' : ∀ k, θ' k ∈ Icc 0 1)
    (hgi : Integrable g) {D : Set Space3} (hD : IsCompact D)
    (hSupp : Function.support θ' ⊆ D) {R : ℝ} (hR : 0 ≤ R)
    (hIn : ∀ k, θ k ≠ 0 → ‖k‖ ≤ R)
    {a r L : ℝ} (hr : 1 ≤ r) (hL : 0 ≤ L) (f : ℝ → ℝ)
    (hw : Measurable w) {W : ℝ} (hwC : ∀ k, |w k| ≤ W)

private theorem exists_trialPhysicalWeightedGram_withoutEnergyCut (hf : ∀ y, |f y| ≤ 1) :
    ∃ U : Op x.H,
      trialPhysicalWeightedGram x hV hg hθc hθ'm hθ hθ' hgi hD hSupp hR hIn
          (a := a) hr hL f hw hwC =
        x.F.energy.P (Iic (c.mass*(4*a*r))) * U * x.F.energy.P (Iic (c.mass*(4*a*r))) ∧
      TrialTransferUp x.F.energy U (c.hbar*3*R/r) := by
  let K := trialWeightedGramWindowed x hV hg hθc hθ'm hθ hθ' hgi hD hSupp hR hIn hr hL f hw hwC
  have hK : TrialTransferUp x.F.energy K (c.hbar*3*R) :=
    trialWindowedCartesianFockSeries_transfer x hV hR _ _ _ hr hL f hf 0
  exact ⟨carry (x.F.scaling r) K, rfl,
    trialFockDilation_transfer x (zero_lt_one.trans_le hr) hK⟩

end Gram

section Copy

variable {c : Constants} (x : Realized c) (F : Profiles) (j : ℕ) (hj : 3 ≤ j)
  {a : ℝ} (ha : 0 < a) {r : ℝ} (hr : 1 ≤ r) {b : ℝ}
  (hb : 0 < b) (hb' : b ≤ (j : ℝ)^18)
  (p H : ℝ[X]) (L : ℝ) (hL : 0 < L) (ps : List TrialRealTaylorTerm)

local notation "cap" => c.mass*(4*a*r)
local notation "P" => x.F.energy.P (Iic cap)
local notation "β" => trialOrderedGuard a j
local notation "γ" => trialOrderedDamping j
local notation "δ" => trialOrderedBiasCorrection j
local notation "height" => trialOrderedHeight b
local notation "E₀[" hq "]" => trialOrderedOneGram x F j hj ha hr L hL hq
local notation "Eν[" hq "]" => trialOrderedReserveGram x F j hj ha hr hb hb' L hL hq
local notation "Mfree[" hq "]" =>
  (1-3*Real.exp (-(j : ℝ))) • Polynomial.aeval
    (carry (x.F.scaling r) (trialStageTaylorWickAtLowerEdge x F j hj ha hq hr L hL β ps)) p
local notation "raw[" q "," hq "," E₀ "," Eν "]" =>
  trialOrderedEnergyCopy x F j q r height a H δ γ β Mfree[hq] E₀ Eν

private theorem exists_trialStageWeightedGram_withoutEnergyCut {q : ℝ} (hq : 1 ≤ q)
    {w : Space3 → ℝ} {W : ℝ} (hw : Measurable w) (hwC : ∀ k, |w k| ≤ W) :
    ∃ U : Op x.H, trialStagePhysicalWeightedGram x F j hj ha hq hr L hL hw hwC = P*U*P ∧
      TrialTransferUp x.F.energy U (c.hbar * 3 * (2*bandScale j ^ 16/c.length)/r) := by
  unfold trialStagePhysicalWeightedGram
  exact exists_trialPhysicalWeightedGram_withoutEnergyCut x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (trialAnnularEnergyWindow_bound j a)

/-- Each copy agrees with the raw ordered polynomial of the same
spatially conserving Wick operators on every incoming free cutoff
that pays for all intermediate transfers. -/
theorem trialOrderedGramCopy_cutAgreement {q : ℝ} (hq : 1 ≤ q)
    (N : ℕ) (hN : ∀ t ∈ ps, t.degree ≤ N) :
    let m := (p.natDegree : ℝ)*trialOrderedLegWidth c j r N
    let e := c.hbar*3*(2*bandScale j ^ 16/c.length)/r
    ∃ U₀ Uν : Op x.H,
      E₀[hq] = P*U₀*P ∧ Eν[hq] = P*Uν*P ∧
      TrialTransferUp x.F.energy U₀ e ∧ TrialTransferUp x.F.energy Uν e ∧
      TrialTransferUp x.F.energy raw[q,hq,U₀,Uν] (2*(H.natDegree*m)+max m e) ∧
      TrialCutAgreement x.F.energy
        (trialOrderedGramCopy x F j hj ha hr hb hb' p H L hL ps hq)
        raw[q,hq,U₀,Uν] cap (2*(H.natDegree*m)+max m e) := by
  let hpos := zero_lt_one.trans_le hr
  intro m e
  have hleg : 0 ≤ trialOrderedLegWidth c j r N := trialOrderedLegWidth_nonneg j hpos N
  have hm : 0 ≤ m := mul_nonneg (Nat.cast_nonneg _) hleg
  have he : 0 ≤ e := by
    dsimp only [e]
    have hℏ : 0 ≤ c.hbar := c.quantum.le
    have hlen : 0 ≤ c.length := Real.sqrt_nonneg _
    positivity
  obtain ⟨U₀, hU₀, h₀⟩ := exists_trialStageWeightedGram_withoutEnergyCut x F j hj ha hr L hL hq
    (w := fun _ => 1) measurable_const (W := 1) (fun _ => abs_one.le)
  obtain ⟨Uν, hUν, hν⟩ := exists_trialStageWeightedGram_withoutEnergyCut x F j hj ha hr L hL hq
    ((trialReserveWeight_measurable j b).comp (by unfold omega; fun_prop))
    (fun k => (abs_of_nonneg (trialReserveWeight_bound hj hb hb' (omega c 1 k)).1).trans_le
      (trialReserveWeight_bound hj hb hb' (omega c 1 k)).2)
  have hK : TrialTransferUp x.F.energy
      (carry (x.F.scaling r) (trialStageTaylorWickAtLowerEdge x F j hj ha hq hr L hL β ps))
      (trialOrderedLegWidth c j r N) :=
    trialFockDilation_transfer x hpos
      (trialStageTaylorWickAtLowerEdge_transfer x F j hj ha hq hr L hL β ps N hN)
  have hM : TrialTransferUp x.F.energy Mfree[hq] m :=
    (hK.aeval hleg p).smulReal _
  have hMass : TrialCutAgreement x.F.energy
      (trialOrderedPhysicalMass x F j hj ha hq hr p L hL β ps) Mfree[hq] cap m := by
    exact (((TrialCutAgreement.compressed hK hleg cap).aeval hleg hK p).smulReal _)
  refine ⟨U₀, Uν, hU₀, hUν, h₀, hν,
    trialOrderedEnergyCopy_transfer x F j q r height a ha hpos H δ γ β hm hM h₀ hν, ?_⟩
  have hE₀ := TrialCutAgreement.compressed h₀ he cap
  have hEν := TrialCutAgreement.compressed hν he cap
  rw [← hU₀] at hE₀
  rw [← hUν] at hEν
  unfold trialOrderedGramCopy
  exact (trialOrderedPhysicalCopy_cutAgreement x F j q r height a H δ γ β ha hpos
    hm he (hMass.smulReal _) (hE₀.smulReal _) (hEν.smulReal _) (hM.smulReal _)
    (h₀.smulReal _) (hν.smulReal _)).smulReal c.mass


/-- Remove the internal caps simultaneously in both lower-edge copies.
The original exterior sine is diagonal on the free cutoff and costs
zero additional transfer. -/
theorem trialOrderedGramSoft_cutAgreement
    (N : ℕ) (hN : ∀ t ∈ ps, t.degree ≤ N) :
    let m := (p.natDegree : ℝ)*trialOrderedLegWidth c j r N
    let e := c.hbar*3*(2*bandScale j ^ 16/c.length)/r
    let w := 2*(H.natDegree*m)+max m e
    let h₁ : 1 ≤ (1 : ℝ) := le_rfl
    let h₂ : 1 ≤ (2 : ℝ) := by norm_num
    let J := trialOrderedRead x F j 1 r height (trialOrderedSineSymbol a) 1
    ∃ U₀₁ Uν₁ U₀₂ Uν₂ : Op x.H,
      E₀[h₁] = P*U₀₁*P ∧ Eν[h₁] = P*Uν₁*P ∧
      E₀[h₂] = P*U₀₂*P ∧ Eν[h₂] = P*Uν₂*P ∧
      TrialCutAgreement x.F.energy
        (trialOrderedGramSoft x F j hj ha hr hb hb' p H L hL ps)
        (movingOrderedWait_soft J raw[1,h₁,U₀₁,Uν₁] raw[2,h₂,U₀₂,Uν₂]) cap w := by
  intro m e w h₁ h₂ J
  obtain ⟨U₀₁, Uν₁, h₀₁, hν₁, _, _, hT₁, hC₁⟩ :=
    trialOrderedGramCopy_cutAgreement x F j hj ha hr hb hb' p H L hL ps h₁ N hN
  obtain ⟨U₀₂, Uν₂, h₀₂, hν₂, _, _, hT₂, hC₂⟩ :=
    trialOrderedGramCopy_cutAgreement x F j hj ha hr hb hb' p H L hL ps h₂ N hN
  have hJ : TrialTransferUp x.F.energy J 0 :=
    TrialTransferUp.of_commutes fun t => by
      rw [x.F.totalEnergy _ measurableSet_Iic]
      exact trialOrderedRead_charge x F j 1 r height (trialOrderedSineSymbol_measurable a) zero_le_one
        (fun _ _ => Real.abs_sin_le_one _) _ (measurable_fst measurableSet_Iic)
  have hW : 0 ≤ w := by
    have hm : 0 ≤ m := mul_nonneg (Nat.cast_nonneg _)
      (trialOrderedLegWidth_nonneg j (zero_lt_one.trans_le hr) N)
    exact add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) hm))
      (hm.trans (le_max_left _ _))
  have hA := (TrialCutAgreement.eq_refl J cap 0).mul (hC₁.sub hC₂) le_rfl (hT₁.sub hT₂)
  have hB := (hA.mul (TrialCutAgreement.eq_refl J cap 0)
    (by simpa only [add_zero] using hW) hJ).smulReal (1/7)
  refine ⟨U₀₁, Uν₁, U₀₂, Uν₂, h₀₁, hν₁, h₀₂, hν₂, ?_⟩
  simpa only [trialOrderedGramSoft, movingOrderedWait_soft, add_zero, zero_add, J, w, m, e]
    using hC₁.add (by simpa only [zero_add, add_zero] using hB)

end Copy

section Shell

variable {c : Constants} (x : Realized c) {M : UpperMesh} (d : Design c M)
  {a : ℝ} {m : ℕ} (A : Data x d.windows a m) (i : ℕ)
  {ζ : ℝ → ℝ} (hζ : Measurable ζ)

/-- Agreement on a free cutoff containing the closed energy shell
suffices for equality of the exact strong-guarded dyadic row. -/
theorem trialOrderedGramShell_congr_cut {T U : Op x.H} {b : ℝ}
    (hb : 2*(c.mass*a)*scale i < b)
    (h : T*x.F.energy.P (Iic b) = U*x.F.energy.P (Iic b)) :
    trialOrderedGramShell x hζ d A i T = trialOrderedGramShell x hζ d A i U := by
  let P := x.F.energy.P (Iic b)
  let B := trialSoftEnergyProjection x a i
  let L₀ := trialSoftMultiplier x d A.profiles a A.carrierStart i
  let L := trialOrderedExterior x hζ d A i
  have hPB : P*B = B := by
    change x.F.energy.P (Iic b) * x.F.energy.P (trialShell (c.mass*a) i) =
      x.F.energy.P (trialShell (c.mass*a) i)
    unfold trialShell
    rw [← x.F.energy.inter _ _ measurableSet_Iic measurableSet_Icc, inter_eq_right.mpr]
    exact fun k hk => (hk.2.trans_lt hb).le
  have hBL : B*L₀ = L₀ :=
    trialSoftMultiplier_energy_support x d A.profiles A.a_pos A.carrierStart i
  have hPL₀ : P*L₀ = L₀ := by rw [← hBL, ← mul_assoc, hPB, hBL]
  have hPL : P*L = L := by
    change P*(L₀ * _) = L₀ * _
    rw [← mul_assoc, hPL₀]
  have hTL : T*L = U*L := by
    rw [← hPL, ← mul_assoc, h, mul_assoc, hPL]
  change (scale i) • (L*T*L) = (scale i) • (L*U*L)
  rw [mul_assoc, mul_assoc, hTL]

end Shell

end QG.Scalar.Scattering
