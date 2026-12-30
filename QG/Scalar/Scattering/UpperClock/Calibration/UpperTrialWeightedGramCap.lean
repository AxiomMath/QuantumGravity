import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLabelledRemoval
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCappedCountNorm
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorEnergy

/-! The literal six-leg weighted Gram operator has the sharp
unrestricted-occupation norm on the original physical cuts. -/

noncomputable section
open Filter MeasureTheory Set QG.Recognition
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel
open private trialCartesianAnnularRow trialUnchangedEnergy_measurable from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianFockSeries
open private trialAnnularChangedLegMap compressRow from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialChangedLegRow
open private trialTripleKernel from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorEnergy

variable {c : Constants} (x : Realized c) {V : Set Space3} (hV : MeasurableSet V)
variable {g θ θ' w : Space3 → ℝ} (hg : Measurable g) (hG : ∀ x, |g x| ≤ 1)
    (hθm : Measurable θ) (hθ'm : Measurable θ') (hwm : Measurable w)
    (hθ : ∀ k, θ k ∈ Icc 0 1) (hθ' : ∀ k, θ' k ∈ Icc 0 1) (hgi : Integrable g)
    {D : Set Space3} (hD : IsCompact D) (hSupp : Function.support θ' ⊆ D)
    {R W C : ℝ} (hR : 0 ≤ R) (hIn : ∀ k, θ k ≠ 0 → ‖k‖ ≤ R)
    (hw : ∀ p, w p ∈ Icc 0 W)

variable (hmK : ∀ d e, Measurable (trialTripleKernel c g θ θ' w d e))
    (hC : ∀ d e z, ‖trialTripleKernel c g θ θ' w d e z‖ ≤ C)
    (hK : ∀ d e {z}, trialTripleKernel c g θ θ' w d e z ≠ 0 →
      (∀ i, ‖z.1 i‖ ≤ R) ∧ ∀ i, ‖z.2 i‖ ≤ R)

variable {a r : ℝ} (ha : 0 ≤ a) (hr : 1 ≤ r)

local notation "Q" => x.F.energy.P (Iic (c.mass * (4*a*r^2)))
local notation "P" => x.F.energy.P (Iic (c.mass * (4*a*r)))

set_option maxRecDepth 8192

set_option maxHeartbeats 1800000 in
include hg hG hθm hθ'm hwm hθ hθ' hgi hD hSupp hR hIn hw ha hr hmK hC hK in
/-- For every original active and inactive count, the exact divided
Gram diagonal has the same upper bound times the count projection. -/
theorem trialCappedWeightedGramSlice (s d : ℕ) (u : x.H.E) :
    let T := trialAnnularFockSlice x.F hV 3 3 s d r
      (trialCartesianAnnularRow hV c hR hmK hC hK 0 s d)
    let J := ⟪Q u, T (Q u)⟫_ℂ
    0 ≤ J.re ∧ J.re ≤ W * (4*c.mass*a)^3 * ‖trialAnnularProjection x.F hV (s+3) d (Q u)‖^2 := by
  intro T J
  let v := Q u
  let F := trialAnnularFockLabelledInput x.F hV (s+3) d
  let A := trialAnnularChangedLegMap s d hV 3
  let x₁ := A (F v)
  let N := trialDividedLadderFactor r 3 3 s
  have hr₀ := zero_lt_one.trans_le hr
  have hN : 0 ≤ N := by
    dsimp [N, trialDividedLadderFactor]
    positivity
  have hW : 0 ≤ W := (hw 0).1.trans (hw 0).2
  have hD₀ : 0 ≤ (4*c.mass*a)^3 := pow_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) ha) _
  have h₁ := trialLabelledCappedRemoval x (a := a) hr₀ hV s d u
  let τ := trialChangedLegSpectators (trialAnnularSpectators V d) s
  let hE := trialUnchangedEnergy_measurable s d
  have h₂ := spatialTrialActiveSpinRow_gram_le c τ hE hg hG hθm hθ'm hwm hθ hθ' hgi
    hD hSupp hR hIn hw hmK hC hK x₁ h₁.1
  let M := spatialTrialActiveSpinRow c τ hE hR hmK hC hK 0
  let j := ⟪x₁, M x₁⟫_ℂ
  change j.im = 0 ∧ 0 ≤ j.re ∧ _ at h₂
  have hJ : J = (N : ℂ) * j := by
    unfold J T trialAnnularFockSlice trialCartesianAnnularRow trialAnnularChangedLegRow compressRow
    simp only [smul_apply, ContinuousLinearMap.comp_apply, inner_smul_right,
      ContinuousLinearMap.adjoint_inner_right]
    rfl
  have hJRe : J.re = N * j.re := by rw [hJ, Complex.re_ofReal_mul]
  rw [hJRe]
  have hpos := mul_nonneg hN h₂.2.1
  refine ⟨hpos, ?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ENNReal.ofReal_mul hN, mul_assoc W, ENNReal.ofReal_mul hW, ENNReal.ofReal_mul hD₀]
  calc
    _ ≤ ENNReal.ofReal N * (ENNReal.ofReal W *
        ∫⁻ z, trialTripleEnergyDensity c z.2 (x₁ z)
          ∂(trialChangedLegSpectators (trialAnnularSpectators V d) s).prod volume) :=
      mul_le_mul' le_rfl h₂.2.2
    _ = ENNReal.ofReal W * (ENNReal.ofReal N *
        ∫⁻ z, trialTripleEnergyDensity c z.2 (x₁ z)
          ∂(trialChangedLegSpectators (trialAnnularSpectators V d) s).prod volume) := by ac_rfl
    _ ≤ _ := mul_le_mul' le_rfl h₁.2

variable {L : ℝ} (hL : 0 ≤ L) (f : ℝ → ℝ) (hf : ∀ y, |f y| ≤ 1)
local notation "T" => trialWindowedCartesianFockSeries x hV hR hmK hC hK hr hL f 0

include hw in
private theorem trialWeightedGram_reverse :
    trialReverseSpinKernel (trialTripleKernel c g θ θ' w) = trialTripleKernel c g θ θ' w := by
  funext d e z
  change conj (trialLocalizedWeightedGuardCoeff c g θ θ' w z.2 z.1 e d) =
    trialLocalizedWeightedGuardCoeff c g θ θ' w z.1 z.2 d e
  rw [trialLocalizedWeightedGuardCoeff_gram c g θ θ' (fun k => (hw k).1),
    trialLocalizedWeightedGuardCoeff_gram c g θ θ' (fun k => (hw k).1)]
  simp_rw [map_sum, ← integral_conj]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro f _
  apply integral_congr_ae
  apply Eventually.of_forall
  intro p
  apply integral_congr_ae
  exact Eventually.of_forall fun q => by
    simp only [map_mul, starRingEnd_self_apply]
    exact mul_comm _ _

include hw hf in
private theorem trialWindowedWeightedGram_selfAdjoint : IsSelfAdjoint T := by
  have aux (J : Spins 3 → Spins 3 → Shell 3 × Shell 3 → ℂ)
      (hm : ∀ d e, Measurable (J d e)) (hb : ∀ d e z, ‖J d e z‖ ≤ C)
      (hs : ∀ d e {z}, J d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ ∀ i, ‖z.2 i‖ ≤ R)
      (hJ : trialReverseSpinKernel (trialTripleKernel c g θ θ' w) = J) :
      (T).adjoint = trialWindowedCartesianFockSeries x hV hR hm hb hs hr hL f 0 := by
    subst J
    exact trialWindowedCartesianFockSeries_adjoint x hV hR hmK hC hK hr hL f hf hm hb hs
  exact ContinuousLinearMap.isSelfAdjoint_iff'.mpr
    (aux _ hmK hC hK (trialWeightedGram_reverse (c := c) hw))

set_option maxHeartbeats 1400000 in
include hg hG hθm hθ'm hwm hθ hθ' hgi hD hSupp hR hIn hw ha hr hmK hC hK hf in
/-- The literal weighted Gram has the capped bound on the physical
Fock space, for every spectator count and both smooth count factors. -/
theorem trialPhysicalWeightedGram_norm_le (hSupport : ∀ y, L < y → f y = 0) :
    ‖P * carry (x.F.scaling r) T * P‖ ≤ W * (4*c.mass*a)^3 := by
  have hW : 0 ≤ W := (hw 0).1.trans (hw 0).2
  have hMass : 0 ≤ c.mass := Real.sqrt_nonneg _
  exact trialPhysicalCappedCount_norm_le x hV hR hmK hC hK hr hL f hf hSupport
    (by positivity) (trialWindowedWeightedGram_selfAdjoint x hV hR (hw := hw) hmK hC hK hr hL f hf)
    (fun z u => trialCappedWeightedGramSlice x hV hg hG hθm hθ'm hwm hθ hθ' hgi
      hD hSupp hR hIn hw hmK hC hK ha hr z.1 z.2 u)

end QG.Scalar.Scattering
