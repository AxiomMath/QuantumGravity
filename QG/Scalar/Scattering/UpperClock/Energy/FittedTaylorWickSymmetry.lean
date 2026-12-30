import QG.Scalar.Scattering.UpperClock.Energy.FittedTaylorWickSymmetryKernel
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingEquivariance

/-! The three symmetries of the polarized Taylor coefficients pass to the
literal guarded stage, including both count windows and physical cuts. -/

noncomputable section
open MeasureTheory Set QG.ScalarModel QG.Recognition QG.Canonical
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering
namespace FittedTaylorWickSymmetry

open QG.Scalar.Binding CellRegion CellFrame RadialDelay
  FittedCartesianSymmetry FittedGramSymmetry FittedOrderedSymmetry
open BindingSourceRotation (spinWeight)
open private adjoint_intertwines_of_inner from QG.Scalar.BlackHoles.Binding.Vacancies.BindingEquivariance
open private Physical.zero Physical.add from QG.Scalar.Scattering.UpperClock.Calibration.FittedOrderedSymmetry
open private trialOrderedGuard from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick
open private trialTripleKernel from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorEnergy
open private guardEntries guardEntries_measurable guardEntries_bound guardEntries_support
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialGuardAdjoint
open private trialReverseSpinKernel_measurable trialReverseSpinKernel_bound trialReverseSpinKernel_support
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPairedFock
open private trialPairedTaylorFockTerm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialTaylorWickSum
open private trialStageTaylorWickWithTaper trialStageTheta_prime_support
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialStageTaylor

private theorem physical_adjoint {c : Constants} {x : Realized c} {T : Op x.H}
    (hT : Physical x T) : Physical x T.adjoint := by
  refine ⟨fun G => ?_, ?_, ?_⟩
  · let U := x.F.boost (physicalRotationLorentz G)
    exact ContinuousLinearMap.ext (adjoint_intertwines_of_inner T U id U.surjective U.inner_map_map
      (fun v => DFunLike.congr_fun (hT.1 G).eq v))
  · let U := x.θ.boundary.symmetry.sign
    exact ContinuousLinearMap.ext (adjoint_intertwines_of_inner T U id U.surjective U.inner_map_map
      (fun v => DFunLike.congr_fun hT.2.1.eq v))
  · let S := x.θ.boundary.symmetry
    exact adjoint_intertwines_of_inner T S.mate conj S.involutive.surjective S.anti hT.2.2

section Paired

variable {c : Constants} (x : Realized c) {V : Set Space3} (hV : MeasurableSet V)
    (hVQ : ∀ (Q : Space3 ≃ₗᵢ[ℝ] Space3) k, Q k ∈ V ↔ k ∈ V)
    {m n : ℕ} {R C : ℝ} {K : Spins (m+2) → Spins (n+2) → Shell (m+2) × Shell (n+2) → ℂ}
    (hR : 0 ≤ R) (hmK : ∀ a b, Measurable (K a b)) (hC : ∀ a b z, ‖K a b z‖ ≤ C)
    (hK : ∀ a b {z}, K a b z ≠ 0 → (∀ j, ‖z.1 j‖ ≤ R) ∧ ∀ j, ‖z.2 j‖ ≤ R)
    {r L : ℝ} (hr : 1 ≤ r) (hL : 0 ≤ L) (f : ℝ → ℝ) (hf : ∀ y, |f y| ≤ 1)

include hVQ hf in
theorem trialPairedWindowedFockRow_physical (hRot : RotationLaw c K)
    (hSign : ScalarSignLaw c K) (hMate : MomentumMateLaw c K) :
    Physical x (trialPairedWindowedFockRow x hV hR hmK hC hK hr hL f) := by
  have hT := trialWindowedCartesianFockSeries_physical x hV hVQ hR hmK hC hK hr hL f hf hRot hSign hMate
  have hAdj := trialWindowedCartesianFockSeries_adjoint x hV hR hmK hC hK hr hL f hf
    (trialReverseSpinKernel_measurable hmK) (trialReverseSpinKernel_bound hC)
    (trialReverseSpinKernel_support hK)
  rw [trialPairedWindowedFockRow, ← hAdj]
  exact Physical.add hT (physical_adjoint hT)

end Paired

section Guard

variable {c : Constants} (x : Realized c) {V : Set Space3} (hV : MeasurableSet V)
    (hVQ : ∀ (Q : Space3 ≃ₗᵢ[ℝ] Space3) k, Q k ∈ V ↔ k ∈ V)
    {g θ θ' : Space3 → ℝ} (hg : Measurable g) (hθm : Measurable θ)
    (hθ'm : Measurable θ') (hθ : ∀ k, θ k ∈ Icc 0 1) (hθ' : ∀ k, θ' k ∈ Icc 0 1)
    {D : Set Space3} (hD : IsCompact D) (hSupp : Function.support θ' ⊆ D)
    {R : ℝ} (hR : 0 ≤ R) (hIn : ∀ k, θ k ≠ 0 → ‖k‖ ≤ R)
    {r L : ℝ} (hr : 1 ≤ r) (hL : 0 ≤ L)

private theorem guardKernel_eq (β : ℝ) (a b : Spins 3) (z : Shell 3 × Shell 3) :
    guardEntries (g := g) (θ := θ) (θ' := θ') c β a b z =
      (β : ℂ) * trialTripleKernel c g θ θ' (fun _ => 1) a b z := by
  unfold guardEntries trialTripleKernel trialLocalizedGuardCoeff trialLocalizedWeightedGuardCoeff
  rw [trialLocalizedWeightedGram_one]
  ring

include hVQ in
set_option maxHeartbeats 1500000 in
theorem trialGuardFockSeries_physical (β : ℝ) (hgQ : Radial g) (hθQ : Radial θ) (hθ'Q : Radial θ') :
    Physical x (trialGuardFockSeries x.F hV c β hg hθm hθ'm hD hSupp hθ hθ' hR hIn hr hL 0) := by
  apply trialCartesianFockSeries_physical x hV hVQ (m := 1) (n := 1) hR
    (guardEntries_measurable c β hg hθm hθ'm)
    (guardEntries_bound c β hD hSupp hθ hθ' hR hIn)
    (guardEntries_support c β hIn) hr hL
  · intro G k l h a b
    have hRot := tripleKernel_rotation (c := c) hg hθm hθ'm measurable_const hθ hθ'
      (HasCompactSupport.of_support_subset_isCompact hD hSupp) (w := fun _ => 1) (W := 1)
      (fun _ => abs_one.le) hgQ hθQ hθ'Q (fun _ _ => rfl) G k l h a b
    simp_rw [guardKernel_eq]
    simpa only [Finset.mul_sum, mul_assoc, mul_left_comm] using congrArg ((β : ℂ) * ·) hRot
  · intro k l h a b
    have hSign := tripleKernel_sign (c := c) (g := g) (θ := θ) (θ' := θ') (w := fun _ => 1) k l h a b
    simp only [guardKernel_eq, mul_assoc]
    rw [hSign, mul_left_comm]
  · intro k l h a b
    have hMate := tripleKernel_mate (c := c) (g := g) hθQ hθ'Q
      (w := fun _ => 1) (fun _ _ => rfl) k l h a b
    simp only [guardKernel_eq, map_mul, Complex.conj_ofReal, hMate]

end Guard

section Localized

variable {c : Constants} (x : Realized c) {V : Set Space3} (hV : MeasurableSet V)
    (hVQ : ∀ (Q : Space3 ≃ₗᵢ[ℝ] Space3) k, Q k ∈ V ↔ k ∈ V)
    {g θ θ' : Space3 → ℝ} (hg : Measurable g) (hθm : Measurable θ)
    (hθ'm : Measurable θ') (hθ : ∀ k, θ k ∈ Icc 0 1) (hθ' : ∀ k, θ' k ∈ Icc 0 1)
    (hS : HasCompactSupport θ') (hgi : Integrable g) (hθc : Continuous θ)
    {D : Set Space3} (hD : IsCompact D) (hSupp : Function.support θ' ⊆ D)
    {R : ℝ} (hR : 0 ≤ R) (hIn : ∀ k, θ k ≠ 0 → ‖k‖ ≤ R)
    {r L : ℝ} (hr : 1 ≤ r) (hL : 0 ≤ L) (f : ℝ → ℝ) (hf : ∀ y, |f y| ≤ 1)
    (hgQ : Radial g) (hθQ : Radial θ) (hθ'Q : Radial θ')

include hVQ hf hgQ hθQ hθ'Q in
set_option maxHeartbeats 1600000 in
theorem trialRealTaylorWickSum_physical (β : ℝ) (ps : List TrialRealTaylorTerm)
    (hTail : ∀ p ∈ ps, ∀ a ∈ p.polarization, TailLaws hg hθm hθ'm hθ hθ' hS a.1 a.2 c) :
    Physical x (trialRealTaylorWickSum x hV hg hθm hθ'm hθ hθ' hS hgi hθc
      hD hSupp hR hIn hr hL f β ps) := by
  unfold trialRealTaylorWickSum
  have hW := trialAnnularCountWindow_physical (x := x) hV hVQ f hf r
  have hG := trialGuardFockSeries_physical x hV hVQ hg hθm hθ'm hθ hθ' hD hSupp hR hIn hr hL
    β hgQ hθQ hθ'Q
  apply Physical.add (physical_mul (physical_mul hW hG) hW)
  have hSum (ls : List (Op x.H)) (hs : ∀ T ∈ ls, Physical x T) : Physical x ls.sum := by
    induction ls with
    | nil => exact Physical.zero
    | cons t ts ih =>
      exact Physical.add (hs t List.mem_cons_self) (ih fun U hU => hs U (List.mem_cons_of_mem t hU))
  apply hSum
  intro T hT
  obtain ⟨p, hp, ht⟩ := List.mem_flatMap.mp hT
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
  have h := hTail p hp a ha
  unfold trialPairedTaylorFockTerm
  exact trialPairedWindowedFockRow_physical x hV hVQ hR _ _ _ hr hL f hf
    (nonlinear_rotation hg hθm hθ'm hθ hθ' hS a.1 a.2 c hgQ hθQ hθ'Q h)
    (nonlinear_sign hg hθm hθ'm hθ hθ' hS a.1 a.2 c h)
    (nonlinear_mate hg hθm hθ'm hθ hθ' hS a.1 a.2 c hθQ hθ'Q h)

end Localized

variable {c : Constants} (x : Realized c) (F : Profiles) (j : ℕ) (hj : 3 ≤ j)
    {a : ℝ} (ha : 0 < a) {q r : ℝ} (hq : 1 ≤ q) (hr : 1 ≤ r) (L : ℝ) (hL : 0 < L)

local notation "bump" => fun z : Space3 => trialPositionBump (L⁻¹ • z)
local notation "taper" => fun k : Space3 => trialThetaAtLowerEdge F j q (omega c 1 k)
local notation "primeTaper" => fun k : Space3 => trialPrimeThetaAtLowerEdge j q (omega c 1 k)

include hq in
private theorem stagePrimeTaper_compact : HasCompactSupport (primeTaper) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
    (trialStageTheta_prime_support (c := c) j (trialPrimeThetaAtLowerEdge_support j hq))

/-- The premise names the original polarization chosen by the installed
Taylor list and the actual stage bump and two tapers. -/
def StageTailLaws (ps : List TrialRealTaylorTerm) : Prop :=
  let hω : Continuous (omega c 1) := by unfold omega; fun_prop
  let hgm : Measurable (bump) :=
    ((trialPositionBump_contDiff 0).continuous.comp (continuous_id.const_smul L⁻¹)).measurable
  let htm : Measurable (taper) := ((trialThetaAtLowerEdge_continuous F j q).comp hω).measurable
  let hpm : Measurable (primeTaper) := ((trialPrimeThetaAtLowerEdge_continuous j q).comp hω).measurable
  ∀ p ∈ ps, ∀ t ∈ p.polarization,
    TailLaws hgm htm hpm (fun k => trialThetaAtLowerEdge_range F j q (omega c 1 k))
      (fun k => trialPrimeThetaAtLowerEdge_range j q (omega c 1 k))
      (stagePrimeTaper_compact (c := c) j hq) t.1 t.2 c

set_option maxHeartbeats 1600000 in
theorem trialStagePhysicalTaylorWick_physical (β : ℝ) (ps : List TrialRealTaylorTerm)
    (hTail : StageTailLaws (c := c) F j hq L ps) :
    Physical x (trialStagePhysicalTaylorWick x F j hj ha hq hr L hL β ps) := by
  unfold trialStagePhysicalTaylorWick
  apply energySandwich_physical measurableSet_Iic measurableSet_Iic
  apply carry_scaling_physical (zero_lt_one.trans_le hr)
  unfold trialStageTaylorWickAtLowerEdge trialStageTaylorWickWithTaper
  refine trialRealTaylorWickSum_physical x _ ?_ _ _ _ _ _ _ _ _ _ _ _ _ hr _ _
    (trialAnnularEnergyWindow_bound j a) ?_ ?_ ?_ β ps hTail
  · intro Q k
    simp only [trialPhysicalAnnulus, mem_preimage, omega, Q.norm_map]
  · intro Q k
    simp only [trialPositionBump, norm_smul, Q.norm_map]
  · intro Q k
    change trialThetaAtLowerEdge F j q (omega c 1 (Q k)) = trialThetaAtLowerEdge F j q (omega c 1 k)
    simp only [omega, Q.norm_map]
  · intro Q k
    change trialPrimeThetaAtLowerEdge j q (omega c 1 (Q k)) = trialPrimeThetaAtLowerEdge j q (omega c 1 k)
    simp only [omega, Q.norm_map]

/-- Both Wick copies and both Gram weights satisfy the stage premises
of the fitted map once the localized Taylor laws are supplied. -/
theorem stageInputs_of_tailLaws {b : ℝ} (hb : 0 < b) (hbj : b ≤ (j : ℝ)^18)
    (ps : List TrialRealTaylorTerm)
    (hTail : ∀ {q : ℝ} (hq : 1 ≤ q), (q = 1 ∨ q = 2) → StageTailLaws (c := c) F j hq L ps) :
    StageInputs x F j hj ha hb hbj L hL ps := by
  intro q r hq hr hqCopy
  exact ⟨trialStagePhysicalTaylorWick_physical x F j hj ha hq hr L hL
      (trialOrderedGuard a j) ps (hTail hq hqCopy),
    trialStagePhysicalWeightedGram_pair_physical x F j hj ha hq hr L hL hb hbj⟩

end FittedTaylorWickSymmetry
end QG.Scalar.Scattering
