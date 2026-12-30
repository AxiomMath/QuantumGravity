import QG.Scalar.Scattering.Collision.Generators.Trials
import QG.Scalar.Scattering.Collision.Generators.BlockMeasurable
import QG.Scalar.Scattering.Collision.Angular.PairSpinSchur
import QG.Scalar.Scattering.PhaseSpace.PairBoostedPole
import QG.Scalar.Scattering.Trees.Vertices.WardQuarticTree

/-! The full block prescription during the continuous-profile iteration. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

/-- Only the ordered mixed quartic depends on the trial profile. -/
def trialPairCorrection (A : CollisionData) (c : Constants) (β : ℝ → ℝ) : KernelRS 2 2 :=
  fun p q i j =>
    if mixedPair i ∧ mixedPair j then
      treeEntry c p q i j / 2 *
        (β (c.G * invariantMass (total p) ^ 2 / c.hbar) * A.bump (pairCos p q i j) : ℝ)
    else 0

/-- The full collision blocks during iteration, using a free profile before
it has the differentiability and sharper endpoint order of `Adjustment`. -/
def trialPrescribedBlock (A : CollisionData) (c : Constants) (β : ℝ → ℝ) : BlockLaw
  | 2, 2 => pairKernel A c false + trialPairCorrection A c β
  | r, s => prescribedBlock A c true r s

theorem trialPairCorrection_sub (A : CollisionData) (c : Constants) (β γ : ℝ → ℝ) :
    trialPairCorrection A c β - trialPairCorrection A c γ = trialPairCorrection A c (β - γ) := by
  funext p q i j
  by_cases h : mixedPair i ∧ mixedPair j
  · simp only [Pi.sub_apply, trialPairCorrection, ite_eq_left h, sub_mul, Complex.ofReal_sub, mul_sub]
  · simp [trialPairCorrection, h]

/-- The change of trial is confined to the same two-body block at every
active submass. In particular all number-changing vertices are fixed. -/
theorem trialPrescribedBlock_sub (A : CollisionData) (c : Constants) (β γ : ℝ → ℝ) (r s : ℕ) :
    trialPrescribedBlock A c β r s - trialPrescribedBlock A c γ r s =
      match (motive := ∀ r s : ℕ, KernelRS r s) r, s with
      | 2, 2 => trialPairCorrection A c (β - γ)
      | _, _ => 0 := by
  split <;> simp [trialPrescribedBlock, trialPairCorrection_sub, add_sub_add_left_eq_sub, *]

theorem trialPrescribedBlock_adjusted (A : CollisionData) (c : Constants) (δ : Adjustment) :
    trialPrescribedBlock A c δ.β = prescribedBlock (adjusted A δ) c true := by
  funext r s
  unfold trialPrescribedBlock
  split
  · rw [show prescribedBlock (adjusted A δ) c true 2 2 = pairKernel (adjusted A δ) c true from rfl]
    have h := pair_mixed_difference (adjusted A δ) c
    rw [adjusted_pair] at h
    change pairKernel (adjusted A δ) c true - pairKernel A c false = trialPairCorrection A c δ.β at h
    rw [← h, add_sub_cancel]
  · unfold prescribedBlock
    split <;> first | contradiction | rfl

open private measurable_comp_nonneg from QG.Scalar.Scattering.PhaseSpace.PairMeasurable in
/-- The free trial correction is measurable at each fixed pair of spin
labels, including on the null boundary of the active total. -/
theorem measurable_trialPairCorrection (A : CollisionData) (c : Constants) (β : ℝ → ℝ)
    (hβ : ContinuousOn β (Set.Ioi 0)) (i j : Spins 2) :
    Measurable (fun z : Shell 2 × Shell 2 => trialPairCorrection A c β z.1 z.2 i j) := by
  let ξ (z : Shell 2 × Shell 2) := c.G * invariantMass (total z.1) ^ 2 / c.hbar
  have mξ : Measurable ξ := by
    unfold ξ invariantMass minkowski total nullVec
    fun_prop
  have hξ (z : Shell 2 × Shell 2) : 0 ≤ ξ z :=
    div_nonneg (mul_nonneg c.gravity.le (sq_nonneg _)) c.quantum.le
  have mβ := measurable_comp_nonneg mξ hβ hξ
  have mb := ((A.adjustment.1 0).1.continuous.measurable.comp (measurable_pairCos i j))
  by_cases h : mixedPair i ∧ mixedPair j
  · simp only [trialPairCorrection, ite_eq_left h]
    exact ((measurable_treeEntry c i j).div_const 2).mul
      (Complex.continuous_ofReal.measurable.comp (mβ.mul mb))
  · simp [trialPairCorrection, h]

/-- Every trial block is measurable with the same arity and spin labels as
`prescribedBlock`. -/
theorem measurable_trialPrescribedBlock (A : CollisionData) (c : Constants) (β : ℝ → ℝ)
    (hβ : ContinuousOn β (Set.Ioi 0)) {r s : ℕ} (i : Spins r) (j : Spins s) :
    Measurable (fun z : Shell r × Shell s => trialPrescribedBlock A c β r s z.1 z.2 i j) := by
  unfold trialPrescribedBlock
  split
  · exact (measurable_pairKernel A c false i j).add (measurable_trialPairCorrection A c β hβ i j)
  · exact measurable_prescribedBlock A c true i j

private theorem bump_le_pair_fraction (A : CollisionData) :
    ∃ B ≥ (0 : ℝ), ∀ b : ℝ, 0 ≤ (1-b)/2 * (1-(1-b)/2) →
      |A.bump b| ≤ B * ((1-b)/2 * (1-(1-b)/2)) := by
  let S := Icc (1/3 : ℝ) (2/3)
  have hc : ContinuousOn (fun b => |A.bump b|) S :=
    ((A.adjustment.1 0).1.continuous.abs).continuousOn
  obtain ⟨E, hE⟩ := (show IsCompact S from isCompact_Icc).bddAbove_image hc
  refine ⟨(36/5) * max E 0, by positivity, fun b hd => ?_⟩
  by_cases hb : A.bump b = 0
  · rw [hb, abs_zero]
    positivity
  have hpatch := A.adjustment.2.1 (subset_tsupport A.bump hb)
  have hb' : b ∈ S := ⟨hpatch.1.le, hpatch.2.le⟩
  have h₁ : (1-b)/2 ≥ 1/6 := by linarith [hpatch.2]
  have h₂ : (1-b)/2 ≤ 1/3 := by linarith [hpatch.1]
  have hfrac : (5/36 : ℝ) ≤ (1-b)/2 * (1-(1-b)/2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ 5/6 - (1-b)/2 by linarith)]
  calc
    _ ≤ max E 0 := (hE (mem_image_of_mem _ hb')).trans (le_max_left _ _)
    _ = (36/5) * max E 0 * (5/36) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hfrac (by positivity)

/-- The actual boosted trial correction pays one power of the active
parameter times the profile value. The constant depends on the tree and
fixed bump and is uniform over profiles, boosts, angles, and spins. -/
theorem trialPairCorrection_pointwise (A : CollisionData) (c : Constants) :
    ∃ K ≥ (0 : ℝ), ∀ (β : ℝ → ℝ) (P : Four), P ∈ futureCone →
      ∀ (a b : Angle) (i j : Spins 2),
        let t := c.G * invariantMass P ^ 2 / c.hbar
        ‖trialPairCorrection A c β (boostedRestPair P a) (boostedRestPair P b) i j‖ ≤
          K * (t * |β t|) := by
  obtain ⟨B, hB, hbump⟩ := bump_le_pair_fraction A
  obtain ⟨C, hC, htree⟩ := pair_tree_boosted_pole c (canonical_fourLegTreeWard c)
  refine ⟨B * C / 2, by positivity, ?_⟩
  intro β P hP a b i j t
  have ht : 0 ≤ t := div_nonneg (mul_nonneg c.gravity.le (sq_nonneg _)) c.quantum.le
  by_cases hmix : mixedPair i ∧ mixedPair j
  · let x := pairCos (boostedRestPair P a) (boostedRestPair P b) i j
    let M := treeEntry c (boostedRestPair P a) (boostedRestPair P b) i j
    have hf : (1-x)/2 * (1-(1-x)/2) = pairFraction a b :=
      pairFraction_boostedRestPair P hP a b i j
    have hb : |A.bump x| ≤ B * pairFraction a b := by
      have h := hbump x (hf.symm ▸ (angle_fraction a b).2.1)
      rwa [hf] at h
    rw [trialPairCorrection, ite_eq_left hmix, total_boostedRestPair P hP a,
      norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    change ‖M‖ / ‖(2 : ℂ)‖ * (|β t| * |A.bump x|) ≤ B * C / 2 * (t * |β t|)
    rw [Complex.norm_ofNat]
    calc
      _ ≤ ‖M‖ / 2 * (|β t| * (B * pairFraction a b)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (abs_nonneg _)) (by positivity)
      _ = B * |β t| / 2 * (pairFraction a b * ‖M‖) := by ring
      _ ≤ B * |β t| / 2 * (C * t) :=
        mul_le_mul_of_nonneg_left (htree P hP a b i j) (by positivity)
      _ = _ := by ring
  · rw [trialPairCorrection, ite_eq_right hmix, norm_zero]
    positivity

/-- Both Schur rows of the difference carry the same active mass cost,
on the canonical angular measure and at every future timelike total. -/
theorem trialPrescribedBlock_sub_fibre_rows (A : CollisionData) (c : Constants) :
    ∃ K ≥ (0 : ℝ), ∀ (β γ : ℝ → ℝ) (P : Four), P ∈ futureCone →
      ∀ a : Angle, ∀ i j : Spins 2,
        let t := c.G * invariantMass P ^ 2 / c.hbar
        let B := trialPrescribedBlock A c β 2 2 - trialPrescribedBlock A c γ 2 2
        let bound := ENNReal.ofReal (K * (t * |β t - γ t|)) * phaseTwo univ
        (∫⁻ b, ‖B (boostedRestPair P a) (boostedRestPair P b) i j‖ₑ ∂phaseTwo) ≤ bound ∧
          (∫⁻ b, ‖B (boostedRestPair P b) (boostedRestPair P a) i j‖ₑ ∂phaseTwo) ≤ bound := by
  obtain ⟨K, hK, h⟩ := trialPairCorrection_pointwise A c
  refine ⟨K, hK, ?_⟩
  intro β γ P hP a i j t B bound
  have hpoint (u v : Angle) :
      ‖B (boostedRestPair P u) (boostedRestPair P v) i j‖ₑ ≤
        ENNReal.ofReal (K * (t * |β t - γ t|)) := by
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [B]
    rw [trialPrescribedBlock_sub]
    exact h (β-γ) P hP u v i j
  constructor
  · exact (lintegral_mono fun b => hpoint a b).trans_eq (lintegral_const _)
  · exact (lintegral_mono fun b => hpoint b a).trans_eq (lintegral_const _)

end QG.Scalar.Scattering
