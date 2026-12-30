import QG.Scalar.Fields.Transfers.MovingHardSpectatorBose
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorConservation

/-! Diagonal restrictions and the two hard Bose ends on the original
labelled Lebesgue–spin carriers. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Canonical.LogMass
open private permModes permModes_apply permModes_preserving from QG.Boson.Removal
open private hardModePermutation hardModePermutation_ae from QG.Scalar.Fields.Transfers.MovingHardSpectatorBose

variable {j : ℕ} {B : Set (Modes j)}

open private trialLpCut trialLpCut_ae_eq from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorConservation

/-- The orthogonal cut in an arbitrary measurable physical labelled event. -/
def hardModeCut (hB : MeasurableSet B) : Lp ℂ 2 (dm j) →L[ℂ] Lp ℂ 2 (dm j) := by
  refine LinearMap.mkContinuous
    { toFun := trialLpCut hB
      map_add' := fun u v => ?_
      map_smul' := fun z u => ?_ } 1 ?_
  · apply Lp.ext
    filter_upwards [trialLpCut_ae_eq hB (u + v), trialLpCut_ae_eq hB u,
      trialLpCut_ae_eq hB v, Lp.coeFn_add u v,
      Lp.coeFn_add (trialLpCut hB u) (trialLpCut hB v)] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₅]
    change B.indicator (⇑(u + v)) x = trialLpCut hB u x + trialLpCut hB v x
    rw [h₂, h₃]
    by_cases hx : x ∈ B
    · simpa only [indicator_of_mem hx, Pi.add_apply] using h₄
    · simp [indicator_of_notMem hx]
  · apply Lp.ext
    filter_upwards [trialLpCut_ae_eq hB (z • u), trialLpCut_ae_eq hB u,
      Lp.coeFn_smul z u, Lp.coeFn_smul z (trialLpCut hB u)] with x h₁ h₂ h₃ h₄
    rw [h₁, RingHom.id_apply, h₄]
    change B.indicator (⇑(z • u)) x = z • trialLpCut hB u x
    rw [h₂]
    by_cases hx : x ∈ B
    · simpa only [indicator_of_mem hx, Pi.smul_apply] using h₃
    · simp [indicator_of_notMem hx]
  · intro u
    change ‖trialLpCut hB u‖ ≤ 1 * ‖u‖
    rw [one_mul, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (trialLpCut_ae_eq hB u)]
    exact ENNReal.toReal_mono (Lp.memLp u).eLpNorm_lt_top.ne (eLpNorm_indicator_le _ hB.nullMeasurableSet)

theorem hardModeCut_ae (hB : MeasurableSet B) (u : Lp ℂ 2 (dm j)) :
    ⇑(hardModeCut hB u) =ᵐ[dm j] B.indicator u :=
  trialLpCut_ae_eq hB u

theorem hardModeCut_norm (hB : MeasurableSet B) : ‖hardModeCut hB‖ ≤ 1 := by
  unfold hardModeCut
  apply LinearMap.mkContinuous_norm_le
  norm_num

theorem hardModeCut_selfAdjoint (hB : MeasurableSet B) : IsSelfAdjoint (hardModeCut hB) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff'.mpr
  ext u : 1
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hardModeCut_ae hB u, hardModeCut_ae hB v] with x hu hv
  rw [hu, hv]
  by_cases hx : x ∈ B
  · simp only [indicator_of_mem hx]
  · simp only [indicator_of_notMem hx, inner_zero_left, inner_zero_right]

theorem hardModeCut_free (hB : MeasurableSet B) (c : Constants) (t : ℝ)
    (u : Lp ℂ 2 (dm j)) :
    hardModeCut hB (hardSpectatorOriginalFree c j t u) =
      hardSpectatorOriginalFree c j t (hardModeCut hB u) := by
  apply Lp.ext
  filter_upwards [hardModeCut_ae hB (hardSpectatorOriginalFree c j t u),
    hardModeCut_ae hB u, hardSpectatorOriginalFree_ae c j t u,
    hardSpectatorOriginalFree_ae c j t (hardModeCut hB u)] with x h₁ h₂ h₃ h₄
  rw [h₁, h₄, h₂]
  by_cases hx : x ∈ B
  · rw [indicator_of_mem hx, indicator_of_mem hx, h₃]
  · simp only [indicator_of_notMem hx, mul_zero]

/-- A symmetric hard-sector cut commutes with the normalized Bose average. -/
theorem hardModeCut_bose (hB : MeasurableSet B)
    (hperm : ∀ (σ : Equiv.Perm (Fin j)) x, permModes σ x ∈ B ↔ x ∈ B)
    (u : Lp ℂ 2 (dm j)) :
    hardModeCut hB (hardBoseSymmetrizer j u) = hardBoseSymmetrizer j (hardModeCut hB u) := by
  have h (σ : Equiv.Perm (Fin j)) :
      hardModeCut hB (hardModePermutation σ u) = hardModePermutation σ (hardModeCut hB u) := by
    apply Lp.ext
    filter_upwards [hardModeCut_ae hB (hardModePermutation σ u), hardModePermutation_ae σ u,
      hardModePermutation_ae σ (hardModeCut hB u),
      (permModes_preserving σ).quasiMeasurePreserving.ae (hardModeCut_ae hB u)] with x h₁ h₂ h₃ h₄
    rw [h₁, h₃, Function.comp_apply, h₄]
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx, indicator_of_mem ((hperm σ x).mpr hx)]
      exact h₂
    · simp only [indicator_of_notMem hx, indicator_of_notMem (mt (hperm σ x).mp hx)]
  simp only [hardBoseSymmetrizer, smul_apply, sum_apply, map_sum, map_smul,
    LinearIsometry.coe_toContinuousLinearMap, h]

/-- The prescribed hard sector: every physical wave number is on the
hard side of the split. The spin coordinates remain those of the
original sector measure. -/
def hardRegion (j : ℕ) (edge : ℝ) : Set (Modes j) :=
  {p | ∀ i, edge ≤ ‖p.1 i‖}

theorem hardRegion_measurable (j : ℕ) (edge : ℝ) :
    MeasurableSet (hardRegion j edge) := by
  change MeasurableSet {p : Modes j | ∀ i, edge ≤ ‖p.1 i‖}
  rw [show {p : Modes j | ∀ i, edge ≤ ‖p.1 i‖} =
      ⋂ i : Fin j, {p : Modes j | edge ≤ ‖p.1 i‖} by ext p; simp]
  exact MeasurableSet.iInter fun i => measurableSet_le measurable_const
    (((measurable_pi_apply i).comp measurable_fst).norm)

theorem hardRegion_perm (edge : ℝ) (σ : Equiv.Perm (Fin j)) (p : Modes j) :
    permModes σ p ∈ hardRegion j edge ↔ p ∈ hardRegion j edge := by
  simp only [hardRegion, mem_ofPred_eq, permModes_apply, Function.comp_apply]
  exact (σ.surjective.forall (p := fun i => edge ≤ ‖p.1 i‖)).symm

/-- The hard-sector projection followed by Bose averaging, with the
same contraction at both ends because the event is permutation invariant. -/
def hardRegionBose (j : ℕ) (edge : ℝ) : Lp ℂ 2 (dm j) →L[ℂ] Lp ℂ 2 (dm j) :=
  (hardBoseSymmetrizer j).comp (hardModeCut (hardRegion_measurable j edge))

theorem hardRegionBose_norm (j : ℕ) (edge : ℝ) : ‖hardRegionBose j edge‖ ≤ 1 := by
  calc
    _ ≤ ‖hardBoseSymmetrizer j‖ * ‖hardModeCut (hardRegion_measurable j edge)‖ :=
      (hardBoseSymmetrizer j).opNorm_comp_le _
    _ ≤ 1 * 1 := mul_le_mul (hardBoseSymmetrizer_norm j) (hardModeCut_norm _)
      (norm_nonneg _) zero_le_one
    _ = 1 := one_mul _

theorem hardRegionBose_selfAdjoint (j : ℕ) (edge : ℝ) : IsSelfAdjoint (hardRegionBose j edge) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff'.mpr
  rw [hardRegionBose, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (hardModeCut_selfAdjoint _),
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (hardBoseSymmetrizer_selfAdjoint _)]
  ext u : 1
  exact hardModeCut_bose (hardRegion_measurable j edge) (hardRegion_perm edge) u

theorem hardRegionBose_free (c : Constants) (j : ℕ) (edge t : ℝ) (u : Lp ℂ 2 (dm j)) :
    hardRegionBose j edge (hardSpectatorOriginalFree c j t u) =
      hardSpectatorOriginalFree c j t (hardRegionBose j edge u) := by
  simp only [hardRegionBose, ContinuousLinearMap.comp_apply, hardModeCut_free,
    hardBoseSymmetrizer_free]

end QG.Scalar.Fields
