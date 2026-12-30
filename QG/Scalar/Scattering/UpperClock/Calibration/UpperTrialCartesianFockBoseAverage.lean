import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpinKernelAverage
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianFockSeries
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialChangedLegBose

/-! Bose averaging of the coefficient between the two exact Fock count carriers. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel
open private trialAnnularChangedLegMap compressRow from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialChangedLegRow
open private trialUnchangedEnergy_measurable trialCartesianAnnularRow trialCartesianAnnularRow_bound
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianFockSeries

private abbrev TrialBosePerms (o i : ℕ) := Equiv.Perm (Fin o) × Equiv.Perm (Fin i)

private def trialBoseKernelTerm {o i : ℕ} (K : Spins o → Spins i → Shell o × Shell i → ℂ)
    (b : TrialBosePerms o i) : Spins o → Spins i → Shell o × Shell i → ℂ :=
  trialActiveSpinOutputKernel b.1 (trialSpinSlotPerm b.1)
    (trialActiveSpinInputKernel b.2.symm (trialSpinSlotPerm b.2).symm K)

/-- The normalized Bose coefficient averages all paired slot permutations
on both lists. Its value is on the original Cartesian spin and momentum lists. -/
def trialBoseAveragedKernel {o i : ℕ} (K : Spins o → Spins i → Shell o × Shell i → ℂ) :
    Spins o → Spins i → Shell o × Shell i → ℂ :=
  trialSpinKernelAverage (trialBoseKernelTerm K)

theorem trialBoseAveragedKernel_apply {o i : ℕ} (K : Spins o → Spins i → Shell o × Shell i → ℂ)
    (d : Spins o) (e : Spins i) (z : Shell o × Shell i) :
    trialBoseAveragedKernel K d e z =
      (Fintype.card (Equiv.Perm (Fin o) × Equiv.Perm (Fin i)) : ℂ)⁻¹ *
        ∑ b : Equiv.Perm (Fin o) × Equiv.Perm (Fin i),
          K (d ∘ b.1) (e ∘ b.2) (trialShellPerm b.1 z.1, trialShellPerm b.2 z.2) := rfl

variable {H : Hilbert} {hbar : ℝ} (F : Fock H hbar) {V : Set Space3} (hV : MeasurableSet V)
variable (c : Constants) {m n : ℕ} {R C : ℝ}
variable {K : Spins (m+2) → Spins (n+2) → Shell (m+2) × Shell (n+2) → ℂ}
variable (hR : 0 ≤ R) (hmK : ∀ d e, Measurable (K d e)) (hC : ∀ d e z, ‖K d e z‖ ≤ C)
variable (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))

include hmK in
private theorem trialBoseKernelTerm_measurable (b : TrialBosePerms (m+2) (n+2)) (d e) :
    Measurable (trialBoseKernelTerm K b d e) :=
  trialActiveSpinOutputKernel_measurable
    (trialActiveSpinInputKernel_measurable hmK b.2.symm (trialSpinSlotPerm b.2).symm) b.1 (trialSpinSlotPerm b.1) d e

include hC in
private theorem trialBoseKernelTerm_norm_le (b : TrialBosePerms (m+2) (n+2)) (d e z) :
    ‖trialBoseKernelTerm K b d e z‖ ≤ C :=
  trialActiveSpinOutputKernel_norm_le
    (trialActiveSpinInputKernel_norm_le hC b.2.symm (trialSpinSlotPerm b.2).symm) b.1 (trialSpinSlotPerm b.1) d e z

include hK in
private theorem trialBoseKernelTerm_support (b : TrialBosePerms (m+2) (n+2)) (d e) {z}
    (hz : trialBoseKernelTerm K b d e z ≠ 0) :
    (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R) :=
  trialActiveSpinOutputKernel_support
    (trialActiveSpinInputKernel_support hK b.2.symm (trialSpinSlotPerm b.2).symm) b.1 (trialSpinSlotPerm b.1) d e hz

include hmK in
theorem trialBoseAveragedKernel_measurable (d e) : Measurable (trialBoseAveragedKernel K d e) :=
  trialSpinKernelAverage_measurable _ (trialBoseKernelTerm_measurable hmK) d e

include hC in
theorem trialBoseAveragedKernel_norm_le (d e z) : ‖trialBoseAveragedKernel K d e z‖ ≤ C :=
  trialSpinKernelAverage_norm_le _ (trialBoseKernelTerm_norm_le hC) d e z

include hK in
theorem trialBoseAveragedKernel_support (d e) {z} (hz : trialBoseAveragedKernel K d e z ≠ 0) :
    (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R) :=
  trialSpinKernelAverage_support _ (trialBoseKernelTerm_support hK) d e hz

local notation "τ[" s "," d "]" => trialChangedLegSpectators (trialAnnularSpectators V d) s

private theorem trialAnnularFockChangedLegSlice_apply (s d o i : ℕ) (r : ℝ)
    (T : TrialActiveSpinL2 τ[s,d] i →L[ℂ] TrialActiveSpinL2 τ[s,d] o) (v : H.E) :
    trialAnnularFockSlice F hV o i s d r (trialAnnularChangedLegRow s d o i hV T) v =
      (trialDividedLadderFactor r o i s : ℂ) •
        (trialAnnularFockChangedLegInput F hV s d o).adjoint
          (T (trialAnnularFockChangedLegInput F hV s d i v)) := by
  simp only [trialAnnularFockSlice, trialAnnularChangedLegRow, compressRow, trialAnnularFockChangedLegInput,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply, smul_apply]

set_option maxHeartbeats 1200000 in
/-- Both physical count restrictions absorb the paired permutations.
The literal averaged coefficient has the original divided-ladder slice. -/
theorem trialCartesianFockSlice_boseAverage (s d : ℕ) (r : ℝ) :
    trialAnnularFockSlice F hV (m+2) (n+2) s d r (trialCartesianAnnularRow hV c hR
      (trialBoseAveragedKernel_measurable hmK) (trialBoseAveragedKernel_norm_le hC)
      (trialBoseAveragedKernel_support hK) 0 s d) =
    trialAnnularFockSlice F hV (m+2) (n+2) s d r (trialCartesianAnnularRow hV c hR hmK hC hK 0 s d) := by
  let μ := τ[s,d]
  let hE := trialUnchangedEnergy_measurable s d
  let I := trialAnnularFockChangedLegInput F hV s d (n+2)
  let O := trialAnnularFockChangedLegInput F hV s d (m+2)
  let T := spatialTrialActiveSpinRow c μ hE hR hmK hC hK 0
  have hi := trialAnnularFockChangedLeg_bose F hV s d (n+2)
  have ho := trialAnnularFockChangedLeg_bose F hV s d (m+2)
  ext u : 1
  simp only [trialCartesianAnnularRow, trialAnnularFockChangedLegSlice_apply]
  congr 1
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
  change ⟪O v, spatialTrialActiveSpinRow c μ hE hR
    (trialSpinKernelAverage_measurable (trialBoseKernelTerm K) (trialBoseKernelTerm_measurable hmK))
    (trialSpinKernelAverage_norm_le (trialBoseKernelTerm K) (trialBoseKernelTerm_norm_le hC))
    (trialSpinKernelAverage_support (trialBoseKernelTerm K) (trialBoseKernelTerm_support hK)) 0 (I u)⟫_ℂ =
      ⟪O v,T (I u)⟫_ℂ
  rw [spatialTrialActiveSpinRow_kernelAverage, inner_smul_right, inner_sum]
  have heq (b : TrialBosePerms (m+2) (n+2)) :
      ⟪O v, spatialTrialActiveSpinRow c μ hE hR (trialBoseKernelTerm_measurable hmK b)
        (trialBoseKernelTerm_norm_le hC b) (trialBoseKernelTerm_support hK b) 0 (I u)⟫_ℂ =
        ⟪O v,T (I u)⟫_ℂ := by
    let U := trialActiveSpinPerm μ b.1 (trialSpinSlotPerm b.1)
    let W := trialActiveSpinPerm μ b.2.symm (trialSpinSlotPerm b.2).symm
    have hW : W (I u) = I u := by
      have hπ : (trialSpinSlotPerm b.2).symm = trialSpinSlotPerm b.2.symm := by
        ext i
        rfl
      change trialActiveSpinPerm μ b.2.symm (trialSpinSlotPerm b.2).symm (I u) = I u
      rw [hπ]
      exact hi b.2.symm u
    have hRow : U (T (W (I u))) = spatialTrialActiveSpinRow c μ hE hR
        (trialBoseKernelTerm_measurable hmK b) (trialBoseKernelTerm_norm_le hC b)
        (trialBoseKernelTerm_support hK b) 0 (I u) := by
      change trialActiveSpinPerm μ b.1 (trialSpinSlotPerm b.1)
        (spatialTrialActiveSpinRow c μ hE hR hmK hC hK 0
          (trialActiveSpinPerm μ b.2.symm (trialSpinSlotPerm b.2).symm (I u))) = _
      rw [spatialTrialActiveSpinRow_inputPerm, spatialTrialActiveSpinRow_outputPerm]
      rfl
    rw [← hRow, hW]
    calc
      _ = ⟪U (O v),U (T (I u))⟫_ℂ := congrArg (fun w => ⟪w,U (T (I u))⟫_ℂ) (ho b.1 v).symm
      _ = _ := U.inner_map_map _ _
  change (Fintype.card (TrialBosePerms (m+2) (n+2)) : ℂ)⁻¹ *
    (∑ b, ⟪O v, spatialTrialActiveSpinRow c μ hE hR (trialBoseKernelTerm_measurable hmK b)
      (trialBoseKernelTerm_norm_le hC b) (trialBoseKernelTerm_support hK b) 0 (I u)⟫_ℂ) = ⟪O v,T (I u)⟫_ℂ
  have hc : (Fintype.card (TrialBosePerms (m+2) (n+2)) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp only [heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- The same coefficient average leaves the full physical annular Wick
sum unchanged. Both cutoff and ladder factors are the original ones. -/
theorem trialCartesianFockSeries_boseAverage {r B : ℝ} (hr : 1 ≤ r) (hB : 0 ≤ B) :
    trialCartesianFockSeries F hV c hR (trialBoseAveragedKernel_measurable hmK)
      (trialBoseAveragedKernel_norm_le hC) (trialBoseAveragedKernel_support hK) hr hB 0 =
    trialCartesianFockSeries F hV c hR hmK hC hK hr hB 0 := by
  let T := trialCartesianAnnularRow hV c hR hmK hC hK 0
  let hmJ := trialBoseAveragedKernel_measurable hmK
  let hCJ := trialBoseAveragedKernel_norm_le hC
  let hJ := trialBoseAveragedKernel_support hK
  let A := trialCartesianAnnularRow hV c hR hmJ hCJ hJ 0
  let hprice := trialCartesianSpinPrice_nonneg m n R C
  ext v : 1
  have hT := trialAnnularSeries_hasSum F hV (m+2) (n+2) hr hB hprice T
    (trialCartesianAnnularRow_bound hV c hR hmK hC hK 0) v
  have hA := trialAnnularSeries_hasSum F hV (m+2) (n+2) hr hB hprice A
    (trialCartesianAnnularRow_bound hV c hR hmJ hCJ hJ 0) v
  refine hA.tsum_eq.symm.trans ((tsum_congr fun z => ?_).trans hT.tsum_eq)
  have he := trialCartesianFockSlice_boseAverage F hV c hR hmK hC hK z.1 z.2 r
  unfold trialAnnularCutSlice
  split_ifs
  · exact congrArg (fun U : Op H => U v) he
  · rfl

end QG.Scalar.Scattering
