import QG.Scalar.Measurements.Stations.Recovery.StationCompletePure
import QG.Scalar.Measurements.Stations.Readout.StationMatrixTrial

/-! Transfer of branch-column bounds to complete error and unhalved record distance. -/

noncomputable section

open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Recognition QG.Witness
open private trialMatrix trialMatrix_entry trialMatrix_channel
  from QG.Scalar.Measurements.Stations.Readout.StationMatrixTrial

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {G H K : Hilbert} {ι : Type} [Fintype ι]

private theorem branchColumn_norm (F : ι → Channel H K) (A : ι → Between G H)
    {Φ : Pull G K} (hΦ : IsChannel Φ)
    (hA : ∀ X : Op K, ∀ u v : G.E, ⟪u,Φ X v⟫_ℂ =
      ∑ i, ⟪A i u,(F i).pull X (A i v)⟫_ℂ) (i : ι) : ‖A i‖ ≤ 1 := by
  obtain ⟨P, hP⟩ := hΦ
  apply ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one
  intro u hu
  have hRead := hA 1 u u
  rw [hP 1, P.total] at hRead
  have hMass : ∑ j, ‖A j u‖ ^ 2 = 1 := by
    simpa only [Channel.total, one_apply_eq_self, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, hu, one_pow, Complex.ofReal_re,
      Complex.re_sum] using congrArg Complex.re hRead.symm
  have hi := Finset.single_le_sum (f := fun j => ‖A j u‖ ^ 2)
    (fun j _ => sq_nonneg ‖A j u‖) (Finset.mem_univ i)
  rw [hMass] at hi
  exact le_of_sq_le_sq (by simpa only [one_pow] using hi) zero_le_one

/-- A uniform column error gives the same per-record tolerance in both estimates. -/
theorem stationBranchError {G H K : Hilbert} {ι : Type} [Fintype ι]
    (F : ι → Channel H K) (A B : ι → Between G H)
    {Φ Ψ : Pull G K} (hΦ : IsChannel Φ) (hΨ : IsChannel Ψ)
    (hA : ∀ X : Op K, ∀ u v : G.E, ⟪u,Φ X v⟫_ℂ =
      ∑ i, ⟪A i u,(F i).pull X (A i v)⟫_ℂ)
    (hB : ∀ X : Op K, ∀ u v : G.E, ⟪u,Ψ X v⟫_ℂ =
      ∑ i, ⟪B i u,(F i).pull X (B i v)⟫_ℂ)
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ i u, ‖u‖ = 1 → ‖A i u - B i u‖ ≤ ε) :
    ErrorLE Φ Ψ (Fintype.card ι * (2*ε)) ∧
      ∀ u, ‖u‖ = 1 → (∑ i, |‖A i u‖^2 - ‖B i u‖^2|) ≤ Fintype.card ι * (2*ε) := by
  have hNormA := branchColumn_norm F A hΦ hA
  have hNormB := branchColumn_norm F B hΨ hB
  have hNormDiff (i : ι) : ‖A i - B i‖ ≤ ε :=
    ContinuousLinearMap.opNorm_le_of_unit_norm hε (h i)
  have hSumConst : (∑ _ : ι, 2*ε) = Fintype.card ι * (2*ε) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  constructor
  · apply stationCompletePure hΦ hΨ (by positivity)
    intro n _ D hD v hv
    let z : Idle G (Fin n) := ⟨v, Memℓp.all _⟩
    have hz : ‖z‖ = 1 := by
      apply (sq_eq_sq₀ (norm_nonneg z) zero_le_one).mp
      rw [← (idleSquare z).tsum_eq, tsum_fintype, one_pow]
      exact hv
    have hAmplify {M : Between G H} {a : ℝ} (hM : ‖M‖ ≤ a) : ‖amplify (Fin n) M z‖ ≤ a := by
      simpa only [hz, mul_one] using
        (amplify (Fin n) M).le_of_opNorm_le ((amplifyBound (Fin n) M).trans hM) z
    let X (i : ι) := trialMatrix (fun j l => (F i).pull (D j l))
    let enter (C : ι → Between G H) (i : ι) := amplify (Fin n) (C i) z
    have hDiff (i : ι) : enter A i - enter B i = amplify (Fin n) (A i - B i) z := by
      apply lp.ext
      funext j
      rfl
    have hPair (C : ι → Between G H) (Ω : Pull G K)
        (hΩ : ∀ Q : Op K, ∀ u w : G.E, ⟪u, Ω Q w⟫_ℂ =
          ∑ i, ⟪C i u, (F i).pull Q (C i w)⟫_ℂ) :
        (∑ j, ∑ l, ⟪v j, Ω (D j l) (v l)⟫_ℂ) =
          ∑ i, ⟪enter C i, X i (enter C i)⟫_ℂ := by
      simp only [hΩ, X, trialMatrix_entry (H := H), enter, amplifyApply]
      exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
    have hTerm (i : ι) : ‖⟪enter A i, X i (enter A i)⟫_ℂ - ⟪enter B i, X i (enter B i)⟫_ℂ‖ ≤ 2*ε := by
      have hx : ‖X i‖ ≤ 1 := trialMatrix_channel (F i) D hD
      apply (diagonalGap hx (enter A i) (enter B i)).trans
      have ha : ‖enter A i‖ ≤ 1 := hAmplify (hNormA i)
      have hb : ‖enter B i‖ ≤ 1 := hAmplify (hNormB i)
      rw [hDiff]
      exact mul_le_mul (by linarith) (hAmplify (hNormDiff i)) (norm_nonneg _) (by norm_num)
    rw [hPair A Φ hA, hPair B Ψ hB, ← Finset.sum_sub_distrib, ← hSumConst]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hTerm i)
  · intro u hu
    rw [← hSumConst]
    refine Finset.sum_le_sum fun i _ => ?_
    have ha : ‖A i u‖ ≤ 1 := by simpa only [hu, mul_one] using (A i).le_of_opNorm_le (hNormA i) u
    have hb : ‖B i u‖ ≤ 1 := by simpa only [hu, mul_one] using (B i).le_of_opNorm_le (hNormB i) u
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul (by linarith) ((abs_norm_sub_norm_le (A i u) (B i u)).trans (h i u hu))
      (abs_nonneg _) (by norm_num)

end QG.Scalar.Measurements.Stations
