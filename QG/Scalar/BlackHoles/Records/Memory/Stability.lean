import QG.Scalar.BlackHoles.Records.Memory.Processing
import QG.Recognition.Preparation

/-! Consequences of a complete error bound for readouts, privacy, and recovery. -/

noncomputable section
open scoped InnerProductSpace ENNReal
namespace QG.Scalar.Records
open QG.ScalarModel QG.Recognition QG.Witness

variable {H K : Hilbert}

theorem predual_symm {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (ρ σ : Density V) :
    predual ρ σ = predual σ ρ := by
  unfold predual
  congr 1
  ext r
  constructor <;> rintro ⟨T, hT, hn, rfl⟩ <;> exact ⟨T, hT, hn, norm_sub_rev _ _⟩

theorem completeError_symm (A B : Channel H K) (S : Set (State H)) :
    completeError A B S = completeError B A S := by
  unfold completeError
  congr 1
  ext r
  constructor <;> rintro ⟨R, hR, ρ, τ, hτ, hm, σ, σ', hσ, hσ', rfl⟩ <;>
    exact ⟨R, hR, ρ, τ, hτ, hm, σ', σ, hσ', hσ, predual_symm _ _⟩

theorem ErrorLE_symm {Φ Ψ : Pull H K} {δ : ℝ} {S : Set (State H)}
    (h : ErrorLE Φ Ψ δ S) : ErrorLE Ψ Φ δ S := by
  obtain ⟨A, B, hp, he⟩ := h
  exact ⟨B, A, fun T => (hp T).symm, (completeError_symm B A S).trans_le he⟩

private theorem norm_idleAxis_unit (x : H.E) : ‖idleAxis H () x‖ = ‖x‖ := by
  let : DecidableEq Unit := Classical.decEq Unit
  rw [idleAxis, lp.singleContinuousLinearMap_apply]
  exact lp.norm_single (E := fun _ : Unit => H.E) (by norm_num : 0 < (2 : ENNReal)) () x

private def singletonDensity (ρ : State H) : Density (Idle H Unit) where
  vec n := idleAxis H () (ρ.vec n)
  trace_one := by simpa only [norm_idleAxis_unit] using ρ.trace_one

private theorem singleton_block (ρ : State H) (i j : Unit) (T : Op H) :
    block (singletonDensity ρ) i j T = ρ.read T := by
  cases i
  cases j
  simp only [block, Density.read, singletonDensity, idleAxis, lp.singleContinuousLinearMap_apply,
    lp.single_apply, Pi.single_eq_same]

private theorem unitBlock_norm (T : Op H) : ‖unitBlock () () T‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
  intro z
  rw [unitBlock, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    norm_idleAxis_unit, idleAxisAdjoint]
  exact (T.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by norm_num) z ()) (norm_nonneg T))

/-- Test ordinary reduced outputs by using a one-dimensional idle. -/
theorem predual_of_error {Φ Ψ : Pull H K} {δ : ℝ} {S : Set (State H)}
    (h : ErrorLE Φ Ψ δ S) {ρ : State H} (hr : ρ ∈ S) {σ τ : State K}
    (hσ : Reduced Φ ρ σ) (hτ : Reduced Ψ ρ τ) : predual σ τ ≤ δ := by
  obtain ⟨A, B, hp, he⟩ := h
  have hm : HasMarginal (singletonDensity ρ) ρ := fun T => by
    simp only [singleton_block, tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
  have ha : Applies A (singletonDensity ρ) (singletonDensity σ) := by
    intro i j T
    rw [singleton_block, singleton_block, hσ T, (hp T).1]
  have hb : Applies B (singletonDensity ρ) (singletonDensity τ) := by
    intro i j T
    rw [singleton_block, singleton_block, hτ T, (hp T).2]
  apply csSup_le (Set.nonempty_of_mem (zeroReading σ τ))
  rintro _ ⟨T, _, hT, rfl⟩
  have ht : ‖σ.read T - τ.read T‖ ≤ predual (singletonDensity σ) (singletonDensity τ) := by
    rw [← singleton_block σ () () T, ← singleton_block τ () () T, ← readBlock, ← readBlock]
    exact le_csSup (unitBound _ _) ⟨unitBlock () () T, Set.mem_univ _, (unitBlock_norm T).trans hT, rfl⟩
  exact ht.trans ((le_completeError hr hm ha hb).trans he)

private def replacementErrors (A : Channel H K) (S : Set (State H)) : Set ℝ :=
  {r | ∃ τ C, Replacement C τ ∧ r = completeError A C S}

private theorem replacementErrors_bddBelow (A : Channel H K) (S : Set (State H)) :
    BddBelow (replacementErrors A S) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨_, C, _, rfl⟩
  exact completeError_nonneg A C S

/-- Compare replacement infima on the same promise without assuming attainment. -/
theorem replacementDistance_le_add (A B : Channel H K) (S : Set (State H)) :
    replacementDistance A S ≤ completeError A B S + replacementDistance B S := by
  change sInf (replacementErrors A S) ≤ completeError A B S + sInf (replacementErrors B S)
  by_cases hK : Nonempty (State K)
  · obtain ⟨τ⟩ := hK
    have hB : (replacementErrors B S).Nonempty :=
      ⟨_, τ, prepare H τ, prepareReplacement H τ, rfl⟩
    rw [add_comm, ← sub_le_iff_le_add]
    apply le_csInf hB
    rintro _ ⟨ω, C, hC, rfl⟩
    rw [sub_le_iff_le_add, add_comm]
    exact (csInf_le (replacementErrors_bddBelow A S) ⟨ω, C, hC, rfl⟩).trans
      (completeError_triangle A B C S)
  · have hempty (C : Channel H K) : replacementErrors C S = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨τ, _, _, _⟩ => hK ⟨τ⟩
    rw [hempty A, hempty B, Real.sInf_empty, add_zero]
    exact completeError_nonneg A B S

theorem privacy_transfer {Φ Ψ : Pull H K} {δ ε : ℝ} {S : Set (State H)}
    (h : ErrorLE Φ Ψ δ S) (hΨ : PrivateLE Ψ ε S) : PrivateLE Φ (δ + ε) S := by
  obtain ⟨A, B, hp, he⟩ := h
  obtain ⟨B', hp', hε⟩ := hΨ
  have hB : B = B' := channel_eq_of_pull_eq fun T => (hp T).2.symm.trans (hp' T)
  subst B'
  exact ⟨A, fun T => (hp T).1, (replacementDistance_le_add A B S).trans (add_le_add he hε)⟩

theorem decode_transfer {Φ Ψ : Pull H K} {δ ε : ℝ} {S : Set (State H)}
    (h : ErrorLE Φ Ψ δ S) (hΨ : CanDecode Ψ ε S) : CanDecode Φ (δ + ε) S := by
  obtain ⟨_, D, hD⟩ := hΨ
  have hΦ : IsChannel Φ := by
    obtain ⟨A, _, hp, _⟩ := h
    exact ⟨A, fun T => (hp T).1⟩
  exact ⟨hΦ, D, ErrorLE_triangle (ErrorLE_post D h) hD⟩

end QG.Scalar.Records
