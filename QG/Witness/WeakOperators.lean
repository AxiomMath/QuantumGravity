import QG.Witness.ReadMeasure
import QG.ScalarModel.Processes

/-! A bounded sequence of operators with limits on all normal
states defines an operator on the same Hilbert space. -/

noncomputable section
open Filter NormedSpace
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Witness
open ScalarModel Recognition

variable {H K : Hilbert} {T : ℕ → Op H} {A B : Op H} {M : ℝ}

theorem operatorReadExt (h : ∀ ρ : State H, ρ.read A = ρ.read B) : A = B := by
  apply operatorDiag
  intro v
  by_cases hv : v = 0
  · simp [hv]
  rw [normalizedEntry v hv,normalizedEntry v hv,h]

def EntryLimit (T : ℕ → Op H) (A : Op H) :=
  ∀ u v, Tendsto (fun n => ⟪u,T n v⟫_ℂ) atTop (𝓝 ⟪u,A v⟫_ℂ)

private theorem polarLimit {d : H.E → ℂ}
    (h : ∀ v, Tendsto (fun n => ⟪v,T n v⟫_ℂ) atTop (𝓝 (d v))) (u v : H.E) :
    Tendsto (fun n => ⟪u,T n v⟫_ℂ) atTop
      (𝓝 ((d (u+v) - d (u-v) - Complex.I * (d (u + Complex.I • v) -
        d (u - Complex.I • v))) / 4)) := by
  have he (n) := polarPair u v (T n u) (T n v)
  simp only [← map_add,← map_sub,← map_smul] at he
  simp_rw [he]
  exact (((h _).sub (h _)).sub (((h _).sub (h _)).const_mul _)).div_const _

theorem entryLimitOfRead (h : ∀ ρ : State H,
    Tendsto (fun n => ρ.read (T n)) atTop (𝓝 (ρ.read A))) : EntryLimit T A := by
  have hd (v : H.E) : Tendsto (fun n => ⟪v,T n v⟫_ℂ) atTop (𝓝 ⟪v,A v⟫_ℂ) := by
    by_cases hv : v = 0
    · simp [hv]
    simp_rw [normalizedEntry v hv]
    exact (h _).const_mul _
  intro u v
  have he := polarPair u v (A u) (A v)
  simp only [← map_add,← map_sub,← map_smul] at he
  rw [he]
  exact polarLimit hd u v

namespace EntryLimit

theorem squares (h : EntryLimit T A) (hb : ∀ n, ‖T n‖ ≤ M)
    {x : ℕ → H.E} (hx : Summable fun i => ‖x i‖ ^ 2) :
    Tendsto (fun n => ∑' i, ⟪x i,T n (x i)⟫_ℂ) atTop (𝓝 (∑' i, ⟪x i,A (x i)⟫_ℂ)) :=
  tendsto_tsum_of_dominated_convergence (hx.mul_left M) (fun i => h (x i) (x i))
    (.of_forall fun n i => diagonalBound (hb n) (x i))

theorem read (h : EntryLimit T A) (hb : ∀ n, ‖T n‖ ≤ M) (ρ : State H) :
    Tendsto (fun n => ρ.read (T n)) atTop (𝓝 (ρ.read A)) :=
  h.squares hb ρ.trace_one.summable

theorem pull (h : EntryLimit T A) (hb : ∀ n, ‖T n‖ ≤ M) (F : Operation K H) :
    EntryLimit (fun n => F.pull (T n)) (F.pull A) := by
  apply entryLimitOfRead
  intro ρ
  obtain ⟨v,hs,_,he⟩ := F.normal ρ
  simp only [he]
  exact h.squares hb hs

theorem mul (h : EntryLimit T A) (B : Op H) :
    EntryLimit (fun n => T n * B) (A * B) :=
  fun u v => h u (B v)

end EntryLimit

private theorem representEntries (hb : ∀ n, ‖T n‖ ≤ M) (q : H.E → H.E → ℂ)
    (h : ∀ u v, Tendsto (fun n => ⟪u,T n v⟫_ℂ) atTop (𝓝 (q u v))) :
    ∃ A, ‖A‖ ≤ M ∧ EntryLimit T A := by
  have hm := (norm_nonneg _).trans (hb 0)
  have bound (u v) : ‖q u v‖ ≤ M * ‖u‖ * ‖v‖ := by
    apply le_of_tendsto (h u v).norm
    refine .of_forall fun n => (norm_inner_le_norm _ _).trans ?_
    rw [mul_comm M, mul_assoc]
    exact mul_le_mul_of_nonneg_left (((T n).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hb n) (norm_nonneg _))) (norm_nonneg _)
  let F : H.E →ₗ⋆[ℂ] H.E →ₗ[ℂ] ℂ :=
    LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) q
      (fun u v w => tendsto_nhds_unique (h _ _) (((h u w).add (h v w)).congr
        fun _ => (inner_add_left ..).symm))
      (fun a v w => tendsto_nhds_unique (h _ _) (((h v w).const_mul (conj a)).congr
        fun _ => (inner_smul_left ..).symm))
      (fun u v w => tendsto_nhds_unique (h _ _) (((h u v).add (h u w)).congr
        fun _ => by rw [map_add,inner_add_right]))
      (fun a u v => tendsto_nhds_unique (h _ _) (((h u v).const_mul a).congr
        fun _ => by rw [map_smul,inner_smul_right]))
  let A := (InnerProductSpace.continuousLinearMapOfBilin (F.mkContinuous₂ M bound)).adjoint
  have he (v w) : ⟪v,A w⟫_ℂ = q v w := by
    unfold A
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact InnerProductSpace.continuousLinearMapOfBilin_apply _ v w
  refine ⟨A,A.opNorm_le_bound hm ?_,fun u v => by rw [he]; exact h u v⟩
  intro v
  by_cases hv : A v = 0
  · rw [hv,norm_zero]
    positivity
  have ha := bound (A v) v
  rw [← he,inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,norm_pow,
    Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),_root_.sq,mul_comm M,mul_assoc] at ha
  exact le_of_mul_le_mul_left ha (norm_pos_iff.mpr hv)

theorem representReadings (hb : ∀ n, ‖T n‖ ≤ M) {r : State H → ℂ}
    (h : ∀ ρ, Tendsto (fun n => ρ.read (T n)) atTop (𝓝 (r ρ))) :
    ∃ A : Op H, ‖A‖ ≤ M ∧ ∀ ρ : State H, ρ.read A = r ρ := by
  have hd (v : H.E) : ∃ z, Tendsto (fun n => ⟪v,T n v⟫_ℂ) atTop (𝓝 z) := by
    by_cases hv : v = 0
    · exact ⟨0,by simp [hv]⟩
    simp_rw [normalizedEntry v hv]
    exact ⟨_,(h _).const_mul _⟩
  choose d hd using hd
  obtain ⟨A,ha,hl⟩ := representEntries hb _ (polarLimit hd)
  exact ⟨A,ha,fun ρ => tendsto_nhds_unique (hl.read hb ρ) (h ρ)⟩

end QG.Witness
