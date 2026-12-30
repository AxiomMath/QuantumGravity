import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerBodySum
import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerVacuumThinning
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitPhysicalDrain
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitZeroBlock
import QG.Scalar.BlackHoles.Barriers.Apertures.Scattering
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Escape on the augmented body sum with the physical centered shift. -/

noncomputable section

open Filter Matrix MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Recognition
open scoped Classical Topology InnerProductSpace ENNReal ComplexConjugate Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic

set_option maxHeartbeats 900000

open private partnerBodyColumn ground_legal from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerBodySum
open private finiteWindow visitSlotSpace_mono visitFree_positive visitFree_iterate_support
  from QG.Scalar.BlackHoles.Microscopic.Partners.VisitPastFock
open private iterate_unitary_isometry iterate_unitary_norm unitaryOp_pow_apply from QG.Scalar.BlackHoles.Microscopic.Partners.VisitExit
open private norm_matrix_entry finite_level_split from QG.Scalar.BlackHoles.Microscopic.Partners.VisitPhysicalDrain

variable {c : Constants} (x : Realized c) {s : IdleLaw.Setting} (d : Mesh s)
variable {μ : Measure Mat3} (D : PartnerFrame.Data s μ)

abbrev PartnerLevelRows (m : ℕ) := Fin (dimension d m) ×
  {a : Option D.Index // PartnerWalk.legal s m a}

private abbrev AugmentedBody := partnerBodyHilbert x d D

private abbrev partnerCoord (i : PartnerBodyIndex d D) : Between (AugmentedBody x d D) x.H :=
  lp.evalCLM ℂ (fun _ : PartnerBodyIndex d D => x.H.E) 2 i

/-- Apply the finite body-row matrix while leaving the common field factor
alone. Rows include the carried partner label exactly where it is legal. -/
def partnerLevelMatrix (m : ℕ) (A : Matrix (PartnerLevelRows d D m) (PartnerLevelRows d D m) ℂ) :
    Op (AugmentedBody x d D) :=
  ∑ i, (partnerBodyColumn x d D ⟨m, i⟩).toContinuousLinearMap.comp
    (∑ j, A i j • partnerCoord x d D ⟨m, j⟩)

private theorem partnerLevelMatrix_sum (m : ℕ)
    (A : Matrix (PartnerLevelRows d D m) (PartnerLevelRows d D m) ℂ) (v : (AugmentedBody x d D).E) :
    partnerLevelMatrix x d D m A v =
      ∑ i, partnerBodyColumn x d D ⟨m, i⟩ (∑ j, A i j • v ⟨m, j⟩) := by
  simp only [partnerLevelMatrix, _root_.sum_apply, ContinuousLinearMap.comp_apply, _root_.smul_apply]
  rfl

private theorem partnerLevelMatrix_same (m : ℕ)
    (A : Matrix (PartnerLevelRows d D m) (PartnerLevelRows d D m) ℂ) (v : (AugmentedBody x d D).E)
    (i : PartnerLevelRows d D m) :
    partnerLevelMatrix x d D m A v ⟨m, i⟩ = ∑ j, A i j • v ⟨m, j⟩ := by
  rw [partnerLevelMatrix_sum, lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single i]
  · exact lp.single_apply_self _ _ _
  · intro j _ hj
    exact lp.single_apply_ne _ _ _ (fun h => hj (eq_of_heq (Sigma.mk.inj_iff.mp h.symm).2))
  · simp

private theorem partnerLevelMatrix_other (m : ℕ)
    (A : Matrix (PartnerLevelRows d D m) (PartnerLevelRows d D m) ℂ) (v : (AugmentedBody x d D).E)
    (i : PartnerBodyIndex d D) (hi : i.1 ≠ m) :
    partnerLevelMatrix x d D m A v i = 0 := by
  rw [partnerLevelMatrix_sum, lp.coeFn_sum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun j _ => lp.single_apply_ne _ _ _ (fun h => hi (congrArg Sigma.fst h))

def partnerLevelProjection (m : ℕ) : Op (AugmentedBody x d D) := partnerLevelMatrix x d D m 1

private theorem partnerLevelProjection_apply (m : ℕ) (v : (AugmentedBody x d D).E)
    (i : PartnerBodyIndex d D) :
    partnerLevelProjection x d D m v i = if i.1 = m then v i else 0 := by
  rcases i with ⟨j,i⟩
  by_cases h : j = m
  · subst j
    change partnerLevelMatrix x d D m 1 v ⟨m, i⟩ = if m = m then v ⟨m, i⟩ else 0
    rw [ite_eq_left rfl, partnerLevelMatrix_same]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [Matrix.one_apply_ne hj.symm, zero_smul]
    · simp
  · simp only [h, ite_false, partnerLevelProjection]
    exact partnerLevelMatrix_other x d D _ _ _ _ h

private theorem partnerLevelProjection_contract (m : ℕ) (v : (AugmentedBody x d D).E) :
    ‖partnerLevelProjection x d D m v‖ ≤ ‖v‖ := by
  apply lp.norm_mono (by norm_num)
  intro i
  rw [partnerLevelProjection_apply]
  split
  · exact le_rfl
  · simp

private theorem partnerSum_levels (M : ℕ) (v : (AugmentedBody x d D).E)
    (hM : ∀ i : PartnerBodyIndex d D, M < i.1 → v i = 0) :
    ∑ m ∈ Finset.range (M+1), partnerLevelProjection x d D m v = v := by
  apply lp.ext
  funext i
  change (∑ m ∈ Finset.range (M+1), partnerLevelProjection x d D m v) i = v i
  rw [lp.coeFn_sum, Finset.sum_apply]
  change (∑ m ∈ Finset.range (M+1), partnerLevelProjection x d D m v i) = v i
  calc
    _ = ∑ m ∈ Finset.range (M+1), if i.1 = m then v i else 0 :=
      Finset.sum_congr rfl (fun m _ => partnerLevelProjection_apply x d D m v i)
    _ = _ := by
      by_cases hi : i.1 ≤ M
      · rw [Finset.sum_eq_single i.1]
        · rw [ite_eq_left rfl]
        · intro j _ hj
          rw [ite_eq_right hj.symm]
        · intro h
          exact (h (Finset.mem_range.mpr (by omega))).elim
      · rw [hM i (lt_of_not_ge hi)]
        apply Finset.sum_eq_zero
        intro j hj
        rw [ite_eq_right (show i.1 ≠ j from fun h =>
          hi (h ▸ Nat.le_of_lt_succ (Finset.mem_range.mp hj)))]

private def partnerGroundIndex : PartnerBodyIndex d D :=
  ⟨0, ⟨0, by simp [visit_dimension_zero]⟩, ⟨none, ground_legal D⟩⟩

private theorem partnerGround_unique (i : PartnerBodyIndex d D) (hi : i.1 = 0) :
    i = partnerGroundIndex d D := by
  obtain ⟨m,j,a,ha⟩ := i
  dsimp only at hi
  subst m
  have hj : j = ⟨0, by simp [visit_dimension_zero]⟩ := by
    have h := j.isLt.trans_eq (visit_dimension_zero d)
    exact Fin.ext (by change j.val = 0; omega)
  have hav : a = none := by
    cases a with
    | none => rfl
    | some b =>
      exact False.elim ((not_lt_of_ge (ground_legal D)) ha)
  subst j a
  rfl

private theorem partnerEmpty_recovers (v : (AugmentedBody x d D).E) :
    (partnerEmpty x d D).toContinuousLinearMap.adjoint v = v (partnerGroundIndex d D) := by
  apply ext_inner_left ℂ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact lp.inner_single_left _ _ _

private theorem partnerLevelProjection_ground (v : (AugmentedBody x d D).E) :
    partnerLevelProjection x d D 0 v = projector (partnerEmpty x d D) v := by
  apply lp.ext
  funext i
  rw [partnerLevelProjection_apply]
  change _ = (lp.single (E := fun _ : PartnerBodyIndex d D => x.H.E) 2
    (partnerGroundIndex d D) ((partnerEmpty x d D).toContinuousLinearMap.adjoint v)) i
  rw [partnerEmpty_recovers]
  split
  · rename_i hi
    rw [partnerGround_unique d D i hi, lp.single_apply_self]
  · rename_i hi
    have hne : i ≠ partnerGroundIndex d D := fun e => hi
      (congrArg (fun j : PartnerBodyIndex d D => j.1) e)
    rw [lp.single_apply_ne _ _ _ hne]

private theorem partnerResidual_strict {c τ : ℝ} (hc : c ∈ Ico 0 1) (hτ : τ ∈ Ioc 0 1) :
    partnerResidual c τ < 1 := by
  have hsq := partnerResidual_sq c ⟨hτ.1.le, hτ.2⟩
  have hc' : c^2 < 1 := by nlinarith [mul_pos (sub_pos.mpr hc.2) (show 0 < 1+c by linarith [hc.1])]
  have hτ' : 0 < τ * (1-c^2) := mul_pos hτ.1 (sub_pos.mpr hc')
  apply (sq_lt_sq₀ (Real.sqrt_nonneg _) zero_le_one).mp
  change partnerResidual c τ ^ 2 < 1 ^ 2
  rw [hsq]
  nlinarith only [hτ']

/-- Positive transmission preserves the same observable strict loss axis of
the coherent vacuum return, including the unthinned case `τ = 1`. -/
theorem partnerReturnMatrix_geometric (R : PartnerWalk.Return d) (m : ℕ) {τ : ℝ}
    (hτ : τ ∈ Ioc 0 1) {i : Fin (dimension d m)} (hi : R.survival m i < 1)
    (hobs : observesEigenvectors ((R.basis m)ᴴ * ((R.basis m)ᴴ)ᵀ) i) :
    ∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ᶠ n : ℕ in atTop,
      ‖(Matrix.of (R.entry m τ)) ^ n‖ ≤ ρ ^ n := by
  let a (j : Fin (dimension d m)) := Real.sqrt (1 - τ + τ * R.survival m j)
  have hB : (R.basis m)ᴴ ∈ Matrix.unitaryGroup (Fin (dimension d m)) ℂ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem (Matrix.mem_unitaryGroup_iff'.mpr (R.unitary m))
  have h0 (j : Fin (dimension d m)) : 0 ≤ a j := Real.sqrt_nonneg _
  have h1 (j : Fin (dimension d m)) : a j ≤ 1 := by
    have hle : 1 - τ + τ * R.survival m j ≤ 1 := by
      nlinarith only [mul_nonneg hτ.1.le (sub_nonneg.mpr (R.bounds m j).2)]
    calc
      a j ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hle
      _ = 1 := Real.sqrt_one
  have ha : a i < 1 := by
    have hh : a i = partnerResidual (Real.sqrt (R.survival m i)) τ := by
      dsimp [a, partnerResidual]
      rw [Real.sq_sqrt (R.bounds m i).1]
    rw [hh]
    exact partnerResidual_strict ⟨Real.sqrt_nonneg _, by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (R.bounds m i).1 hi⟩ hτ
  have he : Matrix.of (R.entry m τ) = contactZeroBlock a (R.basis m)ᴴ := by
    ext j k
    simp only [PartnerWalk.Return.entry, contactZeroBlock, Matrix.of_apply]
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.conjTranspose_apply, Complex.star_def, a]
  rw [he]
  exact contactZeroBlock_power_decay a (R.basis m)ᴴ hB h0 h1 ha hobs

open scoped Kronecker

/-- Repeat a row matrix on each legal partner label, without mixing labels. -/
def partnerLabelReturn (m : ℕ) (A : Matrix (Fin (dimension d m)) (Fin (dimension d m)) ℂ) :
    Matrix (PartnerLevelRows d D m) (PartnerLevelRows d D m) ℂ :=
  A ⊗ₖ 1

@[simp] theorem partnerLabelReturn_apply (m : ℕ)
    (A : Matrix (Fin (dimension d m)) (Fin (dimension d m)) ℂ)
    (i j : PartnerLevelRows d D m) :
    partnerLabelReturn d D m A i j = if i.2 = j.2 then A i.1 j.1 else 0 := by
  change A i.1 j.1 * (1 : Matrix _ _ ℂ) i.2 j.2 = if i.2 = j.2 then A i.1 j.1 else 0
  by_cases h : i.2 = j.2 <;> simp [Matrix.one_apply, h]

private theorem partnerLabelReturn_pow (m : ℕ)
    (A : Matrix (Fin (dimension d m)) (Fin (dimension d m)) ℂ) (n : ℕ) :
    partnerLabelReturn d D m A ^ n = partnerLabelReturn d D m (A^n) := by
  induction n with
  | zero => simp [partnerLabelReturn]
  | succ n ih => rw [pow_succ', ih, partnerLabelReturn, partnerLabelReturn,
      ← Matrix.mul_kronecker_mul, mul_one, pow_succ']; rfl

private theorem matrix_norm_le_entries {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    ‖A‖ ≤ ∑ i, ∑ j, ‖A i j‖ := by
  have hsingle (i j : ι) (z : ℂ) : ‖Matrix.single i j z‖ ≤ ‖z‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    have he : Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.single i j z) v =
        PiLp.single 2 i (z * v.ofLp j) := by
      apply WithLp.ofLp_injective
      simp only [Matrix.ofLp_toEuclideanCLM, Matrix.single_mulVec_eq, PiLp.ofLp_single]
      ext k
      by_cases hk : k = i <;> simp [hk]
    rw [he, PiLp.norm_single, norm_mul]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ _) (norm_nonneg _)
  calc
    _ = ‖∑ i, ∑ j, Matrix.single i j (A i j)‖ := congrArg norm (Matrix.matrix_eq_sum_single A)
    _ ≤ _ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hsingle i j (A i j)))

/-- The finite legal-label replication preserves convergence of the
vacuum powers, without any positivity requirement on the label count. -/
theorem partnerLabelReturn_power_decay (m : ℕ)
    (A : Matrix (Fin (dimension d m)) (Fin (dimension d m)) ℂ)
    (hA : Tendsto (fun n : ℕ => ‖A^n‖) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ‖partnerLabelReturn d D m A ^ n‖) atTop (𝓝 0) := by
  let N := (Fintype.card (PartnerLevelRows d D m) : ℝ)^2
  refine squeeze_zero (fun _ => norm_nonneg _) (g := fun n => N * ‖A^n‖) ?_
    (by simpa only [mul_zero] using hA.const_mul N)
  intro n
  rw [partnerLabelReturn_pow]
  calc
    _ ≤ ∑ i : PartnerLevelRows d D m, ∑ j : PartnerLevelRows d D m,
          ‖partnerLabelReturn d D m (A^n) i j‖ := matrix_norm_le_entries _
    _ ≤ ∑ _i : PartnerLevelRows d D m, ∑ _j : PartnerLevelRows d D m, ‖A^n‖ := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [partnerLabelReturn_apply]
      split
      · exact norm_matrix_entry _ _ _
      · simp
    _ = _ := by simp only [N, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- At a crossing level, the same coherent vacuum return with positive
transmission drains on the actual augmented legal rows. -/
theorem partnerTransmittedReturn_power_decay (R : PartnerWalk.Return d) (m : ℕ) {τ : ℝ}
    (hτ : τ ∈ Ioc 0 1) {i : Fin (dimension d m)} (hi : R.survival m i < 1)
    (hobs : observesEigenvectors ((R.basis m)ᴴ * ((R.basis m)ᴴ)ᵀ) i) :
    Tendsto (fun n : ℕ => ‖partnerLabelReturn d D m (Matrix.of (R.entry m τ)) ^ n‖) atTop (𝓝 0) := by
  obtain ⟨ρ, hρ, hb⟩ := partnerReturnMatrix_geometric d R m hτ hi hobs
  exact partnerLabelReturn_power_decay d D m _
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hb
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1.le hρ.2))

section Physical

variable (H : Harmonics) (hs : 0 < spacing s)

/-- A slot restriction simultaneously on all legal augmented body rows. -/
def partnerSlotSupport (p : ℤ → Prop) : Submodule ℂ (AugmentedBody x d D).E where
  carrier := {v | ∀ i, v i ∈ visitSlotSpace x H d p}
  zero_mem' := fun _ => Submodule.zero_mem _
  add_mem' := fun hv hw i => Submodule.add_mem _ (hv i) (hw i)
  smul_mem' := fun a _ hv i => Submodule.smul_mem _ a (hv i)

private theorem partnerSlotSupport_mono {p q : ℤ → Prop} (h : ∀ n, p n → q n) :
    partnerSlotSupport x d D H p ≤ partnerSlotSupport x d D H q :=
  fun _ hv i => visitSlotSpace_mono x H d h (hv i)

/-- The augmented step uses the same centered field translation as the
ordinary physical walk, acting on every body coordinate. -/
def partnerExitStep (C : Unitary (AugmentedBody x d D) (AugmentedBody x d D)) :
    Unitary (AugmentedBody x d D) (AugmentedBody x d D) :=
  C.trans (partnerBodyFree x d D (visitFree d x))

variable (C : Unitary (AugmentedBody x d D) (AugmentedBody x d D))

/-- The support and passage statements needed from the actual contact. The
matrix is the literal vacuum return on each legal body row, before the common
free shift. All passage conditions refer to vectors strictly past slot zero. -/
structure PartnerExitPropagation where
  support : ∀ t : ℤ, t ≤ 0 → ∀ v ∈ partnerSlotSupport x d D H (t ≤ ·),
    C v ∈ partnerSlotSupport x d D H (t ≤ ·)
  empty : ∀ w ∈ visitSlotSpace x H d (· ≠ 0),
    C (partnerEmpty x d D w) = partnerEmpty x d D w
  lower : ∀ l m : ℕ, l < m → ∀ v ∈ partnerSlotSupport x d D H (1 ≤ ·),
    partnerLevelProjection x d D m (C (partnerLevelProjection x d D l v)) = 0
  matrix : ∀ m : ℕ, Matrix (PartnerLevelRows d D m) (PartnerLevelRows d D m) ℂ
  same : ∀ m > 0, ∀ v ∈ partnerSlotSupport x d D H (1 ≤ ·),
    partnerLevelProjection x d D m (C (partnerLevelProjection x d D m v)) =
      partnerLevelMatrix x d D m (matrix m) (partnerLevelProjection x d D m v)

variable (A : PartnerExitPropagation x d D H C)

include hs A in
private theorem partnerExitStep_support (t : ℤ) {v : (AugmentedBody x d D).E}
    (hv : v ∈ partnerSlotSupport x d D H (t ≤ ·)) :
    partnerExitStep x d D C v ∈ partnerSlotSupport x d D H (min t 0 + 1 ≤ ·) := by
  have hv' := partnerSlotSupport_mono x d D H (fun _ h => (min_le_left t 0).trans h) hv
  have hc := A.support (min t 0) (min_le_right _ _) v hv'
  intro i
  change visitFree d x ((C v) i) ∈ _
  exact visitSlotSpace_mono x H d (fun n h => by change min t 0 ≤ n-1 at h; omega)
    (visitSlotSpace_shift x H d hs _ (hc i))

include hs A in
private theorem partnerExitStep_iterate_support (t : ℤ) (k : ℕ) {v : (AugmentedBody x d D).E}
    (hv : v ∈ partnerSlotSupport x d D H (t ≤ ·)) :
    (partnerExitStep x d D C)^[k] v ∈ partnerSlotSupport x d D H (min (t+k) 1 ≤ ·) := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero_apply, Nat.cast_zero, add_zero]
    exact partnerSlotSupport_mono x d D H (fun _ h => (min_le_left t 1).trans h) hv
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hnext := partnerExitStep_support x d D H hs C A (min (t+(k : ℤ)) 1) ih
    have he : min (min (t + (k : ℤ)) 1) 0 + 1 = min (t + ((k+1 : ℕ) : ℤ)) 1 := by
      push_cast
      omega
    rwa [he] at hnext

private def partnerFiniteInputs : Submodule ℂ (AugmentedBody x d D).E :=
  ⨆ N : ℕ, partnerSlotSupport x d D H (finiteWindow N)

private theorem partnerFiniteInputs_mem (v : (AugmentedBody x d D).E) :
    v ∈ partnerFiniteInputs x d D H ↔
      ∃ N : ℕ, v ∈ partnerSlotSupport x d D H (finiteWindow N) := by
  apply Submodule.mem_iSup_of_directed
  apply Monotone.directed_le
  intro M N h
  apply partnerSlotSupport_mono
  intro n hn
  have hc : (M : ℤ) ≤ N := by exact_mod_cast h
  exact ⟨by linarith [hn.1], by linarith [hn.2]⟩

include hs in
private theorem partnerFiniteInputs_dense : Dense (partnerFiniteInputs x d D H : Set (AugmentedBody x d D).E) := by
  apply Dense.of_closure
  apply (partnerBody_dense x d D).mono
  change _ ≤ (partnerFiniteInputs x d D H).topologicalClosure
  apply Submodule.span_le.mpr
  rintro y hy
  obtain ⟨m, hm⟩ := mem_iUnion.mp hy
  obtain ⟨j, hj⟩ := mem_iUnion.mp hm
  obtain ⟨a, v, rfl⟩ := mem_iUnion.mp hj
  by_cases ha : PartnerWalk.legal s m a
  · rw [partnerBody, dite_eq_left ha]
    let B := partnerBodyColumn x d D ⟨m,j,⟨a,ha⟩⟩
    apply closure_minimal (s := (visitFiniteFock x H d : Set x.H.E))
      (t := B ⁻¹' (partnerFiniteInputs x d D H).topologicalClosure)
      _ ((Submodule.isClosed_topologicalClosure _).preimage B.continuous)
      (visitFiniteFock_dense x H d hs v)
    intro w hw
    obtain ⟨N, hN⟩ := (visitFiniteFock_mem x H d w).mp hw
    apply Submodule.le_topologicalClosure _
    apply (partnerFiniteInputs_mem x d D H _).mpr
    refine ⟨N, fun i => ?_⟩
    change lp.single (E := fun _ : PartnerBodyIndex d D => x.H.E) 2 ⟨m,j,⟨a,ha⟩⟩ w i ∈ _
    by_cases hi : i = ⟨m,j,⟨a,ha⟩⟩
    · rw [hi, lp.single_apply_self]
      exact hN
    · rw [lp.single_apply_ne _ _ _ hi]
      exact Submodule.zero_mem _
  · rw [partnerBody_invalid x d D m j a ha, _root_.zero_apply]
    exact Submodule.zero_mem _

include hs A in
private theorem partnerAfterIncidence (v : (AugmentedBody x d D).E)
    (hv : v ∈ partnerFiniteInputs x d D H) :
    ∀ᶠ n : ℕ in atTop, (partnerExitStep x d D C)^[n] v ∈ partnerSlotSupport x d D H (1 ≤ ·) := by
  obtain ⟨N, hN⟩ := (partnerFiniteInputs_mem x d D H v).mp hv
  refine eventually_atTop.mpr ⟨N+1, fun n hn => ?_⟩
  have h := partnerExitStep_iterate_support x d D H hs C A (-(N : ℤ)) n
    (partnerSlotSupport_mono x d D H (fun _ h => h.1) hN)
  apply partnerSlotSupport_mono x d D H _ h
  intro slot hslot
  omega

include A in
private theorem partnerEmpty_step {w : x.H.E} (hw : w ∈ visitSlotSpace x H d (1 ≤ ·)) :
    partnerExitStep x d D C (partnerEmpty x d D w) =
      partnerEmpty x d D (visitFree d x w) := by
  change partnerBodyFree x d D (visitFree d x) (C (partnerEmpty x d D w)) = _
  rw [A.empty w (visitSlotSpace_mono x H d (fun _ _ => by omega) hw)]
  have he := partnerBody_ground x d D (Fin.mk 0 (by simp [visit_dimension_zero]))
  have hh := partnerBodyFree_column x d D (visitFree d x) 0
    (Fin.mk 0 (by simp [visit_dimension_zero])) none w
  simpa only [he, LinearIsometry.coe_toContinuousLinearMap] using hh

include hs A in
private theorem partnerEmpty_iterate {w : x.H.E} (hw : w ∈ visitSlotSpace x H d (1 ≤ ·)) (k : ℕ) :
    (partnerExitStep x d D C)^[k] (partnerEmpty x d D w) =
      partnerEmpty x d D ((visitFree d x)^[k] w) := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply (partnerExitStep x d D C),
      partnerEmpty_step x d D H C A hw, ih (visitFree_positive x H d hs hw),
      Function.iterate_succ_apply (visitFree d x)]

include hs A in
private theorem partnerOutgoing_free (w : x.H.E) (hw : w ∈ visitFiniteFock x H d) :
    ∃ n : ℕ, ∀ k : ℕ, (partnerExitStep x d D C)^[k] (partnerEmpty x d D ((visitFree d x)^[n] w)) =
      partnerEmpty x d D ((visitFree d x)^[k+n] w) := by
  obtain ⟨N, hN⟩ := (visitFiniteFock_mem x H d w).mp hw
  refine ⟨N+1, fun k => ?_⟩
  rw [Function.iterate_add_apply (visitFree d x) k (N+1)]
  apply partnerEmpty_iterate x d D H hs C A _ k
  apply visitSlotSpace_mono x H d _ (visitFree_iterate_support x H d hs (-(N : ℤ)) (N+1)
    (visitSlotSpace_mono x H d (fun _ h => h.1) hN))
  intro a ha
  omega

end Physical

private abbrev partnerCopiedShift : Op (AugmentedBody x d D) :=
  unitaryOp (partnerBodyFree x d D (visitFree d x))

private theorem partnerLevelMatrix_mul (m : ℕ)
    (A B : Matrix (PartnerLevelRows d D m) (PartnerLevelRows d D m) ℂ) :
    partnerLevelMatrix x d D m A * partnerLevelMatrix x d D m B =
      partnerLevelMatrix x d D m (A*B) := by
  apply ContinuousLinearMap.ext
  intro v
  apply lp.ext
  funext i
  change partnerLevelMatrix x d D m A (partnerLevelMatrix x d D m B v) i =
    partnerLevelMatrix x d D m (A*B) v i
  rcases i with ⟨j,i⟩
  by_cases h : j = m
  · subst j
    rw [partnerLevelMatrix_same, partnerLevelMatrix_same]
    calc
      _ = ∑ j : PartnerLevelRows d D m, ∑ k : PartnerLevelRows d D m,
          (A i j * B j k) • v ⟨m,k⟩ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [partnerLevelMatrix_same, Finset.smul_sum]
        simp only [smul_smul]
      _ = ∑ k : PartnerLevelRows d D m, ∑ j : PartnerLevelRows d D m,
          (A i j * B j k) • v ⟨m,k⟩ := Finset.sum_comm
      _ = _ := by simp only [Matrix.mul_apply, Finset.sum_smul]
  · rw [partnerLevelMatrix_other x d D m A _ _ h,
      partnerLevelMatrix_other x d D m (A*B) _ _ h]

private theorem partnerLevelMatrix_shift (m : ℕ)
    (A : Matrix (PartnerLevelRows d D m) (PartnerLevelRows d D m) ℂ) :
    Commute (partnerLevelMatrix x d D m A) (partnerCopiedShift x d D) := by
  change _ = _
  apply ContinuousLinearMap.ext
  intro v
  apply lp.ext
  funext i
  change partnerLevelMatrix x d D m A (partnerBodyFree x d D (visitFree d x) v) i =
    visitFree d x (partnerLevelMatrix x d D m A v i)
  rcases i with ⟨j,i⟩
  by_cases h : j = m
  · subst j
    rw [partnerLevelMatrix_same, partnerLevelMatrix_same, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_smul]
    rfl
  · rw [partnerLevelMatrix_other x d D m A _ _ h, partnerLevelMatrix_other x d D m A _ _ h, map_zero]

private theorem partnerLevelMatrix_norm (m : ℕ)
    (A : Matrix (PartnerLevelRows d D m) (PartnerLevelRows d D m) ℂ) :
    ‖partnerLevelMatrix x d D m A‖ ≤ (Fintype.card (PartnerLevelRows d D m) : ℝ)^2 * ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [partnerLevelMatrix_sum]
  calc
    _ ≤ ∑ i : PartnerLevelRows d D m, ∑ j : PartnerLevelRows d D m, ‖A i j‖ * ‖v ⟨m,j⟩‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [(partnerBodyColumn x d D ⟨m,i⟩).norm_map]
      exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => norm_smul _ _)
    _ ≤ ∑ _i : PartnerLevelRows d D m, ∑ _j : PartnerLevelRows d D m, ‖A‖ * ‖v‖ := by
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul (norm_matrix_entry A i j) (lp.norm_apply_le_norm (by norm_num) v ⟨m,j⟩)
          (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

private theorem partnerLevelMatrix_power_decay (m : ℕ)
    (A : Matrix (PartnerLevelRows d D m) (PartnerLevelRows d D m) ℂ)
    (hA : Tendsto (fun n : ℕ => ‖A^n‖) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ‖(partnerCopiedShift x d D * partnerLevelMatrix x d D m A)^n‖)
      atTop (𝓝 0) := by
  let N := (Fintype.card (PartnerLevelRows d D m) : ℝ)^2
  have hp (n : ℕ) : partnerLevelMatrix x d D m A ^ (n+1) = partnerLevelMatrix x d D m (A^(n+1)) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ' A, ih, partnerLevelMatrix_mul]
  refine squeeze_zero' (g := fun n => N * ‖A^n‖) (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [(partnerLevelMatrix_shift x d D m A).symm.mul_pow, hp]
    apply ContinuousLinearMap.opNorm_le_bound _ (by dsimp [N]; positivity)
    intro v
    rw [mul_apply_eq_comp, unitaryOp_pow_apply, iterate_unitary_norm]
    exact ((partnerLevelMatrix x d D m (A^(k+1))).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (partnerLevelMatrix_norm x d D m _) (norm_nonneg _))
  · simpa only [mul_zero] using hA.const_mul N

section Drain

variable (H : Harmonics) (hs : 0 < spacing s)
variable (C : Unitary (AugmentedBody x d D) (AugmentedBody x d D))
variable (A : PartnerExitPropagation x d D H C)

private theorem partnerProjection_step (m : ℕ) (v : (AugmentedBody x d D).E) :
    partnerLevelProjection x d D m (partnerExitStep x d D C v) =
      partnerCopiedShift x d D (partnerLevelProjection x d D m (C v)) := by
  exact DFunLike.congr_fun (partnerLevelMatrix_shift x d D m 1).eq (C v)

include A in
private theorem partnerStep_bounded (M : ℕ) (v : (AugmentedBody x d D).E)
    (hv : v ∈ partnerSlotSupport x d D H (1 ≤ ·))
    (hM : ∀ i : PartnerBodyIndex d D, M < i.1 → v i = 0) :
    ∀ i : PartnerBodyIndex d D, M < i.1 → partnerExitStep x d D C v i = 0 := by
  intro i hi
  have hz : partnerLevelProjection x d D i.1 (C v) = 0 := by
    rw [← partnerSum_levels x d D M v hM, map_sum C, map_sum]
    exact Finset.sum_eq_zero fun l hl => A.lower l i.1
      ((Nat.le_of_lt_succ (Finset.mem_range.mp hl)).trans_lt hi) v hv
  have he := partnerProjection_step x d D C i.1 v
  rw [hz, map_zero] at he
  have he' := congrArg (fun u : (AugmentedBody x d D).E => u i) he
  rw [partnerLevelProjection_apply, ite_eq_left rfl] at he'
  exact he'

include hs in
private theorem partnerDrain_bounded
    (hA : ∀ m > 0, Tendsto (fun n : ℕ => ‖A.matrix m ^ n‖) atTop (𝓝 0))
    (v : (AugmentedBody x d D).E) (hv : v ∈ partnerSlotSupport x d D H (1 ≤ ·))
    (M : ℕ) (hM : ∀ i : PartnerBodyIndex d D, M < i.1 → v i = 0) :
    Tendsto (fun n : ℕ => ‖liveResidual (partnerEmpty x d D) ((partnerExitStep x d D C)^[n] v)‖)
      atTop (𝓝 0) := by
  let U := partnerExitStep x d D C
  let w (n : ℕ) := U^[n] v
  let b (n m : ℕ) := partnerLevelProjection x d D m (w n)
  let feed (n m : ℕ) := ∑ l ∈ Finset.Ioc m M, partnerLevelProjection x d D m (U (b n l))
  let L (m : ℕ) := partnerCopiedShift x d D * partnerLevelMatrix x d D m (A.matrix m)
  have hinc (n : ℕ) : w n ∈ partnerSlotSupport x d D H (1 ≤ ·) := by
    induction n with
    | zero => exact hv
    | succ n ih =>
      change U^[n+1] v ∈ _
      rw [Function.iterate_succ_apply']
      simpa only [min_eq_right (by decide : (0 : ℤ) ≤ 1), zero_add] using
        partnerExitStep_support x d D H hs C A 1 ih
  have hlevels (n : ℕ) : ∀ i : PartnerBodyIndex d D, M < i.1 → w n i = 0 := by
    induction n with
    | zero => exact hM
    | succ n ih =>
      change ∀ i : PartnerBodyIndex d D, M < i.1 → U^[n+1] v i = 0
      simp only [Function.iterate_succ_apply']
      exact partnerStep_bounded x d D H C A M (w n) (hinc n) ih
  have hbNorm (n m : ℕ) : ‖b n m‖ ≤ ‖v‖ :=
    (partnerLevelProjection_contract x d D m (w n)).trans_eq (iterate_unitary_norm U n v)
  have hfeed (n m : ℕ) : ‖feed n m‖ ≤ ∑ l ∈ Finset.Ioc m M, ‖b n l‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    exact (partnerLevelProjection_contract x d D m (U (b n l))).trans_eq (U.norm_map _)
  have hstep (n m : ℕ) (hm : 0 < m) (hmM : m ≤ M) : b (n+1) m = L m (b n m) + feed n m := by
    change partnerLevelProjection x d D m (U^[n+1] v) = _
    rw [Function.iterate_succ_apply']
    have hsum : partnerLevelProjection x d D m (U (w n)) =
        ∑ l ∈ Finset.range (M+1), partnerLevelProjection x d D m (U (b n l)) := by
      dsimp only [b]
      rw [← map_sum, ← map_sum U, partnerSum_levels x d D M (w n) (hlevels n)]
    rw [hsum, finite_level_split hmM _ (fun l hl => by
      rw [partnerProjection_step, A.lower l m hl (w n) (hinc n), map_zero])]
    rw [partnerProjection_step, A.same m hm (w n) (hinc n)]
    rfl
  have hdecay := visitDrain_positive M L
    (fun m hm _ => partnerLevelMatrix_power_decay x d D m _ (hA m hm))
    b feed ‖v‖ hbNorm hstep (fun n m _ _ => hfeed n m)
  have hsum : Tendsto (fun n => ∑ l ∈ Finset.Ioc 0 M, b n l) atTop (𝓝 0) := by
    have h (l : ℕ) (hl : l ∈ Finset.Ioc 0 M) := hdecay l (Finset.mem_Ioc.mp hl).1 (Finset.mem_Ioc.mp hl).2
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.Ioc 0 M) h
  have he (n : ℕ) : liveResidual (partnerEmpty x d D) (w n) = ∑ l ∈ Finset.Ioc 0 M, b n l := by
    change w n - projector (partnerEmpty x d D) (w n) = _
    rw [← partnerLevelProjection_ground x d D, sub_eq_iff_eq_add]
    have hadd := finite_level_split (Nat.zero_le M) (b n) (fun _ hl => (Nat.not_lt_zero _ hl).elim)
    rw [partnerSum_levels x d D M (w n) (hlevels n), add_comm] at hadd
    exact hadd
  change Tendsto (fun n : ℕ => ‖liveResidual (partnerEmpty x d D) (w n)‖) atTop (𝓝 0)
  simpa only [he, norm_zero] using hsum.norm

end Drain

section Outgoing

variable (H : Harmonics) (hs : 0 < spacing s)
variable (C : Unitary (AugmentedBody x d D) (AugmentedBody x d D))
variable (A : PartnerExitPropagation x d D H C)

private theorem partnerPast_finiteBody_dense (v : (AugmentedBody x d D).E)
    (hv : v ∈ partnerSlotSupport x d D H (1 ≤ ·)) :
    v ∈ closure {w | w ∈ partnerSlotSupport x d D H (1 ≤ ·) ∧
      ∃ M : ℕ, ∀ i : PartnerBodyIndex d D, M < i.1 → w i = 0} := by
  apply mem_closure_of_tendsto (lp.hasSum_single ENNReal.ofNat_ne_top v)
  apply Eventually.of_forall
  intro I
  constructor
  · apply Submodule.sum_mem
    intro j _ i
    change lp.single (E := fun _ : PartnerBodyIndex d D => x.H.E) 2 j (v j) i ∈ visitSlotSpace x H d (1 ≤ ·)
    by_cases hi : i = j
    · rw [hi, lp.single_apply_self]
      exact hv j
    · rw [lp.single_apply_ne _ _ _ hi]
      exact Submodule.zero_mem _
  · refine ⟨I.sup fun i : PartnerBodyIndex d D => i.1, fun i hi => ?_⟩
    change (∑ j ∈ I, lp.single (E := fun _ : PartnerBodyIndex d D => x.H.E) 2 j (v j)) i = 0
    rw [lp.coeFn_sum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun j hj => lp.single_apply_ne _ _ _ (by
      intro he
      subst j
      exact (not_lt_of_ge (Finset.le_sup (f := fun j : PartnerBodyIndex d D => j.1) hj)) hi)

include hs in
private theorem partnerFiniteInputs_escape
    (hA : ∀ m > 0, Tendsto (fun n : ℕ => ‖A.matrix m ^ n‖) atTop (𝓝 0))
    (v : (AugmentedBody x d D).E) (hv : v ∈ partnerFiniteInputs x d D H) :
    Tendsto (fun n : ℕ => ‖liveResidual (partnerEmpty x d D) ((partnerExitStep x d D C)^[n] v)‖)
      atTop (𝓝 0) := by
  let U := partnerExitStep x d D C
  let E := partnerEmpty x d D
  let R : Op (AugmentedBody x d D) := 1 - projector E
  obtain ⟨N, hN⟩ := eventually_atTop.mp (partnerAfterIncidence x d D H hs C A v hv)
  let a := U^[N] v
  have ha : a ∈ partnerSlotSupport x d D H (1 ≤ ·) := hN N le_rfl
  change Tendsto (fun n : ℕ => ‖R (U^[n] v)‖) atTop (𝓝 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨w, hw, hd⟩ := Metric.mem_closure_iff.mp (partnerPast_finiteBody_dense x d D H a ha)
    (ε / (2 * (1 + ‖R‖))) (div_pos hε (by positivity))
  have hd' : ‖R‖ * ‖a-w‖ < ε / 2 := by
    have h := (lt_div_iff₀ (by positivity : 0 < 2 * (1+‖R‖))).mp hd
    rw [dist_eq_norm] at h
    nlinarith only [h, norm_nonneg (a-w)]
  obtain ⟨M, hM⟩ := hw.2
  have hlim : Tendsto (fun n : ℕ => ‖R (U^[n] w)‖) atTop (𝓝 0) :=
    partnerDrain_bounded x d D H hs C A hA w hw.1 M hM
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hlim (ε/2) (by linarith)
  refine ⟨J+N, fun n hn => ?_⟩
  have he : U^[n] v = U^[n-N] a := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
  have hb : ‖R (U^[n-N] w)‖ < ε/2 := by
    simpa only [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hJ (n-N) (by omega)
  have hc : ‖R (U^[n-N] a) - R (U^[n-N] w)‖ ≤ ‖R‖ * ‖a-w‖ := by
    rw [← unitaryOp_pow_apply U (n-N) a, ← unitaryOp_pow_apply U (n-N) w,
      ← map_sub, ← map_sub, unitaryOp_pow_apply]
    exact (R.le_opNorm _).trans_eq (congrArg (‖R‖ * ·) (iterate_unitary_norm U _ _))
  rw [he, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact (norm_le_insert' (R (U^[n-N] a)) (R (U^[n-N] w))).trans_lt (by linarith only [hd', hb, hc])

include hs in
/-- Strong outgoing unitary on the entire augmented body sum. Density and
exact recovery of the emitted field follow from the finite-slot shift. -/
theorem partnerExit_exists
    (hA : ∀ m > 0, Tendsto (fun n : ℕ => ‖A.matrix m ^ n‖) atTop (𝓝 0)) :
    ∃ out : Unitary (AugmentedBody x d D) x.H, ∀ v,
      Tendsto (fun n : ℕ =>
        visitExitAt (partnerExitStep x d D C) (visitFree d x) (partnerEmpty x d D) n v)
        atTop (𝓝 (out v)) := by
  apply visitExit_exists _ _ _ (partnerFiniteInputs x d D H) (partnerFiniteInputs_dense x d D H hs)
    (visitFiniteFock x H d) (visitFiniteFock_dense x H d hs)
    (partnerFiniteInputs_escape x d D H hs C A hA)
  · intro v hv
    filter_upwards [partnerAfterIncidence x d D H hs C A v hv] with n hn
    intro k
    apply partnerEmpty_iterate x d D H hs C A _ k
    rw [partnerEmpty_recovers]
    exact hn _
  · exact partnerOutgoing_free x d D H hs C A

end Outgoing

section Pair

variable {H : Harmonics} {F : Barrier} {g : Gates F d} (Y : Walk x H g)

/-- A crossing source has strictly positive partner transmission. The
minimum is attained on an occupied word, all of whose bins are strictly
positive by the physical port-band lower bound. -/
theorem partnerExit_transmission_pos (P : PartnerPorts.Data x H F d D) {m : ℕ}
    (hm : PartnerPorts.crosses s m) : 0 < P.transmission m := by
  have hsource : 0 < mass s m := (by unfold threshold r; positivity : 0 < threshold s).trans hm.1
  have hline (l : ℕ) (hl : l ∈ P.lines) : 0 < mass s l := by
    have hc : mass s l ∈ PartnerPorts.portBand d l := by
      change -(1 + d.ε)/2 < (mass s l - mass s l)/(2*Real.pi/period d) ∧
        (mass s l - mass s l)/(2*Real.pi/period d) < (1 + d.ε)/2
      rw [sub_self, zero_div]
      constructor <;> linarith [d.allowed.2.2.2.2.2.1.1]
    have hscale : 0 < PartnerPorts.bandScale s / P.C := by
      unfold PartnerPorts.bandScale r
      exact div_pos (by positivity) (zero_lt_one.trans P.large)
    exact hscale.trans_le (P.bands l hl hc).1
  obtain ⟨ν, hν, he⟩ := (P.minimum m).1
  rw [← he]
  unfold allTrigger Finsupp.prod
  exact Finset.prod_pos fun b hb =>
    pow_pos (QG.Scalar.Barriers.transmission_bounds F b.1.high
      (mul_pos hsource (hline b.2 (P.usedLines ν hν b hb)))).1 _

/-- At the actual crossing level, the observed strict loss axis supplies
both the comparison and physical augmented vacuum-power decay. -/
theorem partnerExit_crossing_decay (P : PartnerPorts.Data x H F d D) (R : PartnerWalk.Return d)
    {m : ℕ} (hm : PartnerPorts.crosses s m) {i : Fin (dimension d m)}
    (hi : R.survival m i < 1)
    (hobs : observesEigenvectors ((R.basis m)ᴴ * ((R.basis m)ᴴ)ᵀ) i) :
    Tendsto (fun n : ℕ => ‖partnerLabelReturn d D m (Matrix.of (R.entry m 1)) ^ n‖) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ =>
      ‖partnerLabelReturn d D m (Matrix.of (R.entry m (P.transmission m))) ^ n‖) atTop (𝓝 0) :=
  ⟨partnerTransmittedReturn_power_decay d D R m ⟨zero_lt_one, le_rfl⟩ hi hobs,
    partnerTransmittedReturn_power_decay d D R m
      ⟨partnerExit_transmission_pos x d D P hm, (P.transmissionBounds m hm).2⟩ hi hobs⟩

/-- Reduce every augmented vacuum-power premise to the ordinary block
decay away from a crossing and the same observed loss axis at a crossing.
For comparison use `τ = 1` and for the physical contact use the installed
partner transmission. -/
theorem partnerExit_decay_of_rows {C : Unitary (AugmentedBody x d D) (AugmentedBody x d D)}
    (A : PartnerExitPropagation x d D H C) (R : PartnerWalk.Return d) (τ : ℕ → ℝ)
    (ordinary : ∀ m : ℕ, Matrix (Fin (dimension d m)) (Fin (dimension d m)) ℂ)
    (hτ : ∀ m, PartnerPorts.crosses s m → τ m ∈ Ioc 0 1)
    (hcross : ∀ m, PartnerPorts.crosses s m →
      A.matrix m = partnerLabelReturn d D m (Matrix.of (R.entry m (τ m))))
    (hobs : ∀ m, PartnerPorts.crosses s m → ∃ i : Fin (dimension d m),
      R.survival m i < 1 ∧ observesEigenvectors ((R.basis m)ᴴ * ((R.basis m)ᴴ)ᵀ) i)
    (hother : ∀ m > 0, ¬PartnerPorts.crosses s m →
      A.matrix m = partnerLabelReturn d D m (ordinary m))
    (hordinary : ∀ m > 0, ¬PartnerPorts.crosses s m →
      Tendsto (fun n : ℕ => ‖ordinary m ^ n‖) atTop (𝓝 0)) :
    ∀ m > 0, Tendsto (fun n : ℕ => ‖A.matrix m ^ n‖) atTop (𝓝 0) := by
  intro m hm
  by_cases hc : PartnerPorts.crosses s m
  · obtain ⟨i, hi, ho⟩ := hobs m hc
    simp only [hcross m hc]
    exact partnerTransmittedReturn_power_decay d D R m (hτ m hc) hi ho
  · simp only [hother m hm hc]
    exact partnerLabelReturn_power_decay d D m _ (hordinary m hm hc)

/-- The free step in the supplied ordinary walk is forced by its exact
coherent-vector action, so the augmented construction uses the same unitary. -/
theorem partnerExit_commonShift : visitFree d x = Y.S := by
  let vec := fun f : QG.Boson.ValidAmp => x.F.expVec f
  have hvec : Total vec := by
    rw [totalSpan, QG.Boson.coherent_range]
    exact x.F.total
  exact unitaryOnTotal hvec fun f => (visitFree_expVec d x f f.property).trans (Y.step f f.property).symm

/-- The comparison and physical contact have outgoing operators of the
exact type required by the augmented Walk, with the same centered shift and
the same empty-leg extraction. -/
theorem partnerBothExits (hs : 0 < spacing s)
    (comparison physical : PartnerWalk.Contact Y (partnerBody x d D) energy)
    (A : PartnerExitPropagation x d D H comparison.map)
    (B : PartnerExitPropagation x d D H physical.map)
    (hA : ∀ m > 0, Tendsto (fun n : ℕ => ‖A.matrix m ^ n‖) atTop (𝓝 0))
    (hB : ∀ m > 0, Tendsto (fun n : ℕ => ‖B.matrix m ^ n‖) atTop (𝓝 0)) :
    ∃ out outPhys : Unitary (AugmentedBody x d D) x.H,
      (∀ v, Tendsto (fun n : ℕ =>
        Y.S.symm^[n] ((partnerEmpty x d D).toContinuousLinearMap.adjoint
          ((comparison.map.trans (partnerBodyFree x d D Y.S))^[n] v))) atTop (𝓝 (out v))) ∧
      ∀ v, Tendsto (fun n : ℕ =>
        Y.S.symm^[n] ((partnerEmpty x d D).toContinuousLinearMap.adjoint
          ((physical.map.trans (partnerBodyFree x d D Y.S))^[n] v))) atTop (𝓝 (outPhys v)) := by
  obtain ⟨out, hout⟩ := partnerExit_exists x d D H hs comparison.map A hA
  obtain ⟨outPhys, houtPhys⟩ := partnerExit_exists x d D H hs physical.map B hB
  refine ⟨out, outPhys, ?_, ?_⟩
  · intro v
    have h := hout v
    simp only [partnerExitStep, partnerExit_commonShift x d Y] at h
    exact h.congr' (Eventually.of_forall fun n =>
      visitExitAt_apply (comparison.map.trans (partnerBodyFree x d D Y.S)) Y.S (partnerEmpty x d D) n v)
  · intro v
    have h := houtPhys v
    simp only [partnerExitStep, partnerExit_commonShift x d Y] at h
    exact h.congr' (Eventually.of_forall fun n =>
      visitExitAt_apply (physical.map.trans (partnerBodyFree x d D Y.S)) Y.S (partnerEmpty x d D) n v)

end Pair

end QG.Scalar.Microscopic
