import QG.Scalar.Integration.Calibration.NormalWeylState
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Simultaneous approximation of two normal-state columns by one star algebra. -/

noncomputable section

open Set
open scoped InnerProductSpace ENNReal

namespace QG.Scalar.Measurements.Area

open ScalarModel Recognition
open private total_idleAxes amplify_idleAxis from QG.Scalar.Integration.Calibration.NormalWeylState

variable {H : Hilbert} {ι : Type}

theorem amplify_inner_adjoint (A : Op H) (u v : Idle H ι) :
    ⟪amplify ι A u, v⟫_ℂ = ⟪u, amplify ι A.adjoint v⟫_ℂ := by
  apply (lp.hasSum_inner _ _).unique
  apply (lp.hasSum_inner _ _).congr_fun
  exact fun _ => (A.adjoint_inner_right _ _).symm

/-- An entry of the amplified commutant lies in the original commutant. -/
private theorem amplified_commutation (S : StarSubalgebra ℂ (Op H))
    (P : Idle H ι →L[ℂ] Idle H ι)
    (hP : ∀ A ∈ S, ∀ u, P (amplify ι A u) = amplify ι A (P u))
    (T : Op H) (hT : T ∈ generated (S : Algebra H)) (v : Idle H ι) :
    P (amplify ι T v) = amplify ι T (P v) := by
  let block (i j : ι) : Op H := (idleAxis H j).adjoint.comp (P.comp (idleAxis H i))
  have hBlock (i j : ι) (u : H.E) : block i j u = P (idleAxis H i u) j :=
    idleAxisAdjoint _ _
  have hc (i j : ι) : Commute T (block i j) := by
    apply hT
    have hA (A : Op H) (h : A ∈ S) : Commute (block i j) A := by
      apply ContinuousLinearMap.ext
      intro u
      change block i j (A u) = A (block i j u)
      rw [hBlock, hBlock, ← amplify_idleAxis, hP A h, amplifyApply]
    rintro A (h | ⟨B, hB, rfl⟩)
    · exact hA _ h
    · exact hA _ (S.star_mem' hB)
  have he : P.comp (amplify ι T) = (amplify ι T).comp P := by
    apply onTotal total_idleAxes
    rintro ⟨i, u⟩
    change P (amplify ι T (idleAxis H i u)) = amplify ι T (P (idleAxis H i u))
    rw [amplify_idleAxis]
    apply lp.ext
    funext j
    rw [amplifyApply, ← hBlock, ← hBlock]
    exact DFunLike.congr_fun (hc i j).eq.symm u
  exact DFunLike.congr_fun he v

private def orbit (v : Idle H ι) : Op H →ₗ[ℂ] Idle H ι where
  toFun A := amplify ι A v
  map_add' _ _ := lp.ext (funext fun _ => rfl)
  map_smul' _ _ := lp.ext (funext fun _ => rfl)

/-- Strong approximation on one square-summable family. -/
private theorem amplified_orbit_closure (S : StarSubalgebra ℂ (Op H))
    (v : Idle H ι) (T : Op H) (hT : T ∈ generated (S : Algebra H)) :
    amplify ι T v ∈ (S.toSubmodule.map (orbit v)).topologicalClosure := by
  let R := S.toSubmodule.map (orbit v)
  let K := R.topologicalClosure
  let _ : CompleteSpace K := R.isClosed_topologicalClosure.completeSpace_coe
  let P := K.starProjection
  have hK (A : Op H) (hA : A ∈ S) (w : Idle H ι) (hw : w ∈ K) : amplify ι A w ∈ K := by
    apply (R.isClosed_topologicalClosure.preimage (amplify ι A).continuous).closure_subset_iff.mpr ?_ hw
    rintro _ ⟨B, hB, rfl⟩
    exact R.le_topologicalClosure ⟨A * B, S.mul_mem hA hB, lp.ext (funext fun _ => rfl)⟩
  have hP (A : Op H) (hA : A ∈ S) (w : Idle H ι) :
      P (amplify ι A w) = amplify ι A (P w) := by
    apply K.eq_starProjection_of_mem_of_inner_eq_zero (hK A hA _ (K.starProjection_apply_mem w))
    intro u hu
    change ⟪amplify ι A w - amplify ι A (P w), u⟫_ℂ = 0
    rw [← map_sub, amplify_inner_adjoint]
    exact K.starProjection_inner_eq_zero w _ (hK _ (S.star_mem' hA) u hu)
  have hv : v ∈ K := R.le_topologicalClosure ⟨1, S.one_mem,
    lp.ext (funext fun j => one_apply_eq_self (v j))⟩
  apply K.starProjection_eq_self_iff.mp
  rw [amplified_commutation S P hP T hT, K.starProjection_eq_self_iff.mpr hv]

private def joined (u v : Idle H ℕ) : Idle H (ℕ ⊕ ℕ) :=
  ⟨Sum.elim u v, by
    apply (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact Summable.sum (fun j => ‖Sum.elim u v j‖ ^ 2)
      (idleSquare u).summable (idleSquare v).summable⟩

private theorem joined_inner (u v a b : Idle H ℕ) (A : Op H) :
    ⟪joined u v, amplify (ℕ ⊕ ℕ) A (joined a b)⟫_ℂ =
    ⟪u, amplify ℕ A a⟫_ℂ + ⟪v, amplify ℕ A b⟫_ℂ := by
  apply (lp.hasSum_inner _ _).unique
  exact HasSum.sum (f := fun j => ⟪joined u v j, amplify (ℕ ⊕ ℕ) A (joined a b) j⟫_ℂ)
    (lp.hasSum_inner u (amplify ℕ A a)) (lp.hasSum_inner v (amplify ℕ A b))

abbrev DensityPair (H : Hilbert) := WithLp 2 (Idle H ℕ × Idle H ℕ)

/-- The ordinary column at v and the adjoint column at u. -/
def pairedColumns (v u : Idle H ℕ) : Op H →ₗ[ℝ] DensityPair H where
  toFun A := WithLp.toLp 2 (amplify ℕ A v, amplify ℕ A.adjoint u)
  map_add' A B := by
    apply (WithLp.equiv 2 _).injective
    refine Prod.ext (lp.ext (funext fun _ => rfl)) ?_
    change amplify ℕ (star (A + B)) u = amplify ℕ (star A) u + amplify ℕ (star B) u
    rw [star_add]
    exact lp.ext (funext fun _ => rfl)
  map_smul' r A := by
    apply (WithLp.equiv 2 _).injective
    refine Prod.ext (lp.ext (funext fun _ => rfl)) ?_
    change amplify ℕ (star ((r : ℂ) • A)) u = (r : ℂ) • amplify ℕ (star A) u
    rw [star_smul, show star (r : ℂ) = r from Complex.conj_ofReal _]
    exact lp.ext (funext fun _ => rfl)

set_option maxHeartbeats 650000 in
/-- A single approximant controls both squared columns, even when the
two normal states have infinite rank. -/
theorem pairedColumns_closure (S : StarSubalgebra ℂ (Op H))
    (v u : Idle H ℕ) (T : Op H) (hT : T ∈ generated (S : Algebra H)) :
    pairedColumns v u T ∈ closure ((pairedColumns v u) '' (S : Set (Op H))) := by
  let : InnerProductSpace ℝ (DensityPair H) := InnerProductSpace.complexToReal
  let R := (S.toSubmodule.restrictScalars ℝ).map (pairedColumns v u)
  suffices h : pairedColumns v u T ∈ R.topologicalClosure from h
  apply R.orthogonal_orthogonal_eq_closure.le
  refine (Rᗮ.mem_orthogonal' _).mpr fun z hz => ?_
  let a := joined v z.snd
  let b := joined z.fst u
  have hp (A : Op H) :
      ⟪z, pairedColumns v u A⟫_ℝ = (⟪b, amplify (ℕ ⊕ ℕ) A a⟫_ℂ).re := by
    change (⟪z.fst, amplify ℕ A v⟫_ℂ + ⟪z.snd, amplify ℕ A.adjoint u⟫_ℂ).re = _
    rw [← amplify_inner_adjoint, ← inner_conj_symm (amplify ℕ A z.snd) u, joined_inner]
    simp only [Complex.add_re, Complex.conj_re]
  let g (w : Idle H (ℕ ⊕ ℕ)) := (⟪b, w⟫_ℂ).re
  have hg : Continuous g := Complex.continuous_re.comp (continuous_const.inner continuous_id)
  have hsub : (↑(S.toSubmodule.map (orbit a)) : Set (Idle H (ℕ ⊕ ℕ))) ⊆ g ⁻¹' {0} := by
    rintro _ ⟨A, hA, rfl⟩
    exact (hp A).symm.trans ((R.mem_orthogonal' z).mp hz _ ⟨A, hA, rfl⟩)
  rw [real_inner_comm, hp]
  exact closure_minimal hsub (isClosed_singleton.preimage hg) (amplified_orbit_closure S a T hT)

end QG.Scalar.Measurements.Area
