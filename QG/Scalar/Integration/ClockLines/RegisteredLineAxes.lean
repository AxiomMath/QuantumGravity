import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCellInternal
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingReleaseFibre
import QG.Witness.MatrixEntries
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Tests of the line extension adjoint on the original complementary axes. -/

noncomputable section

open ContinuousLinearMap Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH
open QG.Scalar.Binding.MovingCellInternal (Allowed basis complement split split_pair_apply)
open QG.Scalar.Binding.MovingReleaseFibre (extension extension_onPair)

set_option autoImplicit false

variable {c : Constants} (x : Realized c) (μ : Measure Front.Fine)
    (S : Split x.H x.H x.H) {N : ℕ}

variable (read : (complement N).E →ₗᵢ[ℂ] Lp x.H.E 2 (μ.prod (volume : Measure ℝ)))

local notation "mate" => x.θ.boundary.symmetry.mate

/-- Test the extension adjoint at an allowed axis by pairing against the
original residual and travelling factors on the given label and age measure. -/
theorem lineAxis_test (i : Allowed N) (t : x.H.E) (v : Lp x.H.E 2 (μ.prod (volume : Measure ℝ))) :
    ⟪t, (extension (split x.H N) S read).toContinuousLinearMap.adjoint v i⟫_ℂ =
      ∫ e, ⟪S.pair (read (basis N i) e) t, v e⟫_ℂ ∂(μ.prod (volume : Measure ℝ)) := by
  let V := (extension (split x.H N) S read).toContinuousLinearMap
  let a := (split x.H N).pair t (basis N i)
  have ha : a = lp.single (E := fun _ : Allowed N => x.H.E) 2 i t := by
    apply lp.ext
    funext k
    change (split x.H N).pair t (basis N i) k = lp.single (E := fun _ : Allowed N => x.H.E) 2 i t k
    rw [split_pair_apply, orthonormal_iff_ite.mp (basis N).orthonormal]
    by_cases h : k = i
    · subst k
      rw [ite_eq_left rfl, one_smul, lp.single_apply_self]
    · rw [ite_eq_right h, zero_smul, lp.single_apply_ne _ _ _ h]
  calc
    _ = ⟪a, V.adjoint v⟫_ℂ := by rw [ha, lp.inner_single_left]
    _ = ⟪V a, v⟫_ℂ := V.adjoint_inner_right a v
    _ = _ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [extension_onPair (split x.H N) S read t (basis N i)] with e he
      change V a e = _ at he
      rw [he]

/-- The physical mate acts on each allowed axis of the extension adjoint
when it acts on the complementary read and the input section. -/
theorem lineAxis_mate (read' : (complement N).E →ₗᵢ[ℂ] Lp x.H.E 2 (μ.prod (volume : Measure ℝ)))
    (hpair : ∀ u t, mate (S.pair u t) = S.pair (mate u) (mate t))
    (hread : ∀ i : Allowed N, ∀ᵐ e ∂(μ.prod (volume : Measure ℝ)),
      read' (basis N i) e = mate (read (basis N i) e))
    (v v' : Lp x.H.E 2 (μ.prod (volume : Measure ℝ)))
    (hv : ∀ᵐ e ∂(μ.prod (volume : Measure ℝ)), v' e = mate (v e))
    (i : Allowed N) :
    (extension (split x.H N) S read').toContinuousLinearMap.adjoint v' i =
      mate ((extension (split x.H N) S read).toContinuousLinearMap.adjoint v i) := by
  let V := (extension (split x.H N) S read).toContinuousLinearMap
  apply ext_inner_left ℂ
  intro t
  have ht : mate (mate t) = t := x.θ.boundary.symmetry.involutive t
  calc
    _ = ∫ e, ⟪S.pair (read' (basis N i) e) t, v' e⟫_ℂ ∂(μ.prod (volume : Measure ℝ)) :=
      lineAxis_test x μ S read' i t v'
    _ = ∫ e, conj ⟪S.pair (read (basis N i) e) (mate t), v e⟫_ℂ ∂(μ.prod (volume : Measure ℝ)) := by
      apply integral_congr_ae
      filter_upwards [hread i, hv] with e he he'
      have hp : mate (S.pair (read (basis N i) e) (mate t)) =
          S.pair (mate (read (basis N i) e)) t := by rw [hpair, ht]
      rw [he, he', ← hp]
      exact x.θ.boundary.symmetry.anti _ _
    _ = conj (∫ e, ⟪S.pair (read (basis N i) e) (mate t), v e⟫_ℂ ∂(μ.prod (volume : Measure ℝ))) :=
      integral_conj
    _ = conj ⟪mate t, V.adjoint v i⟫_ℂ := by
      dsimp only [V]
      rw [lineAxis_test x μ S read i (mate t) v]
    _ = _ := by
      simpa only [ht] using
        (x.θ.boundary.symmetry.anti (mate t) (V.adjoint v i)).symm

/-- A self-adjoint operator on the right residual factor acts on each
travelling coordinate after taking the extension adjoint. -/
theorem lineAxis_cut (A : Op x.H) (hA : IsSelfAdjoint A) (v : Lp x.H.E 2 (μ.prod (volume : Measure ℝ)))
    (i : Allowed N) :
    (extension (split x.H N) S read).toContinuousLinearMap.adjoint
        ((S.right.pull A).compLpL 2 (μ.prod (volume : Measure ℝ)) v) i =
      A ((extension (split x.H N) S read).toContinuousLinearMap.adjoint v i) := by
  let Q := S.right.pull A
  have hQ : Q.adjoint = Q := by
    change (S.right.pull A).adjoint = S.right.pull A
    rw [← QG.Witness.pullAdjoint S.right.toOperation, hA.adjoint_eq]
  apply ext_inner_left ℂ
  intro t
  conv_rhs => rw [← hA.adjoint_eq, A.adjoint_inner_right]
  rw [lineAxis_test, lineAxis_test]
  apply integral_congr_ae
  filter_upwards [Q.coeFn_compLpL v] with e he
  change (Q.compLpL 2 (μ.prod (volume : Measure ℝ)) v) e = Q (v e) at he
  rw [he, ← S.second]
  exact (Q.adjoint_inner_left _ _).symm.trans (by rw [hQ])

end QG.Scalar.Integration.RegisteredClockBlocks
