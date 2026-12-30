import QG.Scalar.BlackHoles.Records.Memory.Processing
import QG.Recognition.Preparation
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

noncomputable section
open scoped InnerProductSpace ComplexOrder

namespace QG.Scalar.Records
open QG.ScalarModel QG.Recognition QG.Witness

variable {K L : Hilbert}

theorem projector_star (V : Iso K L) : IsStarProjection (projector V) := by
  refine ⟨?_, ContinuousLinearMap.isSelfAdjoint_iff'.mpr ?_⟩
  · apply ContinuousLinearMap.ext
    intro x
    change V (V.toContinuousLinearMap.adjoint (V (V.toContinuousLinearMap.adjoint x))) =
      V (V.toContinuousLinearMap.adjoint x)
    rw [adjointIso]
  · rw [projector, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

private theorem sandwich_adjoint_iso (V : Iso K L) (T : Op K) :
    sandwich V.toContinuousLinearMap.adjoint T = includeOp V T := by
  change V.toContinuousLinearMap.adjoint.adjoint.comp
    (T.comp V.toContinuousLinearMap.adjoint) = _
  rw [ContinuousLinearMap.adjoint_adjoint]
  rfl

private theorem sandwich_adjoint_iso_one (V : Iso K L) :
    sandwich V.toContinuousLinearMap.adjoint (1 : Op K) = projector V := by
  rw [sandwich_adjoint_iso]
  apply ContinuousLinearMap.ext
  intro x
  change V ((1 : Op K) (V.toContinuousLinearMap.adjoint x)) =
    V (V.toContinuousLinearMap.adjoint x)
  rw [one_apply_eq_self]

private theorem sandwich_projection_one {P : Op L} (hP : IsStarProjection P) :
    sandwich P (1 : Op L) = P := by
  change P.adjoint * (1 * P) = P
  rw [one_mul, hP.isSelfAdjoint.adjoint_eq]
  exact hP.isIdempotentElem.eq

private def complementPreparation (V : Iso K L) (τ : State K) : Operation L K :=
  filterInput (prepare L τ) (1 - projector V) ((projector_star V).one_sub.norm_le _)

private theorem complementPreparation_pull (V : Iso K L) (τ : State K) (T : Op K) :
    (complementPreparation V τ).pull T = τ.read T • (1 - projector V) := by
  change sandwich (1 - projector V) (τ.read T • (1 : Op L)) = _
  rw [map_smul, sandwich_projection_one (projector_star V).one_sub]

private theorem adjointIso_mass (V : Iso K L) (ρ : State L) :
    HasSum (fun n => ‖V.toContinuousLinearMap.adjoint (ρ.vec n)‖ ^ 2)
      (ρ.read (projector V)).re := by
  have h := Complex.hasSum_re (sandwichSum ρ V.toContinuousLinearMap.adjoint (1 : Op K))
  rw [sandwich_adjoint_iso_one] at h
  simpa only [one_apply_eq_self, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, Complex.ofReal_re] using h

/-- Recover the input on the isometric range and prepare the given state on the complement. -/
def inverseChannel (V : Iso K L) (τ : State K) : Channel L K where
  pull := sandwich V.toContinuousLinearMap.adjoint + (complementPreparation V τ).pull
  cp n T h := by
    intro v
    simp only [add_apply, inner_add_right, Finset.sum_add_distrib, sandwichEntry]
    exact add_nonneg (h (V.toContinuousLinearMap.adjoint ∘ v))
      ((complementPreparation V τ).cp n T h v)
  normal ρ := by
    let M := complementPreparation V τ
    obtain ⟨w, hw, _, hr⟩ := operationMass M ρ
    let e : ℕ ≃ ℕ ⊕ ℕ := (Denumerable.eqv _).symm
    let v : ℕ ⊕ ℕ → K.E := Sum.elim (V.toContinuousLinearMap.adjoint ∘ ρ.vec) w
    have hm : (ρ.read (projector V)).re + M.probability ρ = 1 := by
      change (ρ.read (projector V)).re + (ρ.read (M.pull 1)).re = 1
      rw [← Complex.add_re, ← readAdd]
      have he : M.pull 1 = 1 - projector V := by
        change (complementPreparation V τ).pull 1 = _
        rw [complementPreparation_pull, readOne, one_smul]
      rw [he, add_sub_cancel, readOne, Complex.one_re]
    have hs := (e.hasSum_iff (f := fun n => ‖v n‖ ^ 2)).mpr
      (HasSum.sum (adjointIso_mass V ρ) hw)
    refine ⟨v ∘ e, hs.summable, hs.tsum_eq.trans_le hm.le, fun T => ?_⟩
    have hread : HasSum (fun n => ⟪w n, T (w n)⟫_ℂ) (ρ.read (M.pull T)) := by
      rw [hr]
      exact (Summable.of_norm_bounded (hw.summable.mul_left ‖T‖)
        (fun n => diagonalBound le_rfl (w n))).hasSum
    change ρ.read ((sandwich V.toContinuousLinearMap.adjoint + M.pull) T) = _
    rw [add_apply, readAdd]
    exact ((e.hasSum_iff (f := fun n => ⟪v n, T (v n)⟫_ℂ)).mpr
      (HasSum.sum (sandwichSum ρ V.toContinuousLinearMap.adjoint T) hread)).tsum_eq.symm
  total := by
    rw [add_apply, sandwich_adjoint_iso_one, complementPreparation_pull, readOne, one_smul,
      add_sub_cancel]

theorem inverseChannel_pull (V : Iso K L) (τ : State K) (T : Op K) :
    (inverseChannel V τ).pull T = includeOp V T + τ.read T • (1 - projector V) := by
  change (sandwich V.toContinuousLinearMap.adjoint + (complementPreparation V τ).pull) T = _
  rw [add_apply, sandwich_adjoint_iso, complementPreparation_pull]

theorem inverseChannel_on_range (V : Iso K L) (τ : State K) (T : Op K) (x : K.E) :
    (inverseChannel V τ).pull T (V x) = V (T x) := by
  rw [inverseChannel_pull, add_apply, includeApply, smul_apply]
  have h : (1 - projector V) (V x) = 0 := by
    change V x - V (V.toContinuousLinearMap.adjoint (V x)) = 0
    rw [adjointIso, sub_self]
  rw [h, smul_zero, add_zero]

theorem inverseChannel_left (V : Iso K L) (τ : State K) (T : Op K) :
    isometry V ((inverseChannel V τ).pull T) = T := by
  apply ContinuousLinearMap.ext
  intro x
  change V.toContinuousLinearMap.adjoint ((inverseChannel V τ).pull T (V x)) = T x
  rw [inverseChannel_on_range, adjointIso]

/-- Unit projection mass puts every vector of the given density presentation in the range. -/
theorem vec_mem_range_of_read_projector (V : Iso K L) (ρ : State L)
    (h : ρ.read (projector V) = 1) (n : ℕ) : ρ.vec n ∈ Set.range V := by
  have hz : ρ.read (1 - projector V) = 0 := by
    change readFunctional ρ (1 - projector V) = 0
    rw [map_sub]
    change ρ.read 1 - ρ.read (projector V) = 0
    rw [readOne, h, sub_self]
  let P : Op L := 1 - projector V
  have hs := Complex.hasSum_re (sandwichSum ρ P (1 : Op L))
  rw [sandwich_projection_one (show IsStarProjection P from (projector_star V).one_sub)] at hs
  change HasSum _ (ρ.read (1 - projector V)).re at hs
  rw [hz, Complex.zero_re] at hs
  have hm : HasSum (fun i => ‖P (ρ.vec i)‖ ^ 2) 0 := by
    simpa only [one_apply_eq_self, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, Complex.ofReal_re] using hs
  have hn := hm.summable.le_tsum n (fun _ _ => sq_nonneg _)
  rw [hm.tsum_eq] at hn
  have hzero := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hn (sq_nonneg _)))
  refine ⟨V.toContinuousLinearMap.adjoint (ρ.vec n), ?_⟩
  change ρ.vec n - V (V.toContinuousLinearMap.adjoint (ρ.vec n)) = 0 at hzero
  exact (sub_eq_zero.mp hzero).symm

theorem inverseChannel_reduced_of_read_projector (V : Iso K L) (τ : State K) (ρ : State L)
    (h : ρ.read (projector V) = 1) :
    ∃ σ : State K,
      Reduced (inverseChannel V τ).pull ρ σ ∧ Reduced (isometry V) σ ρ := by
  obtain ⟨σ, hσ⟩ := channelState (inverseChannel V τ) ρ
  refine ⟨σ, fun T => (hσ T).symm, fun T => ?_⟩
  rw [← hσ]
  apply tsum_congr
  intro n
  obtain ⟨x, hx⟩ := vec_mem_range_of_read_projector V ρ h n
  rw [← hx, inverseChannel_on_range, V.inner_map_map]
  exact (sandwichEntry V.toContinuousLinearMap T x x).symm

theorem compressedState_of_read_projector (V : Iso K L) (ρ : State L)
    (h : ρ.read (projector V) = 1) : ∃ σ : State K, Reduced (isometry V) σ ρ := by
  let τ : State K := ⟨V.toContinuousLinearMap.adjoint ∘ ρ.vec, by
    simpa only [Function.comp_apply, h, Complex.one_re] using adjointIso_mass V ρ⟩
  obtain ⟨σ, _, hσ⟩ := inverseChannel_reduced_of_read_projector V τ ρ h
  exact ⟨σ, hσ⟩

end QG.Scalar.Records
