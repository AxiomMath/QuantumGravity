import QG.Scalar.BlackHoles.Microscopic.Partners.StationaryPartnerGates
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Restrict the stationary finite contacts to vacuum axes and the outgoing
axes observed in their original vacuum columns. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open scoped Classical Matrix BigOperators ComplexConjugate Kronecker

namespace QG.Scalar.Microscopic

private theorem submatrix_unitary_of_fixed_complement {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (e : ι ↪ κ)
    (M : Matrix κ κ ℂ) (hM : M ∈ Matrix.unitaryGroup κ ℂ)
    (hfixed : ∀ b ∉ Set.range e, ∀ a, M a b = (1 : Matrix κ κ ℂ) a b) :
    M.submatrix e e ∈ Matrix.unitaryGroup ι ℂ := by
  have hU : M * Mᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hM
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  calc
    _ = (M * Mᴴ).submatrix e e := by
      ext i j
      change (∑ k, M (e i) (e k) * (Mᴴ) (e k) (e j)) =
        ∑ k, M (e i) k * (Mᴴ) k (e j)
      rw [← Finset.sum_map Finset.univ e (fun k => M (e i) k * (Mᴴ) k (e j))]
      refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_
      have hout : b ∉ Set.range e := by
        rintro ⟨a, rfl⟩
        exact hb (Finset.mem_map.mpr ⟨a, Finset.mem_univ a, rfl⟩)
      have hne : e i ≠ b := fun he => hout ⟨i, he⟩
      rw [hfixed b hout, Matrix.one_apply_ne hne, zero_mul]
    _ = 1 := by rw [hU, Matrix.submatrix_one_embedding]

variable {s : IdleLaw.Setting} {d : Mesh s}
variable (G : StationaryContactData d) (D : Allocation d) (F : Barrier)

/-- The retained ordinary outgoing axes, selected by actual original
vacuum reads of the canonical stationary gates. -/
def StationaryActiveOutgoing (m : ℕ) :=
  {b : OrdinaryOutgoing D m // ∃ j : Fin (dimension d m),
    (stationaryGates G D F).C b.val (m, j.val, 0) ≠ 0}

instance stationaryActiveOutgoing_fintype (m : ℕ) : Fintype (StationaryActiveOutgoing G D F m) :=
  inferInstanceAs (Fintype {b : OrdinaryOutgoing D m // ∃ j : Fin (dimension d m),
    (stationaryGates G D F).C b.val (m, j.val, 0) ≠ 0})

theorem stationaryActiveOutgoing_read {m : ℕ} (b : StationaryActiveOutgoing G D F m) :
    ∃ j : Fin (dimension d m), (stationaryGates G D F).C b.val.val (m, j.val, 0) ≠ 0 :=
  b.property

/-- Include the vacuum axes and the selected outgoing axes in the original
ordinary index. -/
def stationaryOrdinaryInclusion (m : ℕ) :
    (Fin (dimension d m) ⊕ StationaryActiveOutgoing G D F m) ↪
      (Fin (dimension d m) ⊕ OrdinaryOutgoing D m) :=
  Function.Embedding.sumMap (Function.Embedding.refl _) ⟨Subtype.val, Subtype.val_injective⟩

/-- The canonical address labels of the reduced ordinary axes. -/
def stationaryOrdinaryReducedLabel (m : ℕ) :
    (Fin (dimension d m) ⊕ StationaryActiveOutgoing G D F m) ↪ Address :=
  (stationaryOrdinaryInclusion G D F m).trans (stationaryOrdinaryLabel D m)

@[simp] theorem stationaryOrdinaryReducedLabel_vacuum {m : ℕ} (i : Fin (dimension d m)) :
    stationaryOrdinaryReducedLabel G D F m (.inl i) = (m, i.val, 0) := rfl

@[simp] theorem stationaryOrdinaryReducedLabel_outgoing {m : ℕ}
    (b : StationaryActiveOutgoing G D F m) :
    stationaryOrdinaryReducedLabel G D F m (.inr b) = b.val.val := rfl

/-- Use the same reduced index in the unthinned and thinned matrices. -/
def stationaryThinnedOrdinaryReduced (m : ℕ) (τ : ℝ) :
    Matrix (Fin (dimension d m) ⊕ StationaryActiveOutgoing G D F m)
      (Fin (dimension d m) ⊕ StationaryActiveOutgoing G D F m) ℂ :=
  (stationaryThinnedOrdinary G D F m τ).submatrix
    (stationaryOrdinaryInclusion G D F m) (stationaryOrdinaryInclusion G D F m)

def stationaryOrdinaryReduced (m : ℕ) :
    Matrix (Fin (dimension d m) ⊕ StationaryActiveOutgoing G D F m)
      (Fin (dimension d m) ⊕ StationaryActiveOutgoing G D F m) ℂ :=
  (ordinaryContact D F m (G.mix m)).submatrix
    (stationaryOrdinaryInclusion G D F m) (stationaryOrdinaryInclusion G D F m)

theorem stationaryThinnedOrdinaryReduced_one (m : ℕ) :
    stationaryThinnedOrdinaryReduced G D F m 1 = stationaryOrdinaryReduced G D F m := by
  unfold stationaryThinnedOrdinaryReduced stationaryOrdinaryReduced
  rw [stationaryThinnedOrdinary_one]

private theorem stationaryOrdinaryInclusion_fixed_complement {m : ℕ}
    (hm : main d m ∨ lowRange d m) (τ : ℝ)
    (b : Fin (dimension d m) ⊕ OrdinaryOutgoing D m)
    (hb : b ∉ Set.range (stationaryOrdinaryInclusion G D F m))
    (a : Fin (dimension d m) ⊕ OrdinaryOutgoing D m) :
    stationaryThinnedOrdinary G D F m τ a b =
      (1 : Matrix (Fin (dimension d m) ⊕ OrdinaryOutgoing D m)
        (Fin (dimension d m) ⊕ OrdinaryOutgoing D m) ℂ) a b := by
  rcases b with i | b
  · exact False.elim (hb ⟨.inl i, rfl⟩)
  · refine stationaryThinnedOrdinary_inactive G D F hm b (fun j => ?_) τ a
    by_contra hj
    exact hb ⟨.inr ⟨b, j, hj⟩, rfl⟩

theorem stationaryThinnedOrdinaryReduced_unitary {m : ℕ}
    (hm : main d m ∨ lowRange d m) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 1) :
    stationaryThinnedOrdinaryReduced G D F m τ ∈
      Matrix.unitaryGroup (Fin (dimension d m) ⊕ StationaryActiveOutgoing G D F m) ℂ ∧
    (stationaryThinnedOrdinaryReduced G D F m τ)ᵀ =
      stationaryThinnedOrdinaryReduced G D F m τ := by
  obtain ⟨hu, hs⟩ := stationaryThinnedOrdinary_unitary G D F hm hτ
  refine ⟨submatrix_unitary_of_fixed_complement _ _ hu
    (stationaryOrdinaryInclusion_fixed_complement G D F hm τ), ?_⟩
  ext i j
  exact congrArg (fun (M : Matrix _ _ ℂ) =>
    M (stationaryOrdinaryInclusion G D F m i) (stationaryOrdinaryInclusion G D F m j)) hs

theorem stationaryOrdinaryReduced_unitary {m : ℕ} (hm : main d m ∨ lowRange d m) :
    stationaryOrdinaryReduced G D F m ∈
      Matrix.unitaryGroup (Fin (dimension d m) ⊕ StationaryActiveOutgoing G D F m) ℂ ∧
    (stationaryOrdinaryReduced G D F m)ᵀ = stationaryOrdinaryReduced G D F m := by
  rw [← stationaryThinnedOrdinaryReduced_one G D F m]
  exact stationaryThinnedOrdinaryReduced_unitary G D F hm (by simp)

theorem stationaryOrdinaryReduced_read {m : ℕ} (hm : main d m ∨ lowRange d m)
    (i j : Fin (dimension d m) ⊕ StationaryActiveOutgoing G D F m) :
    stationaryOrdinaryReduced G D F m i j =
      (stationaryGates G D F).C
        (stationaryOrdinaryReducedLabel G D F m i) (stationaryOrdinaryReducedLabel G D F m j) :=
  (stationaryOrdinary_read G D F hm _ _).symm

theorem stationaryOrdinaryReduced_vacuum {m : ℕ} (hm : main d m ∨ lowRange d m)
    (i j : Fin (dimension d m)) :
    stationaryOrdinaryReduced G D F m (.inl i) (.inl j) =
      (stationaryPartnerReturn G D F).entry m 1 i j :=
  (stationaryOrdinaryReduced_read G D F hm (.inl i) (.inl j)).trans
    (stationaryOrdinary_return G D F hm i j)

theorem stationaryThinnedOrdinaryReduced_vacuum {m : ℕ} {τ : ℝ}
    (hτ : τ ∈ Set.Icc 0 1) (i j : Fin (dimension d m)) :
    stationaryThinnedOrdinaryReduced G D F m τ (.inl i) (.inl j) =
      (stationaryPartnerReturn G D F).entry m τ i j :=
  stationaryThinnedOrdinary_return G D F hτ i j

theorem stationaryThinnedOrdinaryReduced_outgoing {m : ℕ} {τ : ℝ}
    (hτ : τ ∈ Set.Icc 0 1) (b : StationaryActiveOutgoing G D F m) (j : Fin (dimension d m)) :
    stationaryThinnedOrdinaryReduced G D F m τ (.inr b) (.inl j) =
      (Real.sqrt τ : ℂ) * stationaryOrdinaryReduced G D F m (.inr b) (.inl j) :=
  stationaryThinnedOrdinary_outgoing G D F hτ b.val j

theorem stationaryThinnedOrdinaryReduced_outgoing_read {m : ℕ} (hm : main d m ∨ lowRange d m)
    {τ : ℝ} (hτ : τ ∈ Set.Icc 0 1) (b : StationaryActiveOutgoing G D F m) (j : Fin (dimension d m)) :
    stationaryThinnedOrdinaryReduced G D F m τ (.inr b) (.inl j) =
      (Real.sqrt τ : ℂ) * (stationaryGates G D F).C b.val.val (m, j.val, 0) := by
  rw [stationaryThinnedOrdinaryReduced_outgoing G D F hτ,
    stationaryOrdinaryReduced_read G D F hm]
  rfl

/-- Replicate the same whole finite matrix on each carried label. A label
type may itself be a subtype enforcing the physical legality condition. -/
def stationaryLabeledContact {ι : Type*} (Λ : Type*) [DecidableEq Λ] (M : Matrix ι ι ℂ) :
    Matrix (ι × Λ) (ι × Λ) ℂ :=
  M ⊗ₖ (1 : Matrix Λ Λ ℂ)

theorem stationaryLabeledContact_read {ι Λ : Type*} [DecidableEq Λ] (M : Matrix ι ι ℂ)
    (i j : ι) (a b : Λ) :
    stationaryLabeledContact Λ M (i, a) (j, b) = if a = b then M i j else 0 := by
  by_cases h : a = b <;> simp [stationaryLabeledContact, h]

theorem stationaryLabeledContact_unitary {ι Λ : Type*}
    [Fintype ι] [Fintype Λ] [DecidableEq ι] [DecidableEq Λ] (M : Matrix ι ι ℂ)
    (hu : M ∈ Matrix.unitaryGroup ι ℂ) (hs : Mᵀ = M) :
    stationaryLabeledContact Λ M ∈ Matrix.unitaryGroup (ι × Λ) ℂ ∧
      (stationaryLabeledContact Λ M)ᵀ = stationaryLabeledContact Λ M := by
  have hM : Mᴴ * M = 1 := Matrix.mem_unitaryGroup_iff'.mp hu
  constructor
  · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, stationaryLabeledContact,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      hM, Matrix.one_mul, Matrix.one_kronecker_one]
  · change (Matrix.kroneckerMap (· * ·) M (1 : Matrix Λ Λ ℂ))ᵀ = _
    rw [← Matrix.kroneckerMap_transpose, hs, Matrix.transpose_one]
    rfl

end QG.Scalar.Microscopic
