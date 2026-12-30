import QG.Scalar.Laboratory.Controls.LabFreshDatedRead

/-! Exact comparison supply for a fresh trial on its original flag split. -/

noncomputable section

open ContinuousLinearMap
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Witness QG.Scalar.Records

variable {β : Type} [Fintype β] {H K : Hilbert}

private def trialIdealEnter (J : Split H (Register (Option β)) K) (T : β → Iso H H)
    (accepted : Bool) (zero i : β) : Iso H K where
  toLinearMap := ((pairWith J (ket (if accepted then none else some i))).comp
    (T (if accepted then i else zero)).toContinuousLinearMap).toLinearMap
  norm_map' v := by
    change ‖J.pair (T (if accepted then i else zero) v)
      (ket (if accepted then none else some i))‖ = ‖v‖
    rw [pairNorm, (T _).norm_map, show ‖ket (if accepted then none else some i)‖ = 1
      from (EuclideanSpace.basisFun (Option β) ℂ).norm_eq_one _, mul_one]

/-- For an accepted trial the field carries the full word and the flag is ready.
For a refused trial the field carries the zero input and the flag carries the full word. -/
def trialIdealSupply (J : Split H (Register (Option β)) K) (T : β → Iso H H)
    (hT : ∀ i j, i ≠ j → ∀ u v, ⟪T i u, T j v⟫_ℂ = 0)
    (accepted : Bool) (zero : β) (σ : State H) : Supply β H K :=
  QG.Scalar.Laboratory.labSupply_of_orthogonal (trialIdealEnter J T accepted zero) (by
    intro i j hij u v
    change ⟪J.pair (T (if accepted then i else zero) u) (ket (if accepted then none else some i)),
      J.pair (T (if accepted then j else zero) v) (ket (if accepted then none else some j))⟫_ℂ = 0
    rw [J.inner]
    cases accepted
    · simp only [Bool.false_eq_true, ite_false]
      rw [QG.Scalar.Records.ket_inner (some i) (some j), ite_eq_right
        (show some i ≠ some j from fun h => hij (Option.some.inj h)), mul_zero]
    · simp only [ite_true, hT i j hij u v, zero_mul]) σ

theorem trialIdealSupply_enter (J : Split H (Register (Option β)) K) (T : β → Iso H H)
    (hT : ∀ i j, i ≠ j → ∀ u v, ⟪T i u, T j v⟫_ℂ = 0)
    (accepted : Bool) (zero : β) (σ : State H) (i : β) (v : H.E) :
    (trialIdealSupply J T hT accepted zero σ).enter i v =
      J.pair (T (if accepted then i else zero) v) (ket (if accepted then none else some i)) :=
  rfl

private theorem trialFlagMatrix_entry (F : Op (Register (Option β))) (i j : β) :
    ⟪ket i, (∑ k, ∑ l, ⟪ket (some k), F (ket (some l))⟫_ℂ • mu k l) (ket j)⟫_ℂ =
      ⟪ket (some i), F (ket (some j))⟫_ℂ := by
  calc
    _ = ∑ k : β, ∑ l : β, if i = k then if j = l then ⟪ket (some k), F (ket (some l))⟫_ℂ
        else 0 else 0 := by
      simp only [sum_apply, inner_sum, smul_apply, inner_smul_right]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      rw [QG.Scalar.Records.ketEntry k l i j, ite_and]
      simp only [mul_ite, mul_one, mul_zero]
    _ = _ := by
      simp only [Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        Finset.sum_const_zero]

/-- The product tests determine the exact report and the full original flag law. -/
theorem trialIdealSupply_read (J : Split H (Register (Option β)) K) (T : β → Iso H H)
    (hT : ∀ i j, i ≠ j → ∀ u v, ⟪T i u, T j v⟫_ℂ = 0)
    (accepted : Bool) (zero : β) (σ : State H) (read : Channel H (Register Report))
    (ideal : Pull (Register β) (Register Report))
    (hRead : ∀ i j n B, ⟪T i (σ.vec n), read.pull B (T j (σ.vec n))⟫_ℂ =
      ⟪ket i, ideal B (ket j)⟫_ℂ * ⟪σ.vec n, σ.vec n⟫_ℂ)
    (B : Op (Register Report)) (F : Op (Register (Option β))) :
    (trialIdealSupply J T hT accepted zero σ).output.pull (J.left.pull (read.pull B) * J.right.pull F) =
      if accepted then ev (ket none) F • ideal B
      else ev (ket zero) (ideal B) • ∑ i, ∑ j, ⟪ket (some i), F (ket (some j))⟫_ℂ • mu i j := by
  apply op_ext_ket
  intro i j
  let k (u : β) := if accepted then u else zero
  let f (u : β) : Option β := if accepted then none else some u
  let z := ⟪ket (k i), ideal B (ket (k j))⟫_ℂ * ⟪ket (f i), F (ket (f j))⟫_ℂ
  rw [(trialIdealSupply J T hT accepted zero σ).independent]
  calc
    _ = ∑' n, z * (‖σ.vec n‖ ^ 2 : ℝ) := by
      apply tsum_congr
      intro n
      simp only [comp_apply, adjoint_inner_right]
      change ⟪(trialIdealSupply J T hT accepted zero σ).enter i (σ.vec n),
        (J.left.pull (read.pull B) * J.right.pull F)
          ((trialIdealSupply J T hT accepted zero σ).enter j (σ.vec n))⟫_ℂ = _
      rw [trialIdealSupply_enter, trialIdealSupply_enter, mul_apply_eq_comp, J.second, J.first,
        J.inner, hRead, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
      dsimp only [z, k, f]
      ac_rfl
    _ = z := by
      rw [tsum_mul_left, ← Complex.ofReal_tsum, σ.trace_one.tsum_eq, Complex.ofReal_one, mul_one]
    _ = _ := by
      cases accepted
      · simp only [z, k, f, Bool.false_eq_true, ite_false, smul_apply, inner_smul_right, ev]
        rw [trialFlagMatrix_entry F i j]
      · simp only [z, k, f, ite_true, smul_apply, inner_smul_right, ev, mul_comm]

end QG.Scalar.Measurements.Laboratory
