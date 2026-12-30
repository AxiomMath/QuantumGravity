import QG.Scalar.BlackHoles.Records.Memory.JoinOldRemoval
import QG.Scalar.BlackHoles.Records.Memory.JoinRotatedPriceNorm

/-! The physical ordinary mean on the admitted sections with a common prompt. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BH.Driven Canonical.BodyLaunch

private theorem diagonalEntries_of_kets {I : Type} [Fintype I] (T : Op (Register I))
    (w : I → ℂ) (hk : ∀ j, T (ket j) = w j • ket j) (v : (Register I).E) (j : I) :
    (T v).ofLp j = w j * v.ofLp j := by
  change (EuclideanSpace.basisFun I ℂ).repr (T v) j =
    w j * (EuclideanSpace.basisFun I ℂ).repr v j
  simp only [OrthonormalBasis.repr_apply_apply]
  change ⟪ket j, T v⟫_ℂ = w j * ⟪ket j, v⟫_ℂ
  conv_lhs => rw [← (EuclideanSpace.basisFun I ℂ).sum_repr' v]
  have hb (a : I) : EuclideanSpace.basisFun I ℂ a = ket a := rfl
  simp only [hb, map_sum, map_smul, hk, inner_sum, inner_smul_right]
  rw [Finset.sum_eq_single j]
  · rw [ket_inner, ite_eq_left rfl, mul_one, mul_comm]
  · intro a _ ha
    rw [ket_inner, ite_eq_right ha.symm, mul_zero, mul_zero]
  · simp

private theorem priceDiagonal_of_modes {I : Type} [Fintype I]
    (U : Unitary (Register I) (Register I)) (T : Op (Register I))
    (w : I → ℂ) (hk : ∀ j, T (U (ket j)) = w j • U (ket j)) (v : (Register I).E) (j : I) :
    ((isometry U.toLinearIsometry T) v).ofLp j = w j * v.ofLp j := by
  apply diagonalEntries_of_kets
  intro a
  change U.toLinearIsometry.toContinuousLinearMap.adjoint (T (U (ket a))) = _
  rw [hk, map_smul]
  exact congrArg (fun v : (Register I).E => w a • v)
    (adjointIso U.toLinearIsometry (ket a))

variable {c : Constants} {x : Realized c} {field : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System field f J F}
variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B}
variable {R : ℝ} {h : R ≥ A.first} {ε C δ : ℝ} {Q : Plan M A i h d ε C δ}
variable {r : Q.Settings}

private abbrev Modes := ↥(joinOnlyPart Q)

set_option maxHeartbeats 1000000 in
/-- The exact old-memory form has an operator normalization supplied
by the actual ordinary count cutoff, for every input and rotation. -/
theorem joinOldRemoval_mass_le_cap (V : Run Q r) {q : ℝ} (hq : loadTime R + 2 ≤ q)
    (π : Path Q.timing) (U : Unitary (Register (Modes (Q := Q))) (Register (Modes (Q := Q))))
    (v : Letters.E) :
    ∑ a : JoinOldRemovalIndex V, ‖joinOldRemovalColumn V U v a‖ ^ 2 ≤
      (V.oldReceipt.cap : ℝ) * ‖v‖ ^ 2 := by
  let I := Modes (Q := Q)
  let axes : I ⊕ Empty ≃ I := Equiv.sumEmpty I Empty
  let price : I → ℝ := fun _ => 1
  let S := joinOnlyPart Q
  let T := joinGibbsMountedPrice V (joinSpectralBasis V U)
    (joinGibbsPrice (joinGibbsDigitChart V axes) price (fun _ => 0))
  have hdiag (w : I) : (1 : Op (Register I)) (U (ket w)) =
      Sum.elim (fun _ : I => (1 : ℂ)) (fun _ : Empty => 0) (axes.symm w) • U (ket w) := by
    change U (ket w) = (1 : ℂ) • U (ket w)
    rw [one_smul]
  have hcap := joinRotatedOrdinaryPrice_norm_le V U axes price
    (L := 1) zero_le_one (fun _ => by norm_num [price])
  have hT : ‖T‖ ≤ (V.oldReceipt.cap : ℝ) := by simpa only [T, one_mul] using hcap
  let C := process V.inverse.divide.left (V.inverse.transfer 0)
  have hnorm : ‖V.inverse.read 0 (V.read.d.read S T)‖ ≤ (V.oldReceipt.cap : ℝ) :=
    ((pullNorm C.toOperation (V.read.d.read S T)).trans
      (pullNorm (V.read.d.split S).left.toOperation T)).trans hT
  have he := centeredJoin_rotatedGibbs_eq_oldMemory V hq U axes price (fun _ => 0) π v
  have hform := joinOldMemoryForm_eq_removal V hq π U axes price (1 : Op (Register I))
    (priceDiagonal_of_modes U 1 _ hdiag) v
  change (⟪v, V.inverse.read 0 (V.read.d.read S T) v⟫_ℂ).re = _ at he
  rw [hform] at he
  have hsum : (∑ a : JoinOldRemovalIndex V,
      (⟪joinOldRemovalColumn V U v a, (1 : Op (Register I)) (joinOldRemovalColumn V U v a)⟫_ℂ).re) =
      ∑ a : JoinOldRemovalIndex V, ‖joinOldRemovalColumn V U v a‖ ^ 2 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [one_apply_eq_self, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hsum] at he
  rw [← he]
  calc
    _ ≤ ‖⟪v, V.inverse.read 0 (V.read.d.read S T) v⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ‖v‖ * ‖V.inverse.read 0 (V.read.d.read S T) v‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * ((V.oldReceipt.cap : ℝ) * ‖v‖) :=
      mul_le_mul_of_nonneg_left (((V.inverse.read 0 (V.read.d.read S T)).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring

set_option maxHeartbeats 1400000 in
/-- The ordinary mean is the exact squared norm of the prompt residual
on the admitted removal array. -/
theorem joinOldMemory_promptSchur_eq (V : Run Q r) {q : ℝ} (hq : loadTime R + 2 ≤ q)
    (π : Path Q.timing) (U : Unitary (Register (Modes (Q := Q))) (Register (Modes (Q := Q))))
    {ι κ : Type} [Fintype ι] [Fintype κ] (axes : ι ⊕ κ ≃ Modes (Q := Q))
    (P : Submodule ℂ (Register (Modes (Q := Q))).E) (S : Op (Register (Modes (Q := Q)))) (m : ι → ℝ)
    (heig : ∀ j, promptSchurPrice P S (U (ket (axes (Sum.inl j)))) =
      (m j : ℂ) • U (ket (axes (Sum.inl j))))
    (hprompt : ∀ j, U (ket (axes (Sum.inr j))) ∈ P) (v : Letters.E) :
    joinOldMemoryForm V q (joinRotatedGibbsDigits V U axes (fun j => 4 * m j) (fun _ => 0)) v =
      4 * ∑ a : JoinOldRemovalIndex V, ‖promptResidual P S (joinOldRemovalColumn V U v a)‖ ^ 2 := by
  let T : Op (Register (Modes (Q := Q))) := (4 : ℂ) • promptSchurPrice P S
  let w (j : Modes (Q := Q)) := Sum.elim (fun i => ((4 * m i : ℝ) : ℂ)) (fun _ => 0) (axes.symm j)
  have hk (j : Modes (Q := Q)) : T (U (ket j)) = w j • U (ket j) := by
    obtain ⟨j, rfl⟩ := axes.surjective j
    rcases j with j | j
    · simp only [T, smul_apply, heig, w, Equiv.symm_apply_apply, Sum.elim_inl, Complex.ofReal_mul,
        Complex.ofReal_ofNat, smul_smul]
    · simp only [T, smul_apply, promptSchurPrice_eq_zero P S (hprompt j), w, Equiv.symm_apply_apply,
        Sum.elim_inr, smul_zero, zero_smul]
  rw [joinOldMemoryForm_eq_removal V hq π U axes (fun j => 4 * m j) T (priceDiagonal_of_modes U T w hk)]
  have hfour :
      (∑ a : JoinOldRemovalIndex V,
        (⟪joinOldRemovalColumn V U v a, T (joinOldRemovalColumn V U v a)⟫_ℂ).re) =
      4 * ∑ a : JoinOldRemovalIndex V,
        (⟪joinOldRemovalColumn V U v a, promptSchurPrice P S (joinOldRemovalColumn V U v a)⟫_ℂ).re := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h4 : (4 : ℂ) = ((4 : ℝ) : ℂ) := by norm_cast
    dsimp only [T]
    rw [smul_apply, inner_smul_right, h4, Complex.re_ofReal_mul]
  rw [hfour]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  exact promptSchurPrice_form P S (joinOldRemovalColumn V U v a)

set_option maxHeartbeats 1400000 in
/-- Remove one common prompt subspace from the actual admitted one-body
array. The ordinary mean pays the weighted centered and transport terms
on the same sections used by the installed readout. -/
theorem joinOldMemory_promptSchur_le (V : Run Q r) {q : ℝ} (hq : loadTime R + 2 ≤ q)
    (π : Path Q.timing) (U : Unitary (Register (Modes (Q := Q))) (Register (Modes (Q := Q))))
    {ι κ : Type} [Fintype ι] [Fintype κ] (axes : ι ⊕ κ ≃ Modes (Q := Q))
    (P : Submodule ℂ (Register (Modes (Q := Q))).E) (S : Op (Register (Modes (Q := Q)))) (m : ι → ℝ)
    (heig : ∀ j, promptSchurPrice P S (U (ket (axes (Sum.inl j)))) =
      (m j : ℂ) • U (ket (axes (Sum.inl j))))
    (hprompt : ∀ j, U (ket (axes (Sum.inr j))) ∈ P) (v : Letters.E)
    (center prompt error : JoinOldRemovalIndex V → (Register (Modes (Q := Q))).E)
    (hp : ∀ a, prompt a ∈ P)
    (hchart : ∀ a, joinOldRemovalColumn V U v a = prompt a + center a + error a) :
    joinOldMemoryForm V q (joinRotatedGibbsDigits V U axes (fun j => 4 * m j) (fun _ => 0)) v ≤
      8 * (∑ a, ‖S (center a)‖ ^ 2) + 8 * (∑ a, ‖S (error a)‖ ^ 2) := by
  rw [joinOldMemory_promptSchur_eq V hq π U axes P S m heig hprompt v]
  have hres := promptSchur_array_le P S (joinOldRemovalColumn V U v) center prompt error hp hchart
  have hsum :
      (∑ a : JoinOldRemovalIndex V, (⟪joinOldRemovalColumn V U v a,
        promptSchurPrice P S (joinOldRemovalColumn V U v a)⟫_ℂ).re) =
        ∑ a : JoinOldRemovalIndex V, ‖promptResidual P S (joinOldRemovalColumn V U v a)‖ ^ 2 :=
    Finset.sum_congr rfl fun a _ => promptSchurPrice_form P S (joinOldRemovalColumn V U v a)
  rw [hsum] at hres
  linarith only [hres]

end QG.Scalar.Records
