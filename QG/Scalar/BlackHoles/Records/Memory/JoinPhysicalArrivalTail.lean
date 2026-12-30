import QG.Scalar.BlackHoles.Records.Memory.JoinPhysicalArrivalDigits

/-! Transfer the full old count rejection through the physical admission. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BH.Driven Canonical.BodyLaunch

variable {c : Constants} {x : Realized c} {field : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System field f J F}
variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B}
variable {R : ℝ} {h : R ≥ A.first} {ε C δ : ℝ} {Q : Plan M A i h d ε C δ}
variable {r : Q.Settings}

private def oldCountExcessArray (V : Run Q r)
    (z : Fin (D d R Q.start) → (OldRegister Q.radiation).E) :
    EuclideanSpace ℂ (Fin (D d R Q.start) × OldString Q.radiation) :=
  WithLp.toLp 2 fun p =>
    if V.oldReceipt.cap < oldNumber Q.radiation p.2 then (z p.1).ofLp p.2 else 0

private theorem oldCountExcessArray_sq (V : Run Q r)
    (z : Fin (D d R Q.start) → (OldRegister Q.radiation).E) :
    ‖oldCountExcessArray V z‖ ^ 2 =
      ∑ j, ∑ a ∈ Finset.univ.filter (fun a => V.oldReceipt.cap < oldNumber Q.radiation a),
        ‖(z j).ofLp a‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type' (fun j a => ‖(oldCountExcessArray V z).ofLp (j, a)‖ ^ 2)]
  exact Finset.sum_congr rfl fun j _ => by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun a _ => by
      by_cases ha : V.oldReceipt.cap < oldNumber Q.radiation a <;>
        simp [oldCountExcessArray, ha]

private theorem oldCountExcessArray_sub (V : Run Q r)
    (z w : Fin (D d R Q.start) → (OldRegister Q.radiation).E) :
    oldCountExcessArray V (fun j => z j - w j) =
      oldCountExcessArray V z - oldCountExcessArray V w := by
  apply PiLp.ext
  intro a
  by_cases ha : V.oldReceipt.cap < oldNumber Q.radiation a.2 <;>
    simp [oldCountExcessArray, ha]

/-- The full-old excess test on the admitted body sections costs the
square of the sum of the physical rejection norm and admission error.
The cap uses all old digits, including the train lattice. -/
theorem admittedOld_countExcess_le_of_arrival (V : Run Q r) (v : Letters.E) (hv : ‖v‖ ≤ 1)
    {tail : ℝ}
    (htail : ∑ j, ∑ a ∈ Finset.univ.filter (fun a => V.oldReceipt.cap < oldNumber Q.radiation a),
        ‖(physicalArrivalOldDigits V (arrival A i R h v) j).ofLp a‖ ^ 2 ≤ tail) :
    ∑ j, ∑ a ∈ Finset.univ.filter (fun a => V.oldReceipt.cap < oldNumber Q.radiation a),
        ‖(admittedOldDigitVector V v j).ofLp a‖ ^ 2 ≤ (Real.sqrt tail + |δ|) ^ 2 := by
  let z := admittedOldDigitVector V v
  let w := physicalArrivalOldDigits V (arrival A i R h v)
  have ht : ‖oldCountExcessArray V w‖ ^ 2 ≤ tail := (oldCountExcessArray_sq V w).le.trans htail
  have htw : ‖oldCountExcessArray V w‖ ≤ Real.sqrt tail := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rwa [Real.sq_sqrt ((sq_nonneg _).trans ht)]
  have hed : ‖oldCountExcessArray V z - oldCountExcessArray V w‖ ^ 2 ≤ δ ^ 2 := by
    rw [← oldCountExcessArray_sub, oldCountExcessArray_sq]
    refine le_trans ?_ (admittedOldDigits_physicalArrival_le V v hv)
    refine Finset.sum_le_sum fun j _ => ?_
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  have he : ‖oldCountExcessArray V z - oldCountExcessArray V w‖ ≤ |δ| := by
    apply (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
    rwa [sq_abs]
  rw [← oldCountExcessArray_sq]
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (norm_le_norm_sub_add _ _).trans (add_le_add he htw) |>.trans_eq (add_comm _ _)

end QG.Scalar.Records
