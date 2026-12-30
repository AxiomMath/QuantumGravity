import QG.Scalar.BlackHoles.Records.Memory.JoinPhysicalArrivalTail

/-! The centered full-old count effect in physical arrival coordinates. -/

noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BH.Driven Canonical.BodyLaunch
open private oldAdmissionEmbed oldAdmissionEmbed_column from QG.Scalar.BlackHoles.Records.Memory.JoinOldTrainMean

variable {c : Constants} {x : Realized c} {field : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System field f J F}
variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B}
variable {R : ℝ} {h : R ≥ A.first} {ε C δ : ℝ} {Q : Plan M A i h d ε C δ}
variable {r : Q.Settings}

private theorem occupiedProjection_compl {P : Tape} (L : P.Part) (N : ℕ) :
    1 - occupiedProjection (occupations L N) =
      occupiedProjection (Finset.univ.filter fun a => N < cutNumber L a) := by
  apply onTotal (ket_total (CutString L))
  intro a
  rw [sub_apply, one_apply_eq_self, occupiedProjection_ket, occupiedProjection_ket]
  by_cases ha : cutNumber L a ≤ N
  · simp [occupations, ha, not_lt_of_ge ha]
  · simp [occupations, ha, lt_of_not_ge ha]

private theorem occupiedProjection_form {P : Tape} {L : P.Part}
    (s : Finset (CutString L)) (u : (Register (CutString L)).E) :
    (⟪u, occupiedProjection s u⟫_ℂ).re = ∑ a ∈ s, ‖u.ofLp a‖ ^ 2 := by
  rw [occupiedProjection, sum_apply, inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [diag, mu, ScalarModel.outer, InnerProductSpace.rankOne_apply, inner_smul_right]
  rw [← inner_conj_symm u (ket a), Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq, ket, EuclideanSpace.basisFun_inner]

private theorem columnGram_form {H : Hilbert} {I J : Type} [Fintype I] [Fintype J]
    (T : Op H) (u : I → H.E) (coef : J → I → ℂ) :
    (∑ l, ∑ k, (∑ j, coef j k * conj (coef j l)) * ⟪u l, T (u k)⟫_ℂ).re =
      ∑ j, (⟪∑ l, coef j l • u l, T (∑ k, coef j k • u k)⟫_ℂ).re := by
  rw [← Complex.re_sum]
  apply congrArg Complex.re
  symm
  calc
    _ = ∑ j, ∑ l, ∑ k, (coef j k * conj (coef j l)) * ⟪u l, T (u k)⟫_ℂ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sum, sum_inner]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [inner_smul_left, inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, inner_smul_right]
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm

set_option maxHeartbeats 1100000 in
private theorem oldAdmissionEmbed_count (Q : Plan M A i h d ε C δ) (hR : 0 < R) (π : Path Q.timing)
    (a : OldString Q.radiation) :
    cutNumber (Q.tape.through 120) (oldAdmissionEmbed Q hR π a) = oldNumber Q.radiation a := by
  let e := Finset.equivOfEq (admission_cut_eq_old Q hR)
  apply Fintype.sum_equiv e
  intro j
  have hj : j.val ∈ Q.radiation.old := (admission_cut_eq_old Q hR) ▸ j.property
  change (guideString Q.radiation π a j.val).val = (a (e j)).val
  simp only [guideString, dite_eq_left hj]
  rfl

set_option maxHeartbeats 1550000 in
/-- The complete centered count-excess test is exactly the full-old digit
tail of the admitted body Gram, including its off-lattice occupations. -/
theorem centeredFullOldCountExcess_eq_admitted (V : Run Q r) (π : Path Q.timing) (v : Letters.E) :
    (⟪v, V.inverse.read 0
      (1 - occupiedEffect V.occupiedRead.coords Q.radiation.old
        (occupations Q.radiation.old V.oldReceipt.cap)) v⟫_ℂ).re =
      ∑ j, ∑ a ∈ Finset.univ.filter (fun a => V.oldReceipt.cap < oldNumber Q.radiation a),
        ‖(admittedOldDigitVector V v j).ofLp a‖ ^ 2 := by
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  let L := Q.tape.through 120
  let K := V.occupiedRead.coords
  let N := V.oldReceipt.cap
  let T : Op (Register (CutString L)) := 1 - occupiedProjection (occupations L N)
  let O : Op (OldRegister Q.radiation) := 1 - occupiedProjection (occupations Q.radiation.old N)
  let E := labelIso (oldAdmissionEmbed Q hR π)
  have hcut : (centralCutChannel V 120).pull T = V.inverse.read 0
      (1 - occupiedEffect K Q.radiation.old (occupations Q.radiation.old N)) := by
    rw [centralCutChannel_pull]
    apply congrArg (V.inverse.read 0)
    let C := postChannel (V.read.d.split L).left (inclusionChannel (K.layout L).symm.toLinearIsometry)
    have hC : C.pull T = V.read.d.past 120
        (isometry (V.occupiedRead.coords.layout (Q.tape.through 120)).symm.toLinearIsometry T) := by
      simp only [C, postChannel_pull, inclusion_pull]
      rfl
    rw [← hC, show T = 1 - occupiedProjection (occupations L N) from rfl, map_sub, C.total]
    simp only [C, postChannel_pull, inclusion_pull]
    change 1 - occupiedEffect K L (occupations L N) = _
    rw [show L = Q.radiation.old from admission_cut_eq_old Q hR]
  have htest : isometry E T = O := by
    apply op_ext_ket (ι := OldString Q.radiation)
    intro a b
    rw [show isometry E T = sandwich E.toContinuousLinearMap T from rfl, sandwichEntry]
    change ⟪E (ket a), T (E (ket b))⟫_ℂ = ⟪ket a, O (ket b)⟫_ℂ
    dsimp only [E, T, O]
    rw [occupiedProjection_compl, occupiedProjection_compl, labelIso_ket, labelIso_ket,
      occupiedProjection_ket, occupiedProjection_ket]
    have he (a : OldString Q.radiation) :
        oldAdmissionEmbed Q hR π a ∈ Finset.univ.filter (fun b => N < cutNumber L b) ↔
          a ∈ Finset.univ.filter (fun b => N < cutNumber Q.radiation.old b) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change N < cutNumber (Q.tape.through 120) (oldAdmissionEmbed Q hR π a) ↔ N < oldNumber Q.radiation a
      rw [oldAdmissionEmbed_count Q hR π a]
    by_cases hb : b ∈ Finset.univ.filter (fun b => N < cutNumber Q.radiation.old b)
    · rw [ite_eq_left ((he b).mpr hb), ite_eq_left hb, ket_inner, ket_inner,
        (oldAdmissionEmbed Q hR π).injective.eq_iff]
    · rw [ite_eq_right (fun h => hb ((he b).mp h)), ite_eq_right hb, inner_zero_right, inner_zero_right]
  rw [← hcut, centralAtAdmission_pairing V hR v v T π]
  have hentry (l k : Fin Q.load.old) :
      ⟪centralPrefixGuide V 120 π l, T (centralPrefixGuide V 120 π k)⟫_ℂ =
      ⟪V.inverse.oldInput (ket l), O (V.inverse.oldInput (ket k))⟫_ℂ := by
    rw [oldAdmissionEmbed_column V hR π l, oldAdmissionEmbed_column V hR π k]
    exact (sandwichEntry E.toContinuousLinearMap T _ _).symm.trans
      (congrArg (fun S : Op (OldRegister Q.radiation) =>
        ⟪V.inverse.oldInput (ket l), S (V.inverse.oldInput (ket k))⟫_ℂ) htest)
  simp_rw [hentry]
  rw [columnGram_form O (fun l => V.inverse.oldInput (ket l)) (fun j l => Q.load.coeff v l j 0)]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (⟪admittedOldDigitVector V v j, O (admittedOldDigitVector V v j)⟫_ℂ).re = _
  dsimp only [O]
  rw [occupiedProjection_compl, occupiedProjection_form]
  rfl

set_option maxHeartbeats 1150000 in
/-- Uniform full-old rejection on the projected physical arrivals pays
the centered full-old effect for every logical density. The cap and body
grid are those of the same installed run. -/
theorem centeredFullOldCountExcess_le_of_physicalArrival (V : Run Q r)
    (π : Path Q.timing) (ρ : State Letters) {tail : ℝ}
    (htail : ∀ v : Letters.E, ‖v‖ = 1 →
      ∑ j, ∑ a ∈ Finset.univ.filter (fun a => V.oldReceipt.cap < oldNumber Q.radiation a),
        ‖(physicalArrivalOldDigits V (arrival A i R h v) j).ofLp a‖ ^ 2 ≤ tail) :
    (ρ.read (V.inverse.read 0 (1 - occupiedEffect V.occupiedRead.coords Q.radiation.old
      (occupations Q.radiation.old V.oldReceipt.cap)))).re ≤ (Real.sqrt tail + |δ|) ^ 2 := by
  let T := V.inverse.read 0 (1 - occupiedEffect V.occupiedRead.coords Q.radiation.old
    (occupations Q.radiation.old V.oldReceipt.cap))
  let e := (Real.sqrt tail + |δ|) ^ 2
  have hform (v : Letters.E) : (⟪v, T v⟫_ℂ).re ≤ e * ‖v‖ ^ 2 := by
    by_cases hv : v = 0
    · simp [hv]
    let w := NormedSpace.normalize v
    have hw : ‖w‖ = 1 := NormedSpace.norm_normalize hv
    have hmean : (⟪w, T w⟫_ℂ).re ≤ e := by
      dsimp only [T, e]
      rw [centeredFullOldCountExcess_eq_admitted V π w]
      exact admittedOld_countExcess_le_of_arrival V w hw.le (htail w hw)
    have hvw : (‖v‖ : ℂ) • w = v := by
      rw [Complex.coe_smul, NormedSpace.norm_smul_normalize]
    calc
      _ = ‖v‖ ^ 2 * (⟪w, T w⟫_ℂ).re := by
        conv_lhs => rw [← hvw]
        rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
          ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, ← pow_two]
      _ ≤ _ := (mul_le_mul_of_nonneg_left hmean (sq_nonneg _)).trans_eq (mul_comm _ _)
  exact hasSum_le (fun j => hform (ρ.vec j)) (Complex.hasSum_re (readSum ρ T))
    (by simpa only [mul_one] using ρ.trace_one.mul_left e)

end QG.Scalar.Records
