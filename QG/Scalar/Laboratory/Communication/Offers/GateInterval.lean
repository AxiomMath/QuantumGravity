import QG.Canonical.ClockSlots
import QG.Scalar.Fields.Reconstruction.StrongSourceODE
import Mathlib.Analysis.Normed.Algebra.Exponential

/-! Exact quiet intervals and full slots of the differentiated gate evolution. -/

noncomputable section

open Set MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate
namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Canonical.Timing
open private real_inner_skew from QG.Scalar.Fields.Reconstruction.StrongSourceODE
open private rate_zero from QG.Canonical.SlotProgress

variable {c : Constants} {x : Realized c} {w : Field x}
  {ι : Type} [Fintype ι] {A : OscFrame w ι} {D : Ordinary A}
  {S ε : ℝ} {y : Means ι} {g : List (Step ι)} {slots : List (ℝ × ℝ)}

/-- The gate component supplied by the comparison uses the original
logarithms and rates, with dimensionless time. -/
def GateDerivative (C : Canonical.Timing.Circle D S ε y g slots)
    (G : ℝ → Unitary x.H x.H) : Prop :=
  ∀ u z, HasDerivAt (fun t => G t z) ((-Complex.I) • (∑ j, C.rate j u • C.K j) (G u z)) u

/-- A rate vanishes on and beyond both faces of its own physical window. -/
theorem circle_rate_zero (C : Canonical.Timing.Circle D S ε y g slots) (i : Fin g.length)
    {t : ℝ} (h : S*t ≤ (C.slot i).1 - (C.slot i).2/2 ∨ (C.slot i).1 + (C.slot i).2/2 ≤ S*t) :
    C.rate i t = 0 := by
  apply rate_zero (C.smooth i)
  intro hInside
  change |S*t - (C.slot i).1| < (C.slot i).2/2 at hInside
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hInside
  rcases h with h | h <;> linarith

/-- When every slot is inactive, the exact gate path is constant on all
columns, including at both bordering faces. -/
theorem gatePart_quiet (C : Canonical.Timing.Circle D S ε y g slots)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G)
    {a b : ℝ} (hab : a ≤ b) (hZero : ∀ t ∈ Icc a b, ∀ i, C.rate i t = 0)
    (z : x.H.E) : G b z = G a z := by
  have hD (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt (fun u => G u z) 0 t := by
    simpa [hZero t ht] using hG t z
  have h : ‖G b z - G a z‖ ≤ 0 * ‖b-a‖ := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hD t ht).hasDerivWithinAt)
    (fun _ _ => by simp) (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (h.trans_eq (zero_mul _)) (norm_nonneg _)))

private theorem gatePart_eq_of_same_derivative {H : Hilbert} (B : Op H)
    (hB : B.adjoint = -B) (rate : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    {F E : ℝ → H.E}
    (hF : ∀ t ∈ Icc a b, HasDerivAt F (rate t • B (F t)) t)
    (hE : ∀ t ∈ Icc a b, HasDerivAt E (rate t • B (E t)) t)
    (hStart : F a = E a) : F b = E b := by
  let : InnerProductSpace ℝ H.E := InnerProductSpace.rclikeToReal ℂ _
  let J (t : ℝ) := F t - E t
  have hD (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt J (rate t • B (J t)) t := by
    simpa only [J, Pi.sub_def, map_sub, smul_sub] using (hF t ht).sub (hE t ht)
  have hN (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt (fun u => ‖J u‖ ^ 2) 0 t := by
    have he : ⟪J t, rate t • B (J t)⟫_ℝ = 0 := by
      rw [real_inner_smul_right, real_inner_eq_re_inner ℂ, real_inner_skew hB, mul_zero]
    simpa only [he, mul_zero] using (hD t ht).norm_sq
  have h : ‖‖J b‖^2 - ‖J a‖^2‖ ≤ 0 * ‖b-a‖ :=
    (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hN t ht).hasDerivWithinAt)
    (fun _ _ => by simp) (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  have hEq := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (h.trans_eq (zero_mul _)) (norm_nonneg _)))
  change ‖F b - E b‖^2 = ‖F a - E a‖^2 at hEq
  rw [hStart, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hEq
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (F b - E b)]))

private theorem gatePart_single_generator (C : Canonical.Timing.Circle D S ε y g slots)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G)
    (i : Fin g.length) {a b : ℝ} (hab : a ≤ b)
    (hOthers : ∀ t ∈ Icc a b, ∀ j ≠ i, C.rate j t = 0) (z : x.H.E)
    (hBefore : progress (C.rate i) a = 0) :
    G b z = actionAt (C.rate i) (C.K i) true b (G a z) := by
  let B : Op x.H := (-Complex.I) • C.K i
  let E (t : ℝ) : Op x.H := NormedSpace.exp (progress (C.rate i) t • B)
  have hExp (t : ℝ) : E t = actionAt (C.rate i) (C.K i) true t := by
    simp only [E, B, actionAt, ite_true, ← Complex.coe_smul, smul_smul]
    rw [mul_comm]
  have hSkew : B.adjoint = -B := by
    change star ((-Complex.I) • C.K i) = -((-Complex.I) • C.K i)
    simp [star_smul, Complex.conj_I, (C.gates i).1.star_eq]
  have hG' (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt (fun u => G u z) (C.rate i t • B (G t z)) t := by
    have he : (∑ j, C.rate j t • C.K j) = C.rate i t • C.K i := by
      apply Finset.sum_eq_single i
      · intro j _ hj
        rw [hOthers t ht j hj, zero_smul]
      · simp
    simpa only [he, B, smul_apply, smul_comm (C.rate i t) (-Complex.I)] using hG t z
  have hE' (t : ℝ) : HasDerivAt (fun u => E u (G a z)) (C.rate i t • B (E t (G a z))) t := by
    have hc := ((C.smooth i).1 0).continuous
    have hp : HasDerivAt (progress (C.rate i)) (C.rate i t) t :=
      intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (-1) t)
        hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    have he : HasDerivAt E (C.rate i t • (B * E t)) t :=
      (hasDerivAt_exp_smul_const' (𝕂 := ℝ) B (progress (C.rate i) t)).scomp t hp
    exact ((ContinuousLinearMap.apply ℂ x.H.E (G a z)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t he
  have hStart : G a z = E a (G a z) := by simp [E, hBefore]
  rw [← hExp]
  exact gatePart_eq_of_same_derivative B hSkew (C.rate i) hab hG' (fun t _ => hE' t) hStart

/-- A full slot applies the gate certified by the circle to the entering
column. The action is exact on arbitrary vectors of the working space. -/
theorem gatePart_fullSlot (C : Canonical.Timing.Circle D S ε y g slots)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) (hS : 0 < S)
    (i : Fin g.length) {a b : ℝ} (ha : a ∈ Icc (-1 : ℝ) 4) (hb : b ∈ Icc (-1 : ℝ) 4)
    (hab : a ≤ b)
    (hBefore : S*a ≤ (C.slot i).1 - (C.slot i).2/2)
    (hAfter : (C.slot i).1 + (C.slot i).2/2 ≤ S*b)
    (hOthers : ∀ t ∈ Icc a b, ∀ j ≠ i, C.rate j t = 0) :
    ∃ V : Unitary x.H x.H, Canonical.Timing.does D V (g.get i) ∧
      NormedSpace.exp ((-Complex.I) • C.K i) = unitaryOp V ∧ ∀ z, G b z = V (G a z) := by
  obtain ⟨_, _, V, hV, hExp, _⟩ := C.gates i
  refine ⟨V, hV, hExp, fun z => ?_⟩
  rw [gatePart_single_generator C hG i hab hOthers z
      (progress_before hS (C.smooth i) ha hBefore),
    actionAt_after _ hS (C.smooth i) hb hAfter, hExp]
  rfl

end QG.Scalar.Measurements.Laboratory
