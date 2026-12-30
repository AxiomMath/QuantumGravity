import QG.Scalar.Scattering.Trees.Vertices.MixedPairSource
import QG.Boson.Symbol
import Mathlib.Analysis.SpecificLimits.Basic

/-! The two high–low symbol tests of the original matter cubic in the
energy coordinates of the frozen shear. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Scattering
open private symbolPrefactor matterSymbol matterSymbol_apply matterCoefficient
  from QG.Boson.Symbol

/-- The real tensor–scalar–scalar coefficient after multiplication
by the output radius, in conserving momentum coordinates. -/
def movingOrderedWaitMatterCoefficient (T : Mat3) (k : Shell 3) (out : Fin 3) : ℝ :=
  ‖k out‖ * mixedPairContraction T (k 1) (k 2) /
    (2 * (∑ j, ‖k j‖) * ∏ j, ‖k j‖)

set_option maxHeartbeats 450000 in
/-- This is the matter summand of the actual normalized cubic symbol,
before the scalar amplitudes and the original Fourier prefactor. -/
theorem movingOrderedWait_matterCoefficient_original (c : Constants) (T : Mat3)
    (k : Shell 3) (out : Fin 3) (hk : ∀ j, k j ≠ 0)
    (z : Fin 3 → Fibre) (hz : ∀ i j, z 0 (tt i j) = (T i j : ℂ)) :
    (‖k out‖ : ℂ) * symbolPrefactor c *
      (((∑ j, ‖k j‖) / (∏ j, ‖k j‖) : ℝ) : ℂ) * matterSymbol k z =
      symbolPrefactor c * (movingOrderedWaitMatterCoefficient T k out : ℂ) *
        z 1 sc * z 2 sc := by
  let r := ∑ j, ‖k j‖
  let d := ∏ j, ‖k j‖
  have hr : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr <|
    (Finset.sum_pos (fun j _ => norm_pos_iff.mpr (hk j)) Finset.univ_nonempty).ne'
  have hd : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr <|
    Finset.prod_ne_zero_iff.mpr fun j _ => norm_ne_zero_iff.mpr (hk j)
  rw [matterSymbol_apply]
  simp only [matterCoefficient, hz, movingOrderedWaitMatterCoefficient,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sum]
  have hContract :
      (∑ i, ∑ j, ((k 1 i / Boson.momentumRadius k : ℝ) : ℂ) *
        ((k 2 j / Boson.momentumRadius k : ℝ) : ℂ) *
        ((T i j : ℂ) * z 1 sc * z 2 sc)) =
      (mixedPairContraction T (k 1) (k 2) : ℂ) / (r : ℂ)^2 * z 1 sc * z 2 sc := by
    change (∑ i, ∑ j, ((k 1 i / r : ℝ) : ℂ) * ((k 2 j / r : ℝ) : ℂ) *
      ((T i j : ℂ) * z 1 sc * z 2 sc)) = _
    unfold mixedPairContraction
    simp only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_mul,
      Finset.sum_div, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    field_simp [hr]
  -- Keep the total radius grouped so the two normalized gradients cancel one radius.
  simp only [← Complex.ofReal_sum, ← Complex.ofReal_div]
  rw [hContract, Complex.ofReal_div]
  push_cast
  simp only [← Complex.ofReal_sum, ← Complex.ofReal_prod]
  change (‖k out‖ : ℂ) * symbolPrefactor c * ((r : ℂ)/(d : ℂ)) *
    (1/2 * ((mixedPairContraction T (k 1) (k 2) : ℂ)/(r : ℂ)^2 * z 1 sc * z 2 sc)) =
    symbolPrefactor c * ((‖k out‖ : ℂ) * (mixedPairContraction T (k 1) (k 2) : ℂ) /
      (2*(r : ℂ)*(d : ℂ))) * z 1 sc * z 2 sc
  field_simp [hr,hd]

private theorem movingOrderedWait_matter_transverse (T : Mat3) (p q : Space3)
    (h : ∀ j, ∑ i, (p+q) i * T i j = 0) :
    mixedPairContraction T p q = -mixedPairContraction T q q := by
  unfold mixedPairContraction
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hj := h j
  simp only [PiLp.add_apply, add_mul,Finset.sum_add_distrib] at hj
  rw [eq_neg_of_add_eq_zero_left hj,neg_mul]

/-- For a high tensor and a low scalar the TT condition turns the two
gradients into the square of the low momentum. After the actual
output-radius conversion the coefficient has a uniform inverse-square
high-frequency bound. -/
theorem movingOrderedWait_matter_highTensor_bound (T : Mat3) (q ν : Space3)
    (hq : q ≠ 0) (hν : ‖ν‖ = 1) {m : ℝ} (hm : ‖q‖ < m)
    (hT : ∀ j, ∑ i, (q + m • ν) i * T i j = 0) (hSym : ∀ i j, T i j = T j i) :
    let k : Shell 3 := ![-(q+m • ν), q, m • ν]
    ‖movingOrderedWaitMatterCoefficient T k 0‖ ≤
      (∑ i, ∑ j, ‖T i j‖) * ‖q‖ / (2*m^2) := by
  intro k
  let p := m • ν
  let z := -(q+p)
  have hq' := norm_pos_iff.mpr hq
  have hm' : 0 < m := hq'.trans hm
  have hp : ‖p‖ = m := by simp [p,norm_smul,abs_of_pos hm',hν]
  have hz : 0 < ‖z‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have hpq : q = -p := eq_neg_of_add_eq_zero_left (neg_eq_zero.mp hz)
    have he : ‖q‖ = m := by rw [hpq,norm_neg,hp]
    exact hm.ne he
  have hConj : mixedPairContraction T q p = mixedPairContraction T p q := by
    unfold mixedPairContraction
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hSym i j]
      ring
  have hTrans : mixedPairContraction T p q = -mixedPairContraction T q q :=
    movingOrderedWait_matter_transverse T p q (by simpa only [add_comm p q] using hT)
  have hEq : movingOrderedWaitMatterCoefficient T k 0 =
      -mixedPairContraction T q q / (2*(‖z‖+‖q‖+m)*‖q‖*m) := by
    simp only [movingOrderedWaitMatterCoefficient, Fin.sum_univ_three, Fin.prod_univ_three,
      k, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    change ‖z‖ * mixedPairContraction T q p / (2*(‖z‖+‖q‖+‖p‖)*(‖z‖*‖q‖*‖p‖)) = _
    rw [hConj,hTrans,hp]
    field_simp
  have hd : 0 < 2 * (‖z‖ + ‖q‖ + m) * ‖q‖ * m := by positivity
  rw [hEq,norm_div,norm_neg,Real.norm_of_nonneg hd.le]
  calc
    _ ≤ ((∑ i, ∑ j, ‖T i j‖) * (‖q‖*‖q‖)) / (2*(‖z‖+‖q‖+m)*‖q‖*m) :=
      div_le_div_of_nonneg_right (mixedPairContraction_norm_le _ _ _) hd.le
    _ = ((∑ i, ∑ j, ‖T i j‖) * ‖q‖) / (2*(‖z‖+‖q‖+m)*m) := by
      field_simp
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (by positivity) (show 0 < 2*m^2 by positivity)
      have h := mul_le_mul_of_nonneg_right (show m ≤ ‖z‖+‖q‖+m by linarith) hm'.le
      nlinarith

/-- With the tensor on the low leg, its transverse contraction with
the two high scalar momenta tends to the even quadratic form of the
unit covector. The error above the low radius is uniform on that sphere. -/
theorem movingOrderedWait_matter_lowTensor_bound (T : Mat3) (q ν : Space3)
    (hq : q ≠ 0) (hν : ‖ν‖ = 1) {m : ℝ} (hm : ‖q‖ < m)
    (hT : ∀ j, ∑ i, q i * T i j = 0) (hSym : ∀ i j, T i j = T j i) :
    let k : Shell 3 := ![q, m • ν, -(q+m • ν)]
    ‖movingOrderedWaitMatterCoefficient T k 2 -
        (-mixedPairContraction T ν ν / (4*‖q‖))‖ ≤ ‖mixedPairContraction T ν ν‖/(2*m) := by
  intro k
  let p := m • ν
  let z := -(q+p)
  let r := ‖q‖+m+‖z‖
  let C := mixedPairContraction T ν ν
  have hq' := norm_pos_iff.mpr hq
  have hm' : 0 < m := hq'.trans hm
  have hp : ‖p‖ = m := by simp [p,norm_smul,abs_of_pos hm',hν]
  have hz : 0 < ‖z‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have hpq : q = -p := eq_neg_of_add_eq_zero_left (neg_eq_zero.mp hz)
    have he : ‖q‖ = m := by rw [hpq,norm_neg,hp]
    exact hm.ne he
  have hr : 0 < r := by dsimp only [r]; positivity
  have hSymp : mixedPairContraction T p z = mixedPairContraction T z p := by
    unfold mixedPairContraction
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hSym i j]
      ring
  have hTrans : mixedPairContraction T z p = -mixedPairContraction T p p := by
    apply movingOrderedWait_matter_transverse
    rw [show z+p = -q by dsimp [z]; abel]
    simp [PiLp.neg_apply, neg_mul,Finset.sum_neg_distrib,hT]
  have hScale : mixedPairContraction T p p = m^2*C := by
    simp only [p,C,mixedPairContraction,PiLp.smul_apply,smul_eq_mul,Finset.mul_sum,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hEq : movingOrderedWaitMatterCoefficient T k 2 = (-C/(2*‖q‖))*(m/r) := by
    simp only [movingOrderedWaitMatterCoefficient, Fin.sum_univ_three, Fin.prod_univ_three, k]
    change ‖z‖ * mixedPairContraction T p z / (2*(‖q‖+‖p‖+‖z‖)*(‖q‖*‖p‖*‖z‖)) = _
    rw [hSymp,hTrans,hScale,hp]
    change ‖z‖ * -(m^2*C) / (2*r*(‖q‖*m*‖z‖)) = _
    field_simp
  have hUpper : ‖z‖ ≤ ‖q‖+m := by simpa only [z,norm_neg,hp] using norm_add_le q p
  have hLower : m ≤ ‖z‖+‖q‖ := by
    have h := norm_sub_le (q+p) q
    rwa [add_sub_cancel_left, hp, ← norm_neg (q+p)] at h
  have hmr : m ≤ r := by dsimp only [r]; linarith
  have hFrac : ‖m/r-1/2‖ ≤ ‖q‖/m := by
    have hquot : m/r-1/2 = (m-‖q‖-‖z‖)/(2*r) := by
      field_simp [hr.ne']
      dsimp only [r]
      ring
    rw [hquot,norm_div,Real.norm_of_nonneg (show 0 ≤ 2*r by positivity)]
    calc
      _ ≤ 2*‖q‖/(2*r) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        rw [Real.norm_eq_abs,abs_le]
        constructor <;> linarith
      _ = ‖q‖/r := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (norm_nonneg _) hm' hmr
  change ‖movingOrderedWaitMatterCoefficient T k 2 - (-C/(4*‖q‖))‖ ≤ _
  rw [hEq,show (-C/(2*‖q‖))*(m/r)-(-C/(4*‖q‖)) = (-C/(2*‖q‖))*(m/r-1/2) by ring,
    norm_mul,norm_div,norm_neg, Real.norm_of_nonneg (show 0 ≤ 2*‖q‖ by positivity)]
  calc
    _ ≤ ‖C‖/(2*‖q‖)*(‖q‖/m) := mul_le_mul_of_nonneg_left hFrac (by positivity)
    _ = _ := by dsimp only [C]; field_simp


end QG.Scalar.Fields
