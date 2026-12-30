import QG.Scalar.Scattering.Trees.Vertices.FastPairEstimate
import QG.Scalar.Scattering.Trees.Vertices.FastPairSource

/-! Uniform bounds after a single nonzero pair division and a pure gauge correction. -/

noncomputable section
open scoped BigOperators Matrix Matrix.Norms.Frobenius
namespace QG.Scalar.Scattering
open ScalarModel

open private jetSeed_eq_zero_of_card_ne_one jetDeDonder_by_weight from
  QG.Scalar.Scattering.Trees.Vertices.FivePropagatorPolynomial

private theorem norm_inverse_mass_mul_le {s C : ℝ} {x : ℂ} (hs : s ≠ 0)
    (hx : ‖x‖ ≤ C * |s|) : ‖((s⁻¹ : ℝ) : ℂ) * x‖ ≤ C := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv]
  calc
    _ ≤ |s|⁻¹ * (C * |s|) := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr (abs_nonneg s))
    _ = C := by rw [mul_comm C, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hs), one_mul]

private theorem norm_pairScalarGradient_le (p q : Index → ℂ) (f g : ℂ) (S : ℝ)
    (hp : ∀ i, ‖p i‖ ≤ 6) (hq : ∀ i, ‖q i‖ ≤ 6) (hfg : ‖f * g‖ ≤ S) (i j : Index) :
    ‖pairScalarGradient p q f g i j‖ ≤ 72 * S := by
  simp only [pairScalarGradient, Matrix.of_apply]
  calc
    _ ≤ ‖(p i * f) * (q j * g)‖ + ‖(q i * g) * (p j * f)‖ := norm_add_le _ _
    _ = (‖p i‖ * ‖q j‖) * ‖f * g‖ + (‖q i‖ * ‖p j‖) * ‖f * g‖ := by
      simp only [norm_mul]
      ring
    _ ≤ (6 * 6) * S + (6 * 6) * S := by
      apply add_le_add
      · exact mul_le_mul (mul_le_mul (hp i) (hq j) (norm_nonneg _) (by norm_num))
          hfg (norm_nonneg _) (by norm_num)
      · exact mul_le_mul (mul_le_mul (hq i) (hp j) (norm_nonneg _) (by norm_num))
          hfg (norm_nonneg _) (by norm_num)
    _ = 72 * S := by ring

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem wardPartial_one_pair (c : Constants) (k : ι → Four) (u : ι → Mode)
    (A : Finset ι) (hA : A.card = 2) :
    wardPartial c k u 1 A =
      ((((squareMass k A)⁻¹ : ℝ) : ℂ) • pairSeedNumerator c k u A) := by
  have h₁ : A.card ≠ 1 := by omega
  simp only [wardPartial, jetPartialTree, pairSeedNumerator, hA, ite_true,
    jetSeed_eq_zero_of_card_ne_one u A h₁, zero_add, wardEuler]
  exact jetDeDonder_by_weight _ _

/-- The divided pair field has a bounded representative modulo a flat metric
gauge, uniformly in the pair mass and in the cutoff parameter. -/
theorem exists_fastPairDivision (ι : Type) [Fintype ι] [DecidableEq ι]
    (c : Constants) (L : ℝ) (hL : 0 ≤ L) :
    ∃ M : ℝ, 6 ≤ M ∧ ∀ (δ : ℝ) (k : ι → Four) (u : ι → Mode),
      FastFiveInputs δ k u → FastPairEstimate c L k u →
      ∀ A : Finset ι, A.card = 2 → squareMass k A ≠ 0 → ∃ b : Index → ℂ,
        let V := wardPartial c k u 1 A + (flatGauge (derivativeMultiplier k A) b, 0)
        (∀ i j, ‖V.1 i j‖ ≤ M) ∧ ‖V.2‖ ≤ M := by
  let v : ℂ := c.vertex
  let α : ℂ := -(2 / v ^ 2)
  let M : ℝ := 6 + ‖v‖ * (‖α‖ * L + 36) + 12 * L
  refine ⟨M, ?_, fun δ k u hU hE A hA hn => ?_⟩
  · dsimp only [M]
    have hmetric : 0 ≤ ‖v‖ * (‖α‖ * L + 36) := by positivity
    linarith
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hA
  let s := squareMass k {a,b}
  let z : ℂ := (s⁻¹ : ℝ)
  let d := derivativeMultiplier k {a,b}
  let p := derivativeMultiplier k {a}
  let q := derivativeMultiplier k {b}
  let H := v • (u a).1
  let K := v • (u b).1
  let f := (u a).2
  let g := (u b).2
  let R := quadraticRicci p q H K
  let T := pairScalarGradient p q f g
  let P := ∑ i, ∑ j, flatRaise H i j * q i * q j
  let Q := ∑ i, ∑ j, flatRaise K i j * p i * p j
  obtain ⟨hP, w, hw⟩ := hE a b hab
  have hQ : ‖Q‖ ≤ L * |s| := by
    simpa only [s, Finset.pair_comm b a] using (hE b a hab.symm).1
  have hp : ‖z * P‖ ≤ L := norm_inverse_mass_mul_le hn hP
  have hq : ‖z * Q‖ ≤ L := norm_inverse_mass_mul_le hn hQ
  have hr (i j : Index) : ‖z * (R + flatGauge d w) i j‖ ≤ L :=
    norm_inverse_mass_mul_le hn (hw i j)
  have ht (i j : Index) : ‖z * T i j‖ ≤ 72 := norm_inverse_mass_mul_le hn
    (norm_pairScalarGradient_le p q f g |s|
      (hU.derivative {a}) (hU.derivative {b}) (hU.product a b hab) i j)
  have hu (l i j) : (u l).1 i j = (u l).1 j i := (hU.screen l).1 i j
  have huu (l) : flatTrace (u l).1 = 0 := (hU.screen l).2.1
  have hm : (pairSeedNumerator c k u {a,b}).1 =
      v • (α • R + (2 : ℂ)⁻¹ • T) :=
    pairSeedNumerator_metric c k u hab (hU.free c) hu huu hU.divergence
  have hsc : (pairSeedNumerator c k u {a,b}).2 = -P * g - Q * f :=
    pairSeedNumerator_scalar c k u hab (hU.free c) hu huu hU.divergence
  let y : Index → ℂ := (z * v * α) • w
  let V := wardPartial c k u 1 {a,b} + (flatGauge d y, 0)
  refine ⟨y, ?_, ?_⟩
  · intro i j
    change ‖V.1 i j‖ ≤ M
    have hgauge : flatGauge d y i j = (z * v * α) * flatGauge d w i j := by
      simp only [flatGauge, y, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hV : V.1 i j = v * (α * (z * (R + flatGauge d w) i j) + (2 : ℂ)⁻¹ * (z * T i j)) := by
      dsimp only [V]
      rw [wardPartial_one_pair c k u {a,b} (Finset.card_pair hab)]
      change ((z • pairSeedNumerator c k u {a,b} + (flatGauge d y, 0)).1 i j) = _
      simp only [Prod.fst_add, Prod.smul_fst, hm, Matrix.smul_apply, Matrix.add_apply,
        smul_eq_mul, hgauge]
      ring
    have hα : ‖α * (z * (R + flatGauge d w) i j)‖ ≤ ‖α‖ * L := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hr i j) (norm_nonneg _)
    have hhalf : ‖(2 : ℂ)⁻¹ * (z * T i j)‖ ≤ 36 := by
      rw [norm_mul, norm_inv, Complex.norm_ofNat]
      calc
        _ ≤ (2 : ℝ)⁻¹ * 72 := mul_le_mul_of_nonneg_left (ht i j) (by norm_num)
        _ = 36 := by norm_num
    rw [hV, norm_mul]
    calc
      _ ≤ ‖v‖ * (‖α‖ * L + 36) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hα hhalf)) (norm_nonneg _)
      _ ≤ M := by dsimp only [M]; linarith
  · change ‖V.2‖ ≤ M
    have hV : V.2 = -(z * P) * g - (z * Q) * f := by
      dsimp only [V]
      rw [wardPartial_one_pair c k u {a,b} (Finset.card_pair hab)]
      change (z • pairSeedNumerator c k u {a,b} + (flatGauge d y, 0)).2 = _
      simp only [Prod.snd_add, Prod.smul_snd, hsc, add_zero, smul_eq_mul]
      ring
    rw [hV]
    calc
      _ ≤ ‖-(z * P) * g‖ + ‖(z * Q) * f‖ := norm_sub_le _ _
      _ = ‖z * P‖ * ‖g‖ + ‖z * Q‖ * ‖f‖ := by simp only [norm_mul, norm_neg]
      _ ≤ L * 6 + L * 6 := add_le_add
        (mul_le_mul hp (hU.scalar b) (norm_nonneg _) hL)
        (mul_le_mul hq (hU.scalar a) (norm_nonneg _) hL)
      _ ≤ M := by
        dsimp only [M]
        have hmetric : 0 ≤ ‖v‖ * (‖α‖ * L + 36) := by positivity
        linarith

end QG.Scalar.Scattering
