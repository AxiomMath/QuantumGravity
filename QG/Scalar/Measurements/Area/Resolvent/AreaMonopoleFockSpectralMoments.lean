import QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockResolventLog
import Mathlib.Algebra.Order.Chebyshev

/-! Fixed positive moments of the original scalar logit occupation law. -/

noncomputable section
open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null
open scoped BigOperators ContDiff SchwartzMap

namespace QG.Scalar.Laboratory

open private angular_derivative angular_continuous angular_memLp lp_sq from
  QG.Scalar.Measurements.Area.Modular.AreaMonopoleInteriorLogitGraphCore
open private physicalEquiv_apply from QG.Scalar.Measurements.Area.Modular.AreaMonopoleInteriorLogitPhysicalTomita

private theorem logit_derivatives (F : 𝓢(ℝ, ℂ)) (k : ℕ) :
    ∃ G : 𝓢(ℝ, ℂ), ∀ p, areaMonopoleLogitTransform G p =
      ((p : ℂ) * Complex.I)^k * areaMonopoleLogitTransform F p := by
  induction k with
  | zero => exact ⟨F, fun _ => by simp⟩
  | succ k ih =>
    obtain ⟨G,hG⟩ := ih
    exact ⟨SchwartzMap.derivCLM ℂ ℂ G, fun p => by rw [angular_derivative, hG, pow_succ]; ring⟩

/-- Every fixed absolute moment of the compact smooth scalar profile is
integrable on the physical logit covariance measure. -/
theorem areaMonopoleLogitTest_integrable_moment (c : Constants)
    (f : AreaMonopoleLogitTest) (k : ℕ) :
    Integrable (fun p => ‖areaMonopoleLogitTestFrequency c f p‖^2 * |2 * Real.pi * p|^k)
      (areaMonopoleLogitMeasure c) := by
  let μ := areaMonopoleLogitMeasure c
  let F : 𝓢(ℝ, ℂ) := (f.2.1.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp f.2.2)
  have hR : Integrable f.1 := f.2.2.continuous.integrable_of_hasCompactSupport f.2.1
  obtain ⟨G,hG⟩ := logit_derivatives F k
  have hFG (L : 𝓢(ℝ, ℂ)) :
      Integrable (fun p => ‖areaMonopoleLogitTransform L p‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (angular_continuous L).aestronglyMeasurable).mp
      ((areaMonopoleLogitTomita_domain c (angular_continuous L).aestronglyMeasurable).mp
        (angular_memLp c L)).1
  have hA : Integrable (fun p => ‖areaMonopoleLogitTransform F p‖^2 * |p|^k) μ := by
    apply ((hFG F).add (hFG G)).mono'
    · exact (((angular_continuous F).norm.pow 2).mul (continuous_abs.pow k)).aestronglyMeasurable
    · filter_upwards with p
      have hp : |p|^k ≤ 1+(|p|^k)^2 := by nlinarith [sq_nonneg (|p|^k-1)]
      rw [Real.norm_of_nonneg (by positivity), Pi.add_apply, hG, norm_mul, norm_pow,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one, mul_pow]
      simpa only [mul_add, add_mul, mul_one, one_mul, mul_comm] using
        mul_le_mul_of_nonneg_left hp (sq_nonneg ‖areaMonopoleLogitTransform F p‖)
  refine (hA.mul_const (|2 * Real.pi|^k)).congr ((areaMonopoleLogitTestFrequency_ae c f).mono
    fun p hp => ?_)
  have hFF : areaMonopoleLogitTransform F p = transform1 f.1 p :=
    areaMonopoleLogitTransform_ofReal hR p
  simp only [hFF, hp, abs_mul, mul_pow]
  ring

/-- A fixed positive absolute moment of the sum of the original occupied
frequencies is bounded by the corresponding one-body moment times the
explicit count factor from Jensen's inequality. -/
theorem areaResolvent_spectralProduct_moment {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] {q ρ : X → ℝ} (hq : Measurable q)
    (hρ : Integrable ρ μ) (hPos : ∀ p, 0 ≤ ρ p) {k : ℕ}
    (hMoment : Integrable (fun p => ρ p * |q p|^(k+1)) μ) (n : ℕ) :
    let μn := Measure.pi (fun _ : Fin (n+1) => μ)
    let F := fun p : Fin (n+1) → X => (∏ i, ρ (p i)) * |∑ i, q (p i)|^(k+1)
    Integrable F μn ∧ (∫ p, F p ∂μn) ≤ ((n+1 : ℕ) : ℝ)^k *
      (((n+1 : ℕ) : ℝ) * (∫ p, ρ p ∂μ)^n * ∫ p, ρ p * |q p|^(k+1) ∂μ) := by
  intro μn F
  have hA := areaResolvent_spectralProduct_firstMoment μ hρ hMoment n
  let G := fun p : Fin (n+1) → X => (∏ i, ρ (p i)) * ∑ i, |q (p i)|^(k+1)
  have hG : Integrable G μn := hA.1
  have hFG (p : Fin (n+1) → X) : F p ≤ ((n+1 : ℕ) : ℝ)^k * G p := by
    have hJ := pow_sum_le_card_mul_sum_pow
      (s := (Finset.univ : Finset (Fin (n+1)))) (f := fun i => |q (p i)|)
      (fun i _ => abs_nonneg (q (p i))) k
    rw [Finset.card_univ, Fintype.card_fin] at hJ
    have hp := (pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) (k+1)).trans hJ
    dsimp only [F,G]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hp (Finset.prod_nonneg fun i _ => hPos _)
  have hF0 (p : Fin (n+1) → X) : 0 ≤ F p := by
    exact mul_nonneg (Finset.prod_nonneg fun i _ => hPos _) (pow_nonneg (abs_nonneg _) _)
  have hFm : AEStronglyMeasurable F μn := by
    have hprod : AEStronglyMeasurable (fun p : Fin (n+1) → X => ∏ i, ρ (p i)) μn := by
      have hprod : AEStronglyMeasurable (∏ i : Fin (n+1), fun p : Fin (n+1) → X => ρ (p i)) μn := by
        apply Finset.aestronglyMeasurable_prod
        intro i _
        exact hρ.aestronglyMeasurable.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval _ i)
      convert hprod using 1
      ext p
      simp
    have hsum : Measurable (fun p : Fin (n+1) → X => ∑ i, q (p i)) :=
      Finset.measurable_sum _ fun i _ => hq.comp (measurable_pi_apply i)
    exact hprod.mul (hsum.abs.pow_const (k+1)).aestronglyMeasurable
  have hInt := (hG.const_mul (((n+1 : ℕ) : ℝ)^k)).mono' hFm
    (ae_of_all _ fun p => by rw [Real.norm_of_nonneg (hF0 p)]; exact hFG p)
  refine ⟨hInt, ?_⟩
  calc
    _ ≤ ∫ p, ((n+1 : ℕ) : ℝ)^k * G p ∂μn :=
      integral_mono hInt (hG.const_mul _) hFG
    _ = _ := by rw [integral_const_mul, hA.2]; ring

/-- The polynomial factor from the product estimate is summable
against the original scalar factorial occupation weights. -/
private theorem factorial_moment_series {m : ℝ} (hm : 0 ≤ m) (k : ℕ) :
    Summable (fun n : ℕ => ((n+1 : ℕ) : ℝ)^k * m^n / n.factorial) := by
  let C := (k.factorial : ℝ) * Real.exp 1
  have hS := (Real.summable_pow_div_factorial (Real.exp 1 * m)).mul_left C
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hS
  have hE := (div_le_iff₀ (show (0 : ℝ) < k.factorial by positivity)).mp
    (Real.pow_div_factorial_le_exp (x := ((n+1 : ℕ) : ℝ)) (by positivity) k)
  rw [Nat.cast_add, Nat.cast_one, Real.exp_add] at hE
  calc
    _ ≤ (Real.exp (n : ℝ) * Real.exp 1 * k.factorial) * m^n / n.factorial := by
      push_cast
      gcongr
    _ = _ := by dsimp only [C]; rw [mul_pow, ← Real.exp_nat_mul, mul_one]; ring

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {H : Harmonics} {I : Band}

/-- The full coherent occupation law on its original scalar covariance
product spaces has each positive absolute frequency moment. -/
theorem areaMonopoleFockSpectral_summable_moment (B : FlatInverse e H I) (t : ℝ)
    (a : AreaMonopoleOneBody B t) (k : ℕ)
    (hMoment : Integrable (fun p => ‖(areaMonopoleLogitPhysicalEquiv B t).symm a p‖^2 *
      |2 * Real.pi * p|^(k+1)) (areaMonopoleLogitMeasure c)) :
    let F := fun n (p : Fin n → ℝ) => areaMonopoleFockSpectralDensity B t a p *
      |areaMonopoleFockFrequency p|^(k+1)
    (∀ n, Integrable (F n) (areaMonopoleFockFrequencyMeasure c n)) ∧
      Summable (fun n => areaMonopoleFockSpectralMass B t n a *
        ∫ p, F n p ∂areaMonopoleFockFrequencyMeasure c n) := by
  intro F
  let v := (areaMonopoleLogitPhysicalEquiv B t).symm a
  let μ := areaMonopoleLogitMeasure c
  let ρ := fun p => ‖v p‖^2
  let q := fun p : ℝ => 2 * Real.pi * p
  let m := ‖a‖^2
  let A := ∫ p, ρ p * |q p|^(k+1) ∂μ
  have hρ : Integrable ρ μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  have hm : ∫ p, ρ p ∂μ = m := by
    have h := lp_sq (Lp.memLp v)
    rw [Lp.toLp_coeFn, (areaMonopoleLogitPhysicalEquiv B t).symm.norm_map a] at h
    exact h.symm
  have hq : Measurable q := by dsimp only [q]; fun_prop
  have hP (n : ℕ) : Integrable (F (n+1)) (areaMonopoleFockFrequencyMeasure c (n+1)) ∧
      (∫ p, F (n+1) p ∂areaMonopoleFockFrequencyMeasure c (n+1)) ≤
        ((n+1 : ℕ) : ℝ)^k * (((n+1 : ℕ) : ℝ) * m^n * A) := by
    unfold F areaMonopoleFockSpectralDensity areaMonopoleFockFrequency
    simpa only [hm, v, ρ, q, A] using
      areaResolvent_spectralProduct_moment μ hq hρ (fun _ => sq_nonneg _) hMoment n
  refine ⟨fun n => ?_, ?_⟩
  · cases n with
    | zero => simp [F, areaMonopoleFockFrequency]
    | succ n => exact (hP n).1
  · apply (summable_nat_add_iff 1).mp
    have hS := (factorial_moment_series (m := m) (sq_nonneg ‖a‖) k).mul_left
      (Real.exp (-m) * A)
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg
      (by unfold areaMonopoleFockSpectralMass; positivity)
      (integral_nonneg fun p => mul_nonneg (Finset.prod_nonneg fun i _ => sq_nonneg _)
        (pow_nonneg (abs_nonneg _) _))) (fun n => ?_) hS
    have hW : 0 ≤ areaMonopoleFockSpectralMass B t (n+1) a := by
      unfold areaMonopoleFockSpectralMass
      positivity
    calc
      _ ≤ areaMonopoleFockSpectralMass B t (n+1) a *
          (((n+1 : ℕ) : ℝ)^k * (((n+1 : ℕ) : ℝ) * m^n * A)) :=
        mul_le_mul_of_nonneg_left (hP n).2 hW
      _ = _ := by
        rw [areaMonopoleFockSpectralMass, Nat.factorial_succ, Nat.cast_mul]
        have hn : ((n+1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
        change Real.exp (-m) / (((n+1 : ℕ) : ℝ) * n.factorial) *
          (((n+1 : ℕ) : ℝ)^k * (((n+1 : ℕ) : ℝ) * m^n * A)) = _
        field_simp

end QG.Scalar.Laboratory
