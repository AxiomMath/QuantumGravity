import QG.Recognition.Uniform
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! Obtain genuine contractions from a uniformly bounded strong-star comparison. -/

noncomputable section
open Filter Set
open scoped Topology
namespace QG.Scalar.Laboratory.MarkedDensity
open QG.ScalarModel QG.Recognition

variable {H : Hilbert}

private def clipSymbol (t : ℝ) : ℝ := (Real.sqrt (max 1 t))⁻¹

private theorem clipSymbol_continuous : Continuous clipSymbol :=
  (Real.continuous_sqrt.comp (continuous_const.max continuous_id)).inv₀ fun t =>
    (Real.sqrt_pos_of_pos (zero_lt_one.trans_le (le_max_left (1 : ℝ) t))).ne'

private def clipped (A : Op H) : Op H :=
  A * cfc clipSymbol (star A * A)

private theorem clipped_norm_le (A : Op H) : ‖clipped A‖ ≤ 1 := by
  let B := star A * A
  have hstar : star (cfc clipSymbol B) = cfc clipSymbol B :=
    (cfc_star clipSymbol B).symm
  have hsq : star (clipped A) * clipped A =
      cfc (fun x => clipSymbol x * x * clipSymbol x) B := by
    unfold clipped
    change star (A * cfc clipSymbol B) * (A * cfc clipSymbol B) = _
    rw [star_mul, hstar, ← mul_assoc, mul_assoc (cfc clipSymbol B) (star A) A]
    change cfc clipSymbol B * B * cfc clipSymbol B = _
    symm
    calc
      _ = cfc (clipSymbol * id) B * cfc clipSymbol B :=
        cfc_mul (clipSymbol * id) clipSymbol B
          (clipSymbol_continuous.mul continuous_id).continuousOn clipSymbol_continuous.continuousOn
      _ = (cfc clipSymbol B * cfc id B) * cfc clipSymbol B := by
        congr 1
        exact cfc_mul clipSymbol id B clipSymbol_continuous.continuousOn continuousOn_id
      _ = _ := by rw [cfc_id ℝ B (IsSelfAdjoint.star_mul_self A)]
  have hb : ‖star (clipped A) * clipped A‖ ≤ 1 := by
    rw [hsq]
    apply norm_cfc_le zero_le_one
    intro t ht
    have ht₀ : 0 ≤ t := spectrum_nonneg_of_nonneg (star_mul_self_nonneg A) ht
    have hm : 0 < max 1 t := zero_lt_one.trans_le (le_max_left _ _)
    have hp : clipSymbol t * t * clipSymbol t = t / max 1 t := by
      calc
        _ = t * ((Real.sqrt (max 1 t)) ^ 2)⁻¹ := by
          simp only [clipSymbol]
          ring
        _ = _ := by rw [Real.sq_sqrt hm.le, div_eq_mul_inv]
    rw [hp, Real.norm_of_nonneg (div_nonneg ht₀ hm.le)]
    exact (div_le_one₀ hm).mpr (le_max_right _ _)
  rw [CStarRing.norm_star_mul_self] at hb
  nlinarith [norm_nonneg (clipped A)]

private theorem clipped_eq [Nontrivial H.E] (A : Op H) (hA : ‖A‖ ≤ 1) : clipped A = A := by
  unfold clipped
  have hc : cfc clipSymbol (star A * A) = cfc (fun _ : ℝ => 1) (star A * A) := by
    apply cfc_congr
    intro t ht
    have hnorm : ‖t‖ ≤ ‖star A * A‖ := spectrum.norm_le_norm_of_mem ht
    rw [CStarRing.norm_star_mul_self] at hnorm
    have ht₁ : t ≤ 1 := (Real.le_norm_self t).trans (hnorm.trans
      ((mul_le_of_le_one_left (norm_nonneg A) hA).trans hA))
    simp [clipSymbol, max_eq_left ht₁]
  rw [hc, cfc_const_one ℝ _ (IsSelfAdjoint.star_mul_self A), mul_one]

private theorem approx_clipped [Nontrivial H.E] (p : Polynomial ℝ) {M δ : ℝ}
    (hδ : 0 ≤ δ) (hp : ∀ x ∈ Icc 0 (M * M), |p.eval x - clipSymbol x| ≤ δ)
    (A : Op H) (hA : ‖A‖ ≤ M) :
    ‖A * Polynomial.aeval (star A * A) p - clipped A‖ ≤ M * δ := by
  let B := star A * A
  have h : ‖Polynomial.aeval B p - cfc clipSymbol B‖ ≤ δ := by
    rw [← cfc_polynomial p B (IsSelfAdjoint.star_mul_self A),
      ← cfc_sub p.eval clipSymbol B p.continuous.continuousOn clipSymbol_continuous.continuousOn]
    apply norm_cfc_le hδ
    intro x hx
    have hx₀ : 0 ≤ x := spectrum_nonneg_of_nonneg (star_mul_self_nonneg A) hx
    have hnorm : ‖x‖ ≤ ‖B‖ := spectrum.norm_le_norm_of_mem hx
    change ‖x‖ ≤ ‖star A * A‖ at hnorm
    rw [CStarRing.norm_star_mul_self] at hnorm
    exact hp x ⟨hx₀, (Real.le_norm_self x).trans
      (hnorm.trans (mul_le_mul hA hA (norm_nonneg A) ((norm_nonneg A).trans hA)))⟩
  change ‖A * Polynomial.aeval B p - A * cfc clipSymbol B‖ ≤ M * δ
  rw [← mul_sub]
  exact (norm_mul_le _ _).trans (mul_le_mul hA h (norm_nonneg _) ((norm_nonneg A).trans hA))

private theorem strong_mul {ι : Type} {l : Filter ι}
    {A B : ι → Op H} {X Y : Op H} {M : ℝ} (hA : ∀ i, ‖A i‖ ≤ M)
    (ha : ∀ v, Tendsto (fun i => A i v) l (𝓝 (X v)))
    (hb : ∀ v, Tendsto (fun i => B i v) l (𝓝 (Y v))) (v : H.E) :
    Tendsto (fun i => (A i * B i) v) l (𝓝 ((X * Y) v)) :=
  movingInput hA ha (hb v)

private theorem strong_aeval {ι : Type} {l : Filter ι}
    {A : ι → Op H} {X : Op H} {M : ℝ} (hA : ∀ i, ‖A i‖ ≤ M)
    (ha : ∀ v, Tendsto (fun i => A i v) l (𝓝 (X v))) (p : Polynomial ℝ) :
    ∀ v, Tendsto (fun i => Polynomial.aeval (A i) p v) l
      (𝓝 (Polynomial.aeval X p v)) := by
  have hpow (n : ℕ) (v : H.E) :
      Tendsto (fun i => (A i ^ n) v) l (𝓝 ((X ^ n) v)) := by
    induction n generalizing v with
    | zero => simpa using (tendsto_const_nhds : Tendsto (fun _ : ι => v) l (𝓝 v))
    | succ n ih =>
      simp only [pow_succ']
      exact strong_mul hA ha ih v
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    intro v
    simp only [map_add, add_apply]
    exact (hp v).add (hr v)
  | monomial n c =>
    intro v
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, smul_apply]
    exact (hpow n v).const_smul c

private theorem aeval_mem_of_mem (S : StarSubalgebra ℂ (Op H)) {A : Op H}
    (hA : A ∈ S) (p : Polynomial ℝ) : Polynomial.aeval A p ∈ S := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr => exact map_add (Polynomial.aeval A) p r ▸ S.add_mem hp hr
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact S.smul_mem (S.pow_mem hA n) (c : ℂ)

/-- Locally approximate a contraction by contractions from the same
star algebra. The bound on the starting strong-star net can be arbitrary. -/
theorem unitApprox_of_boundedStrongStar (S : StarSubalgebra ℂ (Op H))
    {ι : Type} {l : Filter ι} [l.NeBot] (A : ι → Op H) (T : Op H)
    {M : ℝ} (hM : 1 ≤ M) (hT : ‖T‖ ≤ 1)
    (hA : ∀ i, A i ∈ S) (hAb : ∀ i, ‖A i‖ ≤ M)
    (h : ∀ v, Tendsto (fun i => A i v) l (𝓝 (T v)))
    (hstar : ∀ v, Tendsto (fun i => star (A i) v) l (𝓝 (star T v)))
    (s : Finset H.E) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ S, ‖U‖ ≤ 1 ∧ ∀ v ∈ s, ‖U v - T v‖ < ε := by
  rcases subsingleton_or_nontrivial H.E with hsub | hnon
  · let := hsub
    refine ⟨0, S.zero_mem, by simp, fun v _ => ?_⟩
    rw [Subsingleton.elim ((0 : Op H) v - T v) (0 : H.E), norm_zero]
    exact hε
  let := hnon
  let C := 1 + ∑ v ∈ s, ‖v‖
  have hC : 0 < C := by positivity
  have hMv : 0 < M := zero_lt_one.trans_le hM
  let δ := ε / (4 * M * C)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 (M * M)
    clipSymbol clipSymbol_continuous.continuousOn δ hδ
  let B := fun i => A i * Polynomial.aeval (star (A i) * A i) p
  let V := T * Polynomial.aeval (star T * T) p
  have hb (v : H.E) : Tendsto (fun i => B i v) l (𝓝 (V v)) := by
    apply strong_mul hAb h
    apply strong_aeval (M := M * M)
    · intro i
      rw [CStarRing.norm_star_mul_self]
      exact mul_le_mul (hAb i) (hAb i) (norm_nonneg _) hMv.le
    · exact strong_mul (fun i => by simpa only [norm_star] using hAb i) hstar h
  have hev : ∀ᶠ i in l, ∀ v ∈ s, ‖B i v - V v‖ < ε / 2 := by
    rw [Filter.eventually_all_finset]
    intro v _
    simpa only [dist_eq_norm] using (hb v).eventually (Metric.ball_mem_nhds _ (half_pos hε))
  obtain ⟨i, hi⟩ := hev.exists
  have hclose := approx_clipped p hδ.le (fun x hx => (hp x hx).le) (A i) (hAb i)
  have hV := approx_clipped p hδ.le (fun x hx => (hp x hx).le) T (hT.trans hM)
  rw [clipped_eq T hT] at hV
  have hBi : ‖B i‖ ≤ 1 + M * δ := by
    rw [← sub_add_cancel (B i) (clipped (A i))]
    exact (norm_add_le _ _).trans (by linarith [clipped_norm_le (A i)])
  let k := (1 + M * δ)⁻¹
  have hk₀ : 0 < k := inv_pos.mpr (by positivity)
  have hk₁ : k ≤ 1 := (inv_le_one₀ (by positivity)).mpr (le_add_of_nonneg_right (by positivity))
  have hkerror : 1 - k ≤ M * δ := by
    have he : k * (1 + M * δ) = 1 := inv_mul_cancel₀ (by positivity)
    calc
      1 - k = k * (M * δ) := by linarith
      _ ≤ M * δ := mul_le_of_le_one_left (by positivity) hk₁
  refine ⟨(k : ℂ) • B i, S.smul_mem (S.mul_mem (hA i)
    (aeval_mem_of_mem S (S.mul_mem (S.star_mem' (hA i)) (hA i)) p)) _, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hk₀.le]
    exact (mul_le_mul_of_nonneg_left hBi hk₀.le).trans_eq (inv_mul_cancel₀ (by positivity))
  intro v hv
  have hvC : ‖v‖ ≤ C := by
    have hs := Finset.single_le_sum (f := fun v : H.E => ‖v‖) (fun v _ => norm_nonneg v) hv
    linarith
  have hTv : ‖T v‖ ≤ ‖v‖ := by
    simpa only [one_mul] using T.le_of_opNorm_le hT v
  have hfactor : M * δ * C = ε / 4 := by
    dsimp [δ]
    field_simp
  change ‖(k : ℂ) • B i v - T v‖ < ε
  rw [show (k : ℂ) • B i v - T v = (k : ℂ) • (B i v - V v) +
      (k : ℂ) • (V v - T v) + (((k - 1 : ℝ) : ℂ) • T v) by
    simp only [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, smul_sub, one_smul]
    abel]
  have h₁ : ‖(k : ℂ) • (B i v - V v)‖ < ε / 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hk₀.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hk₁).trans_lt (hi v hv)
  have h₂ : ‖(k : ℂ) • (V v - T v)‖ ≤ ε / 4 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hk₀.le, ← sub_apply]
    exact (mul_le_of_le_one_left (norm_nonneg _) hk₁).trans
      (((V - T).le_of_opNorm_le hV v).trans
        ((mul_le_mul_of_nonneg_left hvC (by positivity)).trans_eq hfactor))
  have h₃ : ‖((k - 1 : ℝ) : ℂ) • T v‖ ≤ ε / 4 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonpos (sub_nonpos.mpr hk₁), neg_sub]
    exact (mul_le_mul hkerror (hTv.trans hvC) (norm_nonneg _) (by positivity)).trans_eq hfactor
  calc
    _ ≤ ‖(k : ℂ) • (B i v - V v)‖ + ‖(k : ℂ) • (V v - T v)‖ +
        ‖((k - 1 : ℝ) : ℂ) • T v‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < ε := by linarith

end QG.Scalar.Laboratory.MarkedDensity
