import QG.ScalarModel.BlackHoles.SpatialGuard
import QG.Scalar.Fields.Occupation.GuardDiagonals
import Mathlib.Analysis.InnerProductSpace.Positive

/-! The diagonal outside-distance term on a bounded rounded-energy sector. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel BH Boson Recognition

variable {H : Hilbert} (S : Sectors H)

private theorem outsideScale_pos (j : ℕ) : 0 < r j := by
  unfold r
  positivity

private theorem leg_nonneg (c : Constants) (k : Space3) : 0 ≤ Guard.leg c k :=
  rounded_nonneg (by unfold frequency Constants.length; positivity)

private theorem outside_nonneg (c : Constants) (j : ℕ) {n : ℕ} (k : Shell n) :
    0 ≤ Guard.outside c j k :=
  div_nonneg (Finset.sum_nonneg fun i _ => by
    split_ifs
    · exact le_rfl
    · exact leg_nonneg c (k i)) (outsideScale_pos j).le

private theorem outside_le (c : Constants) (j : ℕ) {n : ℕ} (k : Shell n) :
    Guard.outside c j k ≤ Guard.A c k / r j := by
  apply div_le_div_of_nonneg_right _ (outsideScale_pos j).le
  exact Finset.sum_le_sum fun i _ => by
    split_ifs
    · exact leg_nonneg c (k i)
    · exact le_rfl

private theorem outside_measurable (c : Constants) (j n : ℕ) :
    Measurable (Guard.outside c j : Shell n → ℝ) := by
  unfold Guard.outside
  apply Measurable.div_const
  apply Finset.univ.measurable_sum
  intro i _
  have hm : Measurable fun k : Shell n => Guard.leg c (k i) :=
    measurable_rounded.comp ((continuous_const.mul continuous_norm).measurable.comp
      (measurable_pi_apply i))
  exact measurable_const.ite (measurableSet_Icc.preimage hm) hm

private def outsideObservable (c : Constants) (j N : ℕ) : ShellObservable ℝ where
  value _ k := if Guard.A c k ≤ (N : ℝ) then Guard.outside c j k else 0
  measurable n := (outside_measurable c j n).ite
    (measurableSet_le (measurable_guardA c n) measurable_const) measurable_const
  perm n σ k := by
    have he : Guard.outside c j (k ∘ σ) = Guard.outside c j k := by
      unfold Guard.outside
      exact congrArg (fun t : ℝ => t / r j) (Equiv.sum_comp σ (fun i =>
        if Guard.leg c (k i) ∈ Guard.spatialBand j then 0 else Guard.leg c (k i)))
    have ha : Guard.A c (k ∘ σ) = Guard.A c k := (roundedObservable c).perm n σ k
    rw [ha, he]

private def outsideSymbol (j N : ℕ) (t : ℝ) : ℂ :=
  (max 0 (min t ((N : ℝ) / r j)) : ℝ)

private theorem outsideSymbol_bb (j N : ℕ) : IsBoundedBorel (outsideSymbol j N) := by
  have hN : 0 ≤ (N : ℝ) / r j := div_nonneg (Nat.cast_nonneg N) (outsideScale_pos j).le
  refine ⟨Complex.continuous_ofReal.measurable.comp
    (measurable_const.max (measurable_id.min measurable_const)), (N : ℝ) / r j, fun t => ?_⟩
  rw [outsideSymbol, Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _)]
  exact max_le hN (min_le_right _ _)

private theorem outsideSymbol_value (c : Constants) (j N : ℕ) {n : ℕ} (k : Shell n) :
    outsideSymbol j N ((outsideObservable c j N).value n k) =
      if Guard.A c k ≤ (N : ℝ) then (Guard.outside c j k : ℂ) else 0 := by
  have hN : 0 ≤ (N : ℝ) / r j := div_nonneg (Nat.cast_nonneg N) (outsideScale_pos j).le
  by_cases hk : Guard.A c k ≤ (N : ℝ)
  · have hbound := (outside_le c j k).trans (div_le_div_of_nonneg_right hk (outsideScale_pos j).le)
    simp [outsideObservable, outsideSymbol, hk, min_eq_left hbound, outside_nonneg c j k]
  · simp [outsideObservable, outsideSymbol, hk, min_eq_left hN]

/-- The projection onto rounded energies at most `N`. -/
def roundedCut (c : Constants) (N : ℕ) : Op H :=
  ((roundedObservable c).spectral S).P (Set.Iic (N : ℝ))

theorem roundedCut_wave (c : Constants) (N : ℕ) (n : ℕ) (v : H.E) :
    ∀ᵐ k ∂volume, S.wave n (roundedCut S c N v) k =
      if Guard.A c k ≤ (N : ℝ) then S.wave n v k else 0 :=
  (roundedObservable c).spectral_event S _ measurableSet_Iic n v

/-- The bounded outside-distance multiplier restricted to rounded energies at most `N`. -/
def outsideDistance (c : Constants) (j N : ℕ) : Op H :=
  ((outsideObservable c j N).spectral S).bounded (outsideSymbol j N)

theorem outsideDistance_wave (c : Constants) (j N n : ℕ) (v : H.E) :
    ∀ᵐ k ∂volume, S.wave n (outsideDistance S c j N v) k =
      if Guard.A c k ≤ (N : ℝ) then (Guard.outside c j k : ℂ) • S.wave n v k else 0 := by
  filter_upwards [(outsideObservable c j N).spectral_bounded S (outsideSymbol_bb j N) n v]
    with k hk
  rw [outsideDistance, hk, outsideSymbol_value]
  split_ifs <;> simp

theorem outsideDistance_positive (c : Constants) (j N : ℕ) :
    (outsideDistance S c j N).IsPositive := by
  let A := (outsideObservable c j N).spectral S
  let f := outsideSymbol j N
  change (A.bounded f).IsPositive
  refine ContinuousLinearMap.isPositive_def'.mpr ⟨?_, fun v => ?_⟩
  · change (A.bounded f).adjoint = A.bounded f
    rw [boundedAdj A (outsideSymbol_bb j N), show star f = f by ext t; simp [f, outsideSymbol]]
  · change 0 ≤ RCLike.re (K := ℂ) ⟪A.bounded f v, v⟫_ℂ
    rw [inner_re_symm (𝕜 := ℂ), boundedDiag A (outsideSymbol_bb j N)]
    change 0 ≤ (∫ t, (↑(max 0 (min t ((N : ℝ) / r j))) : ℂ) ∂A.law v).re
    rw [integral_complex_ofReal, Complex.ofReal_re]
    exact integral_nonneg fun _ => le_max_left _ _

/-- On a vector fixed by the rounded cutoff, the quadratic form is the sum of the
uncut outside-distance integrals over occupations. -/
theorem outsideDistance_hasSum (c : Constants) (j N : ℕ) (v : H.E)
    (hv : roundedCut S c N v = v) :
    HasSum (fun n => ∫ k : Shell n, Guard.outside c j k * ∑ l, ‖S.wave n v k l‖ ^ 2)
      (⟪v, outsideDistance S c j N v⟫_ℂ).re := by
  refine (Complex.hasSum_re (S.inner v (outsideDistance S c j N v))).congr_fun fun n => ?_
  have hcut := roundedCut_wave S c N n v
  rw [hv] at hcut
  have hw : ∀ᵐ k ∂volume, S.wave n (outsideDistance S c j N v) k =
      (Guard.outside c j k : ℂ) • S.wave n v k := by
    filter_upwards [outsideDistance_wave S c j N n v, hcut] with k hk hkv
    by_cases h : Guard.A c k ≤ (N : ℝ)
    · simpa only [ite_eq_left h] using hk
    · have hz : S.wave n v k = 0 := by simpa only [ite_eq_right h] using hkv
      simp [hk, h, hz]
  have he : sectorInner (S.wave n v) (S.wave n (outsideDistance S c j N v)) =
      ∫ k, (↑(Guard.outside c j k * ∑ l, ‖S.wave n v k l‖ ^ 2) : ℂ) := by
    apply integral_congr_ae
    filter_upwards [hw] with k hk
    rw [hk, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, Complex.conj_mul', Complex.ofReal_pow]
  rw [he, integral_complex_ofReal, Complex.ofReal_re]

theorem outsideDistance_consistent (c : Constants) (j : ℕ) {N M : ℕ} (hNM : N ≤ M) :
    outsideDistance S c j M * roundedCut S c N = outsideDistance S c j N := by
  apply ContinuousLinearMap.ext
  intro v
  apply S.ext
  intro n
  filter_upwards [outsideDistance_wave S c j M n (roundedCut S c N v),
    roundedCut_wave S c N n v, outsideDistance_wave S c j N n v] with k hM hcut hN
  simp only [mul_apply_eq_comp, hM, hcut, hN]
  by_cases hk : Guard.A c k ≤ (N : ℝ)
  · simp [hk, hk.trans (Nat.cast_le.mpr hNM)]
  · simp [hk]

theorem outsideDistance_commute (c : Constants) (j N : ℕ) {X : Type} [MeasurableSpace X]
    (A : ShellObservable X) {B : Set X} (hB : MeasurableSet B) :
    Commute (outsideDistance S c j N) ((A.spectral S).P B) := by
  apply ContinuousLinearMap.ext
  intro v
  apply S.ext
  intro n
  filter_upwards [outsideDistance_wave S c j N n ((A.spectral S).P B v),
    A.spectral_event S B hB n (outsideDistance S c j N v),
    outsideDistance_wave S c j N n v, A.spectral_event S B hB n v] with k hL hR hout hproj
  simp only [mul_apply_eq_comp, hL, hR, hout, hproj]
  split_ifs <;> simp

theorem outsideDistance_commute_rounded (c : Constants) (j N : ℕ) {B : Set ℝ}
    (hB : MeasurableSet B) :
    Commute (outsideDistance S c j N) (((roundedObservable c).spectral S).P B) :=
  outsideDistance_commute S c j N (roundedObservable c) hB

theorem outsideDistance_commute_number (c : Constants) (j N : ℕ) {B : Set ℝ}
    (hB : MeasurableSet B) :
    Commute (outsideDistance S c j N) ((S.fock c.hbar).number.P B) :=
  outsideDistance_commute S c j N ShellObservable.number hB

end QG.Scalar.Fields
