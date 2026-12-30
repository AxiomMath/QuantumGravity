import QG.Scalar.Fields.Newton.Angular.HighDirectionalGradient
import QG.Scalar.Fields.Newton.Angular.HighWordScale
import QG.Scalar.Geometry.Flow.SpatialPartitions

/-! Estimates for spatial-word terms at the common momentum scale. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel Scattering Canonical.BH.RegularFlow QG.Scalar.Geometry.Dirichlet QG.Scalar.Laboratory
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

private abbrev E := ↥freeSpace

/-- The scalar jets on the charts associated to weak radius `2 * d` and
strong radius `2 * d * R^2`, before recovering the physical gradient. -/
def HighWordChartJets (m : ℕ) (x : E) (f : E → ℝ) (d R C : ℝ) : Prop :=
  let M := 12 * ((m : ℝ) + 1)
  ∀ T : (ℝ × (Fin m → ℝ)) →L[ℝ] E, T (1, 0) = x →
    (∀ z, ‖z‖ ≤ 12 → weakNorm (T z) ≤ M * (2 * d)) →
    (∀ z, ‖z‖ ≤ 12 → ‖T z‖ ≤ M * (2 * d * R ^ 2)) →
    HighDirectionalJets m (1, 0) T (M * (2 * d)) f (C * d ^ 3 * R ^ 2)

private theorem scale_word_jet {m n : ℕ} {x : E} {f : E → ℝ} {d R C : ℝ}
    (hR : 1 ≤ R) (hC : 0 ≤ C)
    (hJet : ∀ n ≤ m + 1, ∀ v : Fin n → E, (∀ j, weakNorm (v j) ≤ 2 * d) →
      ∀ i, (∀ j, j ≠ i → ‖v j‖ ≤ 2 * d * R ^ 2) →
        weakNorm (iteratedFDeriv ℝ n (newtonGradient f) x v) ≤ C * d ^ 2 * R ^ 2)
    (hn : n ≤ m + 1) (ord : Fin n → ℕ) (v : Fin n → E) (i : Fin n)
    (hWeak : ∀ j, weakNorm (v j) ≤ 2 * d * R ^ ord j)
    (hStrong : ∀ j, j ≠ i → ‖v j‖ ≤ 2 * d * R ^ (ord j + 2))
    (hTotal : ∑ j, ord j ≤ m + 1) :
    weakNorm (iteratedFDeriv ℝ n (newtonGradient f) x v) ≤ C * d ^ 2 * R ^ (m + 3) := by
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  let w (j : Fin n) := (R ^ ord j)⁻¹ • v j
  have hw (j : Fin n) : weakNorm (w j) ≤ 2 * d := by
    change weakNorm ((R ^ ord j)⁻¹ • v j) ≤ _
    rw [weakNorm, map_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
    apply (inv_mul_le_iff₀ (pow_pos hR₀ _)).mpr
    change weakNorm (v j) ≤ R ^ ord j * (2 * d)
    rw [mul_comm]
    exact hWeak j
  have hs (j : Fin n) (hj : j ≠ i) : ‖w j‖ ≤ 2 * d * R ^ 2 := by
    change ‖(R ^ ord j)⁻¹ • v j‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    apply (inv_mul_le_iff₀ (pow_pos hR₀ _)).mpr
    refine (hStrong j hj).trans_eq ?_
    rw [pow_add]
    ring
  let D := iteratedFDeriv ℝ n (newtonGradient f) x
  have hv : (fun j => R ^ ord j • w j) = v := by
    funext j
    simp only [w, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hR₀.ne'), one_smul]
  have hScale : D v = R ^ (∑ j, ord j) • D w := by
    calc
      _ = D (fun j => R ^ ord j • w j) := congrArg D hv.symm
      _ = _ := by rw [D.map_smul_univ, Finset.prod_pow_eq_pow_sum]
  change weakNorm (D v) ≤ _
  rw [hScale, weakNorm, map_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ R ^ (∑ j, ord j) * (C * d ^ 2 * R ^ 2) :=
      mul_le_mul_of_nonneg_left (hJet n hn w hw i hs) (by positivity)
    _ = C * d ^ 2 * R ^ ((∑ j, ord j) + 2) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by omega)) (by positivity)

/-- The nonlinear partition terms and the Hessian shift share the same
scaled price. Each block contributes only the power of `R` given by its
spatial order. -/
theorem high_word_terms {m : ℕ} (hm : 6 ≤ m) {y : Amp} (hy : SmoothEnergy y)
    (hd : 0 < xNorm 0 y) {R C : ℝ} (hR : 1 ≤ R) (hC : 0 ≤ C)
    (hWord : ∀ n ≤ m, ∀ a : Fin n → Axis,
      let v := trialStrongPoint (spatialWord_iteratedFDeriv (m := 2) hy a).1
      weakNorm v ≤ 2 * xNorm 0 y * R ^ n ∧
        (n + 2 ≤ m → ‖v‖ ≤ 2 * xNorm 0 y * R ^ (n + 2)))
    {f : E → ℝ} (hf : NewtonKernelPair f) (hG : ContDiff ℝ ∞ (newtonGradient f))
    (hChart : HighWordChartJets m (trialStrongPoint (hy 2)) f (xNorm 0 y) R C) :
    let x := trialStrongPoint (hy 2)
    let V := C * (xNorm 0 y) ^ 2 * R ^ (m + 3)
    (∀ {n : ℕ} (hn : 0 < n), n ≤ m + 1 → ∀ (a : Fin n → Axis) (p : OrderedFinpartition n),
      p ≠ singleBlock hn → weakNorm (iteratedFDeriv ℝ p.length (newtonGradient f) x
        (fun i => trialStrongPoint (spatialWord_iteratedFDeriv (m := 2) hy (a ∘ p.emb i)).1)) ≤ V) ∧
    (∀ {n : ℕ}, n ≤ m → ∀ (a : Fin n → Axis) (j : Axis),
      weakNorm (iteratedFDeriv ℝ 2 (newtonGradient f) x
        ![trialStrongPoint (spatialAxis_smooth 2 j hy).1,
          trialStrongPoint (spatialWord_iteratedFDeriv (m := 2) hy a).1]) ≤ V) := by
  intro x V
  let d := xNorm 0 y
  have hd' : 0 < d := hd
  have hAt := hWord 0 (Nat.zero_le m) (fun j => Fin.elim0 j)
  have hxw : weakNorm x ≤ 2 * d := by
    have h : weakNorm x ≤ 2 * d * R ^ 0 := hAt.1
    rwa [pow_zero, mul_one] at h
  have hx : ‖x‖ ≤ 2 * d * R ^ 2 := hAt.2 (by omega)
  have hPrice : 0 ≤ C * d ^ 3 * R ^ 2 := by positivity
  have hGradient := (high_directional_gradient m hf hG (by positivity : 0 < 2 * d)
    hxw hx hPrice hChart).2
  have hJet (n : ℕ) (hn : n ≤ m + 1) (v : Fin n → E) (hv : ∀ j, weakNorm (v j) ≤ 2 * d)
      (i : Fin n) (hi : ∀ j, j ≠ i → ‖v j‖ ≤ 2 * d * R ^ 2) :
      weakNorm (iteratedFDeriv ℝ n (newtonGradient f) x v) ≤ C * d ^ 2 * R ^ 2 := by
    refine (hGradient n hn v hv i hi).trans ?_
    calc
      _ = (C * d ^ 2 * R ^ 2) / 2 := by field_simp [hd'.ne']
      _ ≤ _ := div_le_self (by positivity) (by norm_num)
  refine ⟨?_, ?_⟩
  · intro n hn hnm a p hp
    obtain ⟨_, i, hBig, hSmall⟩ := nonlinear_block_orders hn p hp
    have hOrder (j : Fin p.length) : p.partSize j ≤ m := by
      by_cases hj : j = i
      · rw [hj]
        omega
      · have := hSmall j hj
        omega
    apply scale_word_jet hR hC hJet (p.length_le.trans hnm) p.partSize _ i
    · intro j
      exact (hWord _ (hOrder j) (a ∘ p.emb j)).1
    · intro j hj
      have h := hSmall j hj
      exact (hWord _ (hOrder j) (a ∘ p.emb j)).2 (by omega)
    · rw [sum_partSize]
      exact hnm
  · intro n hn a j
    let ord : Fin 2 → ℕ := ![1, n]
    let v : Fin 2 → E := ![trialStrongPoint (spatialAxis_smooth 2 j hy).1,
      trialStrongPoint (spatialWord_iteratedFDeriv (m := 2) hy a).1]
    have hAxis := hWord 1 (by omega) (fun _ => j)
    apply scale_word_jet hR hC hJet (by omega : 2 ≤ m + 1) ord v (1 : Fin 2)
    · intro i
      fin_cases i
      · exact hAxis.1
      · exact (hWord n hn a).1
    · intro i hi
      have h : i = 0 := by omega
      subst i
      exact hAxis.2 (by omega)
    · rw [Fin.sum_univ_two]
      change 1 + n ≤ m + 1
      omega

end QG.Scalar.Fields
