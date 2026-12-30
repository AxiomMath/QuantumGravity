import QG.Scalar.Fields.Newton.Angular.HighWordTerms
import QG.Scalar.Geometry.Flow.WordNorm
import QG.Scalar.Laboratory.Newton.Flow.NewtonSpatialChain

/-! Weighted norm bounds for the physical gradient at the common word scale. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel Scattering Geometry.Dirichlet QG.Scalar.Laboratory
open private weakHilbert weakNorm weakNorm_physical
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private scale_word_jet from QG.Scalar.Fields.Newton.Angular.HighWordTerms

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

private abbrev E := ↥freeSpace

/-- With the scalar chart price at the scale determined by `y`, the
physical gradient is quadratic in the highest weighted energy norm. -/
theorem high_word_gradient {m : ℕ} (hm : 6 ≤ m) :
    ∃ D > (0 : ℝ), ∀ {f : E → ℝ}, NewtonKernelPair f →
      ContDiff ℝ ∞ (newtonGradient f) → (∀ b z, f (newtonTranslate b z) = f z) →
      ∀ {y g : Amp} (hy : SmoothEnergy y), 0 < xNorm 0 y →
      ∀ {R C : ℝ}, 1 ≤ R → xNorm 0 y * R ^ m = xNorm m y → 0 ≤ C →
      HighWordChartJets m (trialStrongPoint (hy 2)) f (xNorm 0 y) R C →
      ∀ (hg : SmoothEnergy g),
      trialStrongPoint (hg 2) = newtonGradient f (trialStrongPoint (hy 2)) →
      xNorm m g ≤ D * C * (xNorm m y) ^ 2 := by
  let P (n : ℕ) := (Fintype.card (OrderedFinpartition n) : ℝ)
  let D := (∑ n ∈ Finset.range (m + 1), P n) + 1
  have hP (n : ℕ) : 0 ≤ P n := Nat.cast_nonneg _
  have hSum : 0 ≤ ∑ n ∈ Finset.range (m + 1), P n := Finset.sum_nonneg fun n _ => hP n
  have hD : 1 ≤ D := le_add_of_nonneg_left hSum
  refine ⟨(4 : ℝ) ^ m * D, by positivity, ?_⟩
  intro f hf hG hInvariant y g hy hd R C hR hScale hC hChart hg hgRep
  obtain ⟨R₀, hR₀, hScale₀, _, hWord⟩ := high_word_scale hy (by omega : 1 ≤ m) hd
  have hEq : R₀ = R := by
    apply (pow_left_strictMonoOn₀ (show m ≠ 0 by omega)).injOn
    · exact zero_le_one.trans hR₀
    · exact zero_le_one.trans hR
    · exact mul_left_cancel₀ hd.ne' (hScale₀.trans hScale.symm)
  subst R₀
  obtain ⟨hTerm, _⟩ := high_word_terms hm hy hd hR hC hWord hf hG hChart
  let x := trialStrongPoint (hy 2)
  let d := xNorm 0 y
  let V := C * d ^ 2 * R ^ (m + 3)
  have hd' : 0 < d := hd
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hAt := hWord 0 (Nat.zero_le m) (fun j => Fin.elim0 j)
  have hxw : weakNorm x ≤ 2 * d := by
    have h : weakNorm x ≤ 2 * d * R ^ 0 := hAt.1
    rwa [pow_zero, mul_one] at h
  have hx : ‖x‖ ≤ 2 * d * R ^ 2 := hAt.2 (by omega)
  have hPrice : 0 ≤ C * d ^ 3 * R ^ 2 := by positivity
  obtain ⟨hValue, hGrad⟩ := high_directional_gradient m hf hG (by positivity : 0 < 2 * d)
    hxw hx hPrice hChart
  have hPriceBound : C * d ^ 3 * R ^ 2 / (2 * d) ≤ C * d ^ 2 * R ^ 2 := by
    calc
      _ = (C * d ^ 2 * R ^ 2) / 2 := by field_simp [hd'.ne']
      _ ≤ _ := div_le_self (by positivity) (by norm_num)
  have hJet (n : ℕ) (hn : n ≤ m + 1) (v : Fin n → E) (hv : ∀ j, weakNorm (v j) ≤ 2 * d)
      (i : Fin n) (hi : ∀ j, j ≠ i → ‖v j‖ ≤ 2 * d * R ^ 2) :
      weakNorm (iteratedFDeriv ℝ n (newtonGradient f) x v) ≤ C * d ^ 2 * R ^ 2 :=
    (hGrad n hn v hv i hi).trans hPriceBound
  have hLinear {n : ℕ} (hn : n ≤ m) (a : Fin n → Axis) :
      weakNorm (fderiv ℝ (newtonGradient f) x
        (trialStrongPoint (spatialWord_iteratedFDeriv (m := 2) hy a).1)) ≤ V := by
    let v := trialStrongPoint (spatialWord_iteratedFDeriv (m := 2) hy a).1
    have h := scale_word_jet hR hC hJet (by omega : 1 ≤ m + 1) (fun _ => n) (fun _ => v) 0
      (fun _ => (hWord n hn a).1) (fun j hj => (hj (Fin.eq_zero j)).elim)
      (by simpa only [Fin.sum_univ_one] using hn.trans (Nat.le_succ m))
    simpa only [iteratedFDeriv_one_apply] using h
  have hWords (n : ℕ) (hn : n ≤ m) (a : Fin n → Axis) :
      X 0 (spatialWord a g) ∧ normAmp (spatialWord a g) ≤ D * V := by
    refine ⟨(spatialWord_bound 0 a (hg (0 + n))).1, ?_⟩
    cases n with
    | zero =>
      rw [spatialWord_zero, ← weakNorm_physical (hg 2), hgRep]
      refine (hValue.trans hPriceBound).trans ?_
      have hV' : C * d ^ 2 * R ^ 2 ≤ V :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by omega)) (by positivity)
      exact hV'.trans (le_mul_of_one_le_left hV hD)
    | succ n =>
      let term (p : OrderedFinpartition (n + 1)) : E :=
        iteratedFDeriv ℝ p.length (newtonGradient f) x
          (fun i => trialStrongPoint (spatialWord_iteratedFDeriv (m := 2) hy (a ∘ p.emb i)).1)
      have hOrbit := newton_translate_iteratedFDeriv hg a
      rw [hgRep] at hOrbit
      rw [← weakNorm_physical (spatialWord_iteratedFDeriv (m := 2) hg a).1, ← hOrbit,
        newton_gradient_spatial_chain hf hG hInvariant hy a]
      change ‖weakHilbert (∑ p, term p)‖ ≤ _
      rw [map_sum]
      have hEach (p : OrderedFinpartition (n + 1)) : weakNorm (term p) ≤ V := by
        by_cases hp : p = singleBlock (Nat.succ_pos n)
        · subst p
          change weakNorm (iteratedFDeriv ℝ 1 (newtonGradient f) x
            (fun _ => trialStrongPoint (spatialWord_iteratedFDeriv (m := 2) hy a).1)) ≤ V
          rw [iteratedFDeriv_one_apply]
          exact hLinear hn a
        · exact hTerm (Nat.succ_pos n) (hn.trans (Nat.le_succ m)) a p hp
      have hCount : P (n + 1) ≤ D :=
        (Finset.single_le_sum (fun j _ => hP j)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans (le_add_of_nonneg_right zero_le_one)
      calc
        _ ≤ ∑ p, weakNorm (term p) := norm_sum_le _ _
        _ ≤ ∑ _p : OrderedFinpartition (n + 1), V := Finset.sum_le_sum fun p _ => hEach p
        _ = P (n + 1) * V := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hCount hV
  have hLoss : V ≤ C * (xNorm m y) ^ 2 := by
    dsimp only [V, d]
    calc
      _ ≤ C * (xNorm 0 y) ^ 2 * R ^ (m + m) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by omega)) (by positivity)
      _ = _ := by rw [← hScale, pow_add]; ring
  calc
    xNorm m g ≤ (4 : ℝ) ^ m * (D * V) := (xNorm_bound_of_spatialWord m hWords).2
    _ ≤ (4 : ℝ) ^ m * (D * (C * (xNorm m y) ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLoss (by positivity)) (by positivity)
    _ = _ := by ring

end QG.Scalar.Fields
