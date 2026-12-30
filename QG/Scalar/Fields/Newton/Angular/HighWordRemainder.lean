import QG.Scalar.Fields.Newton.Angular.HighWordTerms
import QG.Scalar.Laboratory.Newton.Flow.NewtonLinearizedWord

/-! Quadratic tame bounds for the spatial Hamiltonian remainder. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel Scattering Geometry.Dirichlet QG.Scalar.Laboratory
open private weakHilbert weakNorm weakNorm_physical
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

private abbrev E := ↥freeSpace

/-- The chart prices at the scale determined by the zeroth and highest
energy norms give a quadratic bound on the differentiated remainder. -/
theorem high_word_remainder {m : ℕ} (hm : 6 ≤ m) :
    ∃ D > (0 : ℝ), ∀ {f : E → ℝ}, NewtonKernelPair f →
      ContDiff ℝ ∞ (newtonGradient f) → (∀ b z, f (newtonTranslate b z) = f z) →
      ∀ {y g l : Amp} (hy : SmoothEnergy y), 0 < xNorm 0 y →
      ∀ {R C : ℝ}, 1 ≤ R → xNorm 0 y * R ^ m = xNorm m y → 0 ≤ C →
      HighWordChartJets m (trialStrongPoint (hy 2)) f (xNorm 0 y) R C →
      ∀ (hg : SmoothEnergy g) (hl : SmoothEnergy l),
      trialStrongPoint (hg 2) = newtonGradient f (trialStrongPoint (hy 2)) →
      ∀ {n : ℕ}, n ≤ m → ∀ a : Fin n → Axis,
      trialStrongPoint (hl 2) = fderiv ℝ (newtonGradient f) (trialStrongPoint (hy 2))
        (trialStrongPoint (spatialWord_iteratedFDeriv (m := 2) hy a).1) →
      normAmp (vectorField (spatialWord a g - l)) ≤ D * C * (xNorm m y) ^ 2 := by
  let P (n : ℕ) := (Fintype.card (OrderedFinpartition (n + 1)) : ℝ)
  let D := (∑ n ∈ Finset.range (m + 1), P n) + 1
  have hP (n : ℕ) : 0 ≤ P n := Nat.cast_nonneg _
  have hD : 0 < D := add_pos_of_nonneg_of_pos (Finset.sum_nonneg (fun n _ => hP n)) zero_lt_one
  refine ⟨3 * D, mul_pos (by norm_num) hD, ?_⟩
  intro f hf hG hInvariant y g l hy hd R C hR hScale hC hChart hg hl hgRep n hn a hlRep
  obtain ⟨R₀, hR₀, hScale₀, _, hWord⟩ := high_word_scale hy (by omega : 1 ≤ m) hd
  have hEq : R₀ = R := by
    apply (pow_left_strictMonoOn₀ (show m ≠ 0 by omega)).injOn
    · exact zero_le_one.trans hR₀
    · exact zero_le_one.trans hR
    · exact mul_left_cancel₀ hd.ne' (hScale₀.trans hScale.symm)
  subst R₀
  obtain ⟨hTerm, hShift⟩ := high_word_terms hm hy hd hR hC hWord hf hG hChart
  let x := trialStrongPoint (hy 2)
  let V := C * (xNorm 0 y) ^ 2 * R ^ (m + 3)
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hLoss : V ≤ C * (xNorm m y) ^ 2 := by
    dsimp only [V]
    calc
      _ ≤ C * (xNorm 0 y) ^ 2 * R ^ (m + m) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by omega)) (by positivity)
      _ = _ := by rw [← hScale, pow_add]; ring
  let hDiff : SmoothEnergy (spatialWord a g - l) := fun k =>
    x_sub (spatialWord_bound k a (hg (k + n))).1 (hl k)
  let U (j : Axis) :=
    iteratedFDeriv ℝ (n + 1) (fun b => newtonTranslate b (newtonGradient f x)) 0
        (axis ∘ Fin.cons j a) -
      fderiv ℝ (newtonGradient f) x
        (trialStrongPoint (spatialWord_iteratedFDeriv (m := 2) hy (Fin.cons j a)).1)
  let W (j : Axis) := iteratedFDeriv ℝ 2 (newtonGradient f) x
    ![trialStrongPoint (spatialAxis_smooth 2 j hy).1,
      trialStrongPoint (spatialWord_iteratedFDeriv (m := 2) hy a).1]
  have hComm (j : Axis) : weakNorm (U j) ≤ P n * V := by
    let s := Finset.univ.erase (singleBlock (Nat.succ_pos n))
    let term (p : OrderedFinpartition (n + 1)) : E :=
      iteratedFDeriv ℝ p.length (newtonGradient f) x
        (fun i => trialStrongPoint
          (spatialWord_iteratedFDeriv (m := 2) hy ((Fin.cons j a) ∘ p.emb i)).1)
    dsimp only [U]
    rw [newton_gradient_spatial_remainder hf hG hInvariant hy (Nat.succ_pos n) (Fin.cons j a)]
    change ‖weakHilbert (∑ p ∈ s, term p)‖ ≤ _
    rw [map_sum]
    calc
      _ ≤ ∑ p ∈ s, weakNorm (term p) := norm_sum_le _ _
      _ ≤ ∑ _p ∈ s, V := Finset.sum_le_sum fun p hp =>
        hTerm (Nat.succ_pos n) (Nat.succ_le_succ hn) (Fin.cons j a) p (Finset.mem_erase.mp hp).1
      _ = (s.card : ℝ) * V := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hV
        change (s.card : ℝ) ≤ (Fintype.card (OrderedFinpartition (n + 1)) : ℝ)
        exact_mod_cast Finset.card_le_univ s
  have hAxis (j : Axis) : xNorm 0 (spatialAxis j (spatialWord a g - l)) ≤ (P n + 1) * V := by
    have hAxisEq : trialStrongPoint (spatialAxis_smooth 2 j hDiff).1 = U j - W j :=
      newton_word_remainder_axis hf hG hInvariant hy hg hl hgRep a hlRep j
    rw [xNorm_zero_eq_normAmp, ← weakNorm_physical (spatialAxis_smooth 2 j hDiff).1, hAxisEq]
    calc
      _ ≤ weakNorm (U j) + weakNorm (W j) := by
        change ‖weakHilbert (U j - W j)‖ ≤ _
        rw [map_sub]
        exact norm_sub_le _ _
      _ ≤ P n * V + V := add_le_add (hComm j) (hShift hn a j)
      _ = _ := by ring
  have hPart : P n + 1 ≤ D :=
    add_le_add_left (Finset.single_le_sum (fun n _ => hP n)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))) 1
  have hVector := (vectorField_bound_of_spatial 0 (fun j => (spatialAxis_smooth 0 j hDiff).1)).2
  rw [← xNorm_zero_eq_normAmp]
  refine hVector.trans ?_
  calc
    _ ≤ ∑ _j : Axis, D * V := Finset.sum_le_sum fun j _ =>
      (hAxis j).trans (mul_le_mul_of_nonneg_right hPart hV)
    _ = 3 * D * V := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, show Fintype.card Axis = 3 by rfl]
      push_cast
      ring
    _ ≤ 3 * D * (C * (xNorm m y) ^ 2) := mul_le_mul_of_nonneg_left hLoss (by positivity)
    _ = _ := by ring

end QG.Scalar.Fields
