import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerAnnularJets
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerComovingScales
import Mathlib.Data.Nat.Choose.Sum

/-! Uniform Cartesian derivatives of the normalized copy-false marker. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open scoped ContDiff

namespace QG.Scalar.Laboratory

open QG.Scalar.Binding.PressureFillingMomentumBump
open private markerRadial_smooth from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerSmooth
private def legChart (i : Fin 3) : OneDateMarkerCartesian →L[ℝ] Space3 :=
  (ContinuousLinearMap.proj i).comp oneDateMarkerCartesianChart.toContinuousLinearMap

private def totalChart : OneDateMarkerCartesian →L[ℝ] Space3 :=
  ∑ i, legChart i

private theorem legChart_apply (i : Fin 3) (p : OneDateMarkerCartesian) :
    legChart i p = oneDateMarkerCartesianChart p i := rfl

private theorem totalChart_apply (p : OneDateMarkerCartesian) :
    totalChart p = ∑ i, oneDateMarkerCartesianChart p i := by
  simp [totalChart, legChart_apply]

private theorem marker_comp_bound {f : Space3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (g : OneDateMarkerCartesian →L[ℝ] Space3) {m j : ℕ} (hj : j ≤ m)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 1 ≤ D) (hg : ‖g‖ ≤ D)
    (h : ∀ q, ‖iteratedFDeriv ℝ j f q‖ ≤ C) (p : OneDateMarkerCartesian) :
    ‖iteratedFDeriv ℝ j (f ∘ g) p‖ ≤ C * D ^ m := by
  rw [g.iteratedFDeriv_comp_right hf p (by exact_mod_cast le_top)]
  calc
    _ ≤ ‖iteratedFDeriv ℝ j f (g p)‖ * ∏ _ : Fin j, ‖g‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ C * D ^ j := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul (h _) (pow_le_pow_left₀ (norm_nonneg _) hg _) (by positivity) hC
    _ ≤ C * D ^ m := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD hj) hC

private theorem marker_mul_bound {f g : OneDateMarkerCartesian → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {m : ℕ} {C D r : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hr : 0 ≤ r) (p : OneDateMarkerCartesian)
    (hF : ∀ j ≤ m, ‖iteratedFDeriv ℝ j f p‖ ≤ C * r ^ j)
    (hG : ∀ j ≤ m, ‖iteratedFDeriv ℝ j g p‖ ≤ D * r ^ j)
    (j : ℕ) (hj : j ≤ m) :
    ‖iteratedFDeriv ℝ j (fun z => f z * g z) p‖ ≤ 2 ^ m * C * D * r ^ j := by
  calc
    _ ≤ _ := norm_iteratedFDeriv_mul_le hf hg p (by exact_mod_cast le_top)
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * C * D * r ^ j := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hij : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      calc
        _ ≤ (j.choose i : ℝ) * (C * r ^ i) * (D * r ^ (j - i)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hF i (hij.trans hj)) (by positivity))
            (hG (j-i) ((Nat.sub_le j i).trans hj)) (norm_nonneg _) (by positivity)
        _ = _ := by
          rw [show r ^ j = r ^ i * r ^ (j - i) by rw [← pow_add, show i + (j - i) = j by omega]]
          ring
    _ = (2 : ℝ) ^ j * C * D * r ^ j := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
        ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow]
      norm_num
    _ ≤ _ := by gcongr; norm_num

/-- The Cartesian Fréchet derivatives of each fixed order of the exact
comoving marker decay at the slower of the two inverse momentum
widths. The normalization is the actual correlated fibre norm. -/
theorem oneDateMarkerComoving_jet (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ a ρ r : ℝ, 1 ≤ a → a⁻¹ ≤ ρ →
      ρ ≤ (20 * a ^ (3 / 4 : ℝ))⁻¹ → a ^ (-1 / 4 : ℝ) ≤ r → ρ⁻¹ * a⁻¹ ≤ r →
        ∀ j ≤ m, ∀ p : OneDateMarkerCartesian,
          ‖iteratedFDeriv ℝ j (oneDateMarkerComovingValue a ρ) p‖ ≤ C * r ^ j := by
  obtain ⟨K, hK, hFactor⟩ := oneDateMarkerComovingFactor_bound
  obtain ⟨B, hB, hBump⟩ := HasCompactSupport.exists_bound_iteratedFDeriv
    (momentumBump_hasCompactSupport (by norm_num : (0 : ℝ) < 1)) (momentumBump_smooth 1) m
  obtain ⟨A, hA, hAnnulus⟩ := oneDateMarkerAnnular_jet m
  let P := (2 : ℝ) ^ m
  let D := max 1 (‖totalChart‖ + ∑ i : Fin 3, ‖legChart i‖)
  let L := A * D ^ m
  let T := B * D ^ m
  have hD : 1 ≤ D := le_max_left _ _
  have hDLeg (i : Fin 3) : ‖legChart i‖ ≤ D := by
    refine (Finset.single_le_sum (f := fun k : Fin 3 => ‖legChart k‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans ?_
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans (le_max_right _ _)
  have hDTotal : ‖totalChart‖ ≤ D :=
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)).trans (le_max_right _ _)
  refine ⟨K * (P * T * (P * (P * L * L) * L)), by dsimp [P, T, L]; positivity, ?_⟩
  intro a ρ r ha hρ hw hAnn hR j hj p
  have ha' : 0 < a := zero_lt_one.trans_le ha
  have hρ' : 0 < ρ := (inv_pos.mpr ha').trans_le hρ
  let s := ρ⁻¹ * a⁻¹
  let g := s • totalChart
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hr : 0 ≤ r := hs.trans hR
  have hg : ‖g‖ ≤ D * r := by
    rw [show g = s • totalChart from rfl, norm_smul, Real.norm_of_nonneg hs, mul_comm D r]
    exact mul_le_mul hR hDTotal (norm_nonneg _) hr
  let f : Space3 → ℝ := fun q => Body.marker a false ‖a⁻¹ • q‖
  have hf : ContDiff ℝ ∞ f := (markerRadial_smooth ha).comp (contDiff_id.const_smul _)
  let b := momentumBump 1 ∘ g
  let l (i : Fin 3) := f ∘ legChart i
  have hb : ContDiff ℝ ∞ b := (momentumBump_smooth 1).comp g.contDiff
  have hL (i : Fin 3) : ContDiff ℝ ∞ (l i) := hf.comp (legChart i).contDiff
  have hBJ (k : ℕ) (hk : k ≤ m) : ‖iteratedFDeriv ℝ k b p‖ ≤ T * r ^ k := by
    rw [show b = momentumBump 1 ∘ g from rfl,
      g.iteratedFDeriv_comp_right (momentumBump_smooth 1) p (by exact_mod_cast le_top)]
    calc
      _ ≤ ‖iteratedFDeriv ℝ k (momentumBump 1) (g p)‖ * ∏ _ : Fin k, ‖g‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ B * (D * r) ^ k := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact mul_le_mul (hBump k hk _) (pow_le_pow_left₀ (norm_nonneg _) hg _) (by positivity) hB
      _ ≤ _ := by rw [mul_pow, ← mul_assoc]; dsimp only [T]; gcongr
  have hLJ (i : Fin 3) (k : ℕ) (hk : k ≤ m) : ‖iteratedFDeriv ℝ k (l i) p‖ ≤ L * r ^ k := by
    rw [show L * r ^ k = (A * r ^ k) * D ^ m by dsimp only [L]; ring]
    apply marker_comp_bound hf (legChart i) hk (by positivity) hD (hDLeg i)
    intro q
    exact (hAnnulus a ha k hk q).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg ha'.le _) hAnn _) hA)
  let u := fun q => l 0 q * l 1 q
  let v := fun q => u q * l 2 q
  let w := fun q => b q * v q
  have hu : ContDiff ℝ ∞ u := (hL 0).mul (hL 1)
  have hv : ContDiff ℝ ∞ v := hu.mul (hL 2)
  have hw' : ContDiff ℝ ∞ w := hb.mul hv
  have hLn : 0 ≤ L := by dsimp [L]; positivity
  have hTn : 0 ≤ T := by dsimp [T]; positivity
  have hU := marker_mul_bound (hL 0) (hL 1) hLn hLn hr p (hLJ 0) (hLJ 1)
  have hV := marker_mul_bound hu (hL 2) (show 0 ≤ P * L * L by dsimp [P]; positivity) hLn hr p hU (hLJ 2)
  have hW := marker_mul_bound hb hv hTn
    (show 0 ≤ P * (P * L * L) * L by dsimp [P]; positivity) hr p hBJ hV j hj
  let k := oneDateMarkerComovingFactor a ρ
  have heq : oneDateMarkerComovingValue a ρ = Complex.ofRealLI ∘ (fun q => k • w q) := by
    funext q
    rw [oneDateMarkerComoving_factor ha hρ' hw q, Fin.prod_univ_three]
    change _ = ((k * w q : ℝ) : ℂ)
    simp only [w, v, u, b, l, Function.comp_apply, f, legChart_apply, g,
      smul_apply, totalChart_apply, k, s, mul_assoc]
  rw [heq, Complex.ofRealLI.norm_iteratedFDeriv_comp_left
    (hw'.const_smul k).contDiffAt (by exact_mod_cast le_top)]
  change ‖iteratedFDeriv ℝ j (k • w) p‖ ≤ _
  have hWAt : ContDiffAt ℝ (j : ℕ∞) w p := hw'.contDiffAt.of_le (by exact_mod_cast le_top)
  rw [iteratedFDeriv_const_smul_apply hWAt, norm_smul, Real.norm_eq_abs]
  rw [mul_assoc K]
  exact mul_le_mul (hFactor a ρ ha hρ) hW (norm_nonneg _) hK

end QG.Scalar.Laboratory
