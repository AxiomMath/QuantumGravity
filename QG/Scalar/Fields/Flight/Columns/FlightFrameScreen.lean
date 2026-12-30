import QG.Scalar.Geometry.Radial.Mesh.RadialTTCommutatorSymbol
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshWeightedScreen
import QG.Scalar.Geometry.Radial.Mesh.RadialPlacedOverlap

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry

set_option autoImplicit false

open QG.Boson.TensorTests
open private screenCoordinate_norm_le from QG.Scalar.Geometry.Radial.Mesh.RadialMeshWeightedScreen
open private lpNorm_two_sq_complex from QG.Scalar.Geometry.Radial.Mesh.RadialPlacedOverlap

set_option maxHeartbeats 1000000

theorem flight_frame_screen :
    ∃ C ≥ (1:ℝ), ∀ {κ r M ε : ℝ} {p : Space3}, 0 < κ → 0 ≤ r → 0 ≤ M → 0 ≤ ε →
    1/2 ≤ ‖p‖ → ∀ {f : Amp},
    (∀ a, MemLp (fun k => f k a) 2 volume ∧ (∫ k, ‖f k a‖^2) ≤ M^2 ∧
      (∫ k in {k : Space3 | r ≤ ‖k-κ • p‖}, ‖f k a‖^2) ≤ ε^2) →
    ∀ a, let q := fun k => radialMeshFibreProjection k (f k) a -
        radialMeshFibreProjection (κ • p) (f k) a
      MemLp q 2 volume ∧ (∫ k, ‖q k‖^2) ≤ (C*(r/κ*M+ε))^2 := by

  obtain ⟨D, hD, hSymbol⟩ := radial_screen_difference_weighted
  let K : ℝ := max (2 * D) 2
  let C : ℝ := max 1 ((Fintype.card Component : ℝ) * K)
  have hK : (2 : ℝ) ≤ K := le_max_right _ _
  have hK₀ : 0 ≤ K := zero_le_two.trans hK
  refine ⟨C, le_max_left _ _, ?_⟩
  intro κ r M ε p hκ hr hM hε hp f hf a q
  let k₀ : Space3 := κ • p
  let ρ : ℝ := r / κ
  let S : Set Space3 := {k | r ≤ ‖k - k₀‖}
  let d (j : Component) (k : Space3) := screenCoordinate j k a - screenCoordinate j k₀ a
  let g (j : Component) (k : Space3) := f k j * d j k
  have hρ : 0 ≤ ρ := div_nonneg hr hκ.le
  have hS : MeasurableSet S :=
    measurableSet_le measurable_const (measurable_id.sub measurable_const).norm
  have hCenter : κ / 2 ≤ ‖k₀‖ := by
    rw [show k₀ = κ • p from rfl, norm_smul, Real.norm_of_nonneg hκ.le]
    rw [div_eq_mul_inv, ← one_div]
    exact mul_le_mul_of_nonneg_left hp hκ.le
  have hGlobal (j : Component) (k : Space3) : ‖d j k‖ ≤ 2 := by
    calc
      _ ≤ ‖screenCoordinate j k a‖ + ‖screenCoordinate j k₀ a‖ := norm_sub_le _ _
      _ ≤ 2 := by
        simpa only [one_add_one_eq_two] using
          add_le_add (screenCoordinate_norm_le k j a) (screenCoordinate_norm_le k₀ j a)
  have hLocal (j : Component) (k : Space3) (hk : k ∈ Sᶜ) : ‖d j k‖ ≤ K * ρ := by
    change ¬ r ≤ ‖k - k₀‖ at hk
    have hk' : ‖k - k₀‖ ≤ r := le_of_not_ge hk
    have hWeighted : κ / 2 * ‖d j k‖ ≤ D * r :=
      (mul_le_mul_of_nonneg_right hCenter (norm_nonneg _)).trans
        ((hSymbol j a k k₀).2.trans (mul_le_mul_of_nonneg_left hk' hD))
    calc
      _ ≤ 2 * D * ρ := by
        dsimp only [ρ]
        rw [← mul_div_assoc, le_div_iff₀ hκ]
        nlinarith only [hWeighted]
      _ ≤ K * ρ := mul_le_mul_of_nonneg_right (le_max_left _ _) hρ
  have hG (j : Component) : MemLp (g j) 2 volume := by
    refine (hf j).1.of_le_mul (c := 2)
      ((hf j).1.aestronglyMeasurable.mul
        (((measurable_screenCoordinate j a).sub measurable_const).aestronglyMeasurable))
      (.of_forall fun k => ?_)
    change ‖f k j * d j k‖ ≤ 2 * ‖f k j‖
    rw [norm_mul, mul_comm 2]
    exact mul_le_mul_of_nonneg_left (hGlobal j k) (norm_nonneg _)
  have hFInt (j : Component) : Integrable (fun k => ‖f k j‖ ^ 2) :=
    (hf j).1.integrable_norm_pow (by decide)
  have hGInt (j : Component) : Integrable (fun k => ‖g j k‖ ^ 2) :=
    (hG j).integrable_norm_pow (by decide)
  have hRestrict (j : Component) {A : Set Space3} (hA : MeasurableSet A) {L B : ℝ}
      (hL : ∀ k ∈ A, ‖d j k‖ ≤ L) (hB : (∫ k in A, ‖f k j‖ ^ 2) ≤ B ^ 2) :
      (∫ k in A, ‖g j k‖ ^ 2) ≤ (L * B) ^ 2 := by
    calc
      _ ≤ ∫ k in A, L ^ 2 * ‖f k j‖ ^ 2 := by
        refine setIntegral_mono_on (hGInt j).integrableOn
          ((hFInt j).const_mul (L ^ 2)).integrableOn hA (fun k hk => ?_)
        dsimp only [g]
        rw [norm_mul, mul_pow, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hL k hk) 2) (sq_nonneg _)
      _ ≤ _ := by
        rw [integral_const_mul, mul_pow]
        exact mul_le_mul_of_nonneg_left hB (sq_nonneg _)
  have hEntry (j : Component) : lpNorm (g j) 2 volume ≤ K * (ρ * M + ε) := by
    apply le_of_sq_le_sq _ (mul_nonneg hK₀ (add_nonneg (mul_nonneg hρ hM) hε))
    rw [lpNorm_two_sq_complex (hG j).aestronglyMeasurable, ← integral_add_compl hS (hGInt j)]
    have hTail : (∫ k in S, ‖g j k‖ ^ 2) ≤ (K * ε) ^ 2 :=
      hRestrict j hS (fun k _ => (hGlobal j k).trans hK) (hf j).2.2
    have hInner : (∫ k in Sᶜ, ‖g j k‖ ^ 2) ≤ (K * ρ * M) ^ 2 :=
      hRestrict j hS.compl (hLocal j)
        ((setIntegral_le_integral (hFInt j) (.of_forall fun _ => sq_nonneg _)).trans (hf j).2.1)
    exact (add_le_add hTail hInner).trans (by
      nlinarith only [mul_nonneg (mul_nonneg hK₀ hε) (mul_nonneg (mul_nonneg hK₀ hρ) hM)])
  have hSum : q = ∑ j, g j := by
    funext k
    simp only [q, radialMeshFibreProjection, Finset.sum_apply, g, d, mul_sub,
      Finset.sum_sub_distrib, k₀]
  rw [hSum]
  have hMem := memLp_finsetSum' Finset.univ (fun j _ => hG j)
  refine ⟨hMem, ?_⟩
  rw [← lpNorm_two_sq_complex hMem.aestronglyMeasurable]
  apply pow_le_pow_left₀ lpNorm_nonneg _ 2
  change lpNorm (∑ j, g j) 2 volume ≤ C * (ρ * M + ε)
  calc
    _ ≤ ∑ j, lpNorm (g j) 2 volume :=
      lpNorm_sum_le (s := Finset.univ) (fun j _ => hG j) (by norm_num)
    _ ≤ ∑ _ : Component, K * (ρ * M + ε) :=
      Finset.sum_le_sum (fun j _ => hEntry j)
    _ = ((Fintype.card Component : ℝ) * K) * (ρ * M + ε) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg (mul_nonneg hρ hM) hε)

end QG.Scalar.Fields
