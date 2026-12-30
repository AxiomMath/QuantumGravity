import QG.Scalar.Geometry.Radial.Evolution.RadialSelectedScalarInputs

/-! Free inputs and metric value on the same stationary ray. -/

noncomputable section
open Filter MeasureTheory Set Matrix
open scoped ContDiff Topology ENNReal

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

open private radial_word_add radial_word_scale from QG.Scalar.Geometry.Radial.Mesh.RadialMomentumSourcePrice
open private radial_free_variation_prices from QG.Scalar.Geometry.Radial.Evolution.RadialSelectedVariationPrice
open private radial_background_scalar_rates from QG.Scalar.Geometry.Radial.Mesh.RadialMomentumBackground
open private scalarOnly_tensor_fields from QG.Canonical.RadialFields

set_option backward.isDefEq.respectTransparency false

namespace SelectedScalarDirection

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}

abbrev metric (r : SelectedScalarDirection A K C) (s : ℝ) : Metric3 :=
  (Energy.data (r.free s)).metric units (Energy.potentials (r.aux s))

abbrev momentum (r : SelectedScalarDirection A K C) (s : ℝ) : Metric3 :=
  (Energy.data (r.free s)).momentum units (Energy.potentials (r.aux s))

abbrev conformal (r : SelectedScalarDirection A K C) (s : ℝ) : Function3 :=
  auxiliarySlot (r.aux s) (false,none)

abbrev lapse (r : SelectedScalarDirection A K C) (s : ℝ) : Function3 :=
  1 + auxiliarySlot (r.aux s) (true,none)

abbrev shift (r : SelectedScalarDirection A K C) (s : ℝ) : ScalarModel.Vector3 :=
  fun j => auxiliarySlot (r.aux s) (true,some j)

def frozenConformal (r : SelectedScalarDirection A K C) (x : Space3) : ℝ :=
  1 + (A.a r.t).1.1 x

theorem frozenConformal_ge_one (r : SelectedScalarDirection A K C) (x : Space3) :
    1 ≤ r.frozenConformal x := by
  have hψ := regularSolve_conformal_ge_one (regularSolve_toAmp_of_represents (A.lift r.t)) x
  dsimp only [frozenConformal]
  rw [((A.lift r.t).2.2.2.1 x).1]
  linarith only [one_le_pow₀ hψ (n := 4)]

theorem free_position_word (r : SelectedScalarDirection A K C) (j : Component) (l : List Axis)
    (x : Space3) :
    HasDerivAt (fun s => spatialDerivative (position (r.free s) j) l x)
      (spatialDerivative (position r.w j) l x) 0 := by
  have h₁ := position_smooth_order (A.lift r.t).2.1 j
  have h₂ := position_smooth_order r.hw j
  have he (s : ℝ) : spatialDerivative (position (r.free s) j) l =
      spatialDerivative (position (A.y r.t) j) l + s • spatialDerivative (position r.w j) l := by
    have hs : ∀ n : ℕ, ContDiff ℝ n (s • position r.w j) := fun n => (h₂ n).const_smul s
    rw [free, (massRay_freeField_affine ((A.lift r.t).2.1 2) (r.hw 2) s).1 j,
      radial_word_add h₁ hs, radial_word_scale]
  simp_rw [he, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simpa only [one_mul] using
    ((hasDerivAt_id' 0).mul_const (spatialDerivative (position r.w j) l x)).const_add
      (spatialDerivative (position (A.y r.t) j) l x)

theorem free_velocity (r : SelectedScalarDirection A K C) (j : Component) (x : Space3) :
    HasDerivAt (fun s => velocity (r.free s) j x) (velocity r.w j x) 0 := by
  simp_rw [free, fun s => (massRay_freeField_affine ((A.lift r.t).2.1 2) (r.hw 2) s).2 j,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simpa only [one_mul] using
    ((hasDerivAt_id' 0).mul_const (velocity r.w j x)).const_add (velocity (A.y r.t) j x)

theorem tt_position_ray (i j : Axis) :
    CoefficientRay (weight (A := A) (K := K) (C := C)) (fun r s => position (r.free s) (tt i j)) := by
  obtain ⟨F,hF,h⟩ := radial_free_variation_prices
  obtain ⟨Z,hZ,_,h0⟩ := CoefficientRay.const (ι := SelectedScalarDirection A K C)
    (N := weight) weight_nonneg 0
  refine ⟨max F Z, hF.trans (le_max_left _ _), fun r => position r.w (tt i j), fun r => ⟨
    r.free_position_word (tt i j) [] , ?_, ?_, ?_⟩⟩
  · dsimp only
    rw [r.free_zero, (scalarOnly_tensor_fields (A.lift r.t).1 i j).1]
    exact (h0 r).2.1.mono (le_max_right _ _)
  · dsimp only
    rw [r.free_zero, (scalarOnly_tensor_fields (A.lift r.t).1 i j).1]
    exact (h0 r).2.2.1.mono (le_max_right _ _)
  · exact (h r.w r.hw (tt i j)).1.mono (mul_le_mul_of_nonneg_right (le_max_left _ _) r.weight_nonneg)

theorem free_velocity_ray (hK : IsCompact K) (j : Component) :
    RateRay (weight (A := A) (K := K) (C := C)) (fun r s => velocity (r.free s) j) := by
  obtain ⟨D,hD,hNorm⟩ := continuation_compact_xNorm_bound A hK 6
  obtain ⟨F,hF,hB⟩ := radial_background_scalar_rates A hK
  let B := max F (max (2 * D) 2)
  have h2D : 2 * D ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have h2 : 2 ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B, zero_le_two.trans h2, fun r => velocity r.w j, fun r => ⟨r.free_velocity j, ?_, ?_, ?_⟩⟩
  · dsimp only
    rw [r.free_zero]
    rcases j with ⟨i,j⟩ | ⟨⟩
    · change RadialCoefficientJets B (velocity (A.y r.t) (tt i j))
      rw [(scalarOnly_tensor_fields (A.lift r.t).1 i j).2]
      exact ⟨fun _ => contDiff_const, fun l _ x => by
        rw [spatialDerivative_zero, Pi.zero_apply, norm_zero]; exact zero_le_two.trans h2⟩
    · exact (hB r.t r.ht).1.mono (le_max_left _ _)
  · dsimp only
    rw [r.free_zero]
    refine ⟨velocity_smooth_order (A.lift r.t).2.1 j, fun l hl => ?_⟩
    obtain ⟨hm,hb⟩ := radial_velocity_word_l2 l hl (A.lift r.t).2.1 j
    exact ⟨hm,hb.trans ((mul_le_mul_of_nonneg_left (hNorm r.t r.ht) (by norm_num)).trans h2D)⟩
  · exact ⟨velocity_smooth_order r.hw j, fun l hl =>
      let h := radial_velocity_word_l2 l hl r.hw j
      ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_right h2 r.weight_nonneg)⟩⟩

theorem free_gradient_ray (hK : IsCompact K) (j : Component) (k : Axis) :
    RateRay (weight (A := A) (K := K) (C := C)) (fun r s => partialD (position (r.free s) j) k) := by
  obtain ⟨F,hF,hB⟩ := radial_background_scalar_rates A hK
  obtain ⟨_,_,h⟩ := radial_free_variation_prices
  let B := max F 2
  have h2 : 2 ≤ B := le_max_right _ _
  refine ⟨B, zero_le_two.trans h2, fun r => partialD (position r.w j) k, fun r => ⟨
    r.free_position_word j [k], ?_, ?_, ?_⟩⟩
  · dsimp only
    rw [r.free_zero]
    rcases j with ⟨i,j⟩ | ⟨⟩
    · change RadialCoefficientJets B (partialD (position (A.y r.t) (tt i j)) k)
      rw [(scalarOnly_tensor_fields (A.lift r.t).1 i j).1, partialD_zero]
      exact ⟨fun _ => contDiff_const, fun l _ x => by
        rw [spatialDerivative_zero, Pi.zero_apply, norm_zero]; exact zero_le_two.trans h2⟩
    · exact ((hB r.t r.ht).2 k).1.mono (le_max_left _ _)
  · dsimp only
    rw [r.free_zero]
    rcases j with ⟨i,j⟩ | ⟨⟩
    · change RadialRateJets B (partialD (position (A.y r.t) (tt i j)) k)
      rw [(scalarOnly_tensor_fields (A.lift r.t).1 i j).1, partialD_zero]
      exact ⟨fun _ => contDiff_const, fun l _ => by
        simpa only [spatialDerivative_zero, MemLp.zero, lpNorm_zero, true_and] using zero_le_two.trans h2⟩
    · exact ((hB r.t r.ht).2 k).2.mono (le_max_left _ _)
  · exact ((h r.w r.hw j).2.1 k).mono (mul_le_mul_of_nonneg_right h2 r.weight_nonneg)

theorem metric_ray (hK : IsCompact K) (hC : 0 ≤ C) (i j : Axis) :
    CoefficientRay (weight (A := A) (K := K) (C := C)) (fun r s x => r.metric s x i j) := by
  have hu := aux_value_ray (A := A) hK hC (false,none)
  have h := ((CoefficientRay.const weight_nonneg 1).add hu).scale (kr i j)
  apply (h.add ((tt_position_ray i j).scale units.kappa)).eventuallyEq
  exact fun r x => Filter.Eventually.of_forall fun s => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    change kr i j * (1 + (r.aux s).1.1 x) + units.kappa * position (r.free s) (tt i j) x =
      (1 + (r.aux s).1.1 x) * kr i j + units.kappa * position (r.free s) (tt i j) x
    ring

theorem momentum_ray (hK : IsCompact K) (hC : 0 ≤ C) (i j : Axis) :
    RateRay (weight (A := A) (K := K) (C := C)) (fun r s x => r.momentum s x i j) := by
  have hV := (free_velocity_ray (A := A) (C := C) hK (tt i j)).scale units.kappa⁻¹
  have hY (k a : Axis) := aux_gradient_ray (A := A) hK hC (false,some a) k
  have hD := (RateRay.fun_sum Finset.univ (fun k _ => hY k k)).scale (2/3 * kr i j)
  apply (((hV.add (hY i j)).add (hY j i)).sub hD).eventuallyEq
  exact fun r x => Filter.Eventually.of_forall fun s => by
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    simp only [momentum, Fields.momentum, Matrix.of_apply, Energy.data, Energy.potentials,
      auxiliarySlot, div_eq_mul_inv]
    ring

end SelectedScalarDirection

end QG.Scalar.Geometry.Dirichlet
