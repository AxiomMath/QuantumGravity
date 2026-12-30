import QG.Scalar.Dynamics.Einstein.MovingFrames.PeanoColumn
import QG.Scalar.Dynamics.Einstein.MarkedWords.FrameLine

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false

/-- The quadratic expansion of a column at zero. -/
def ResponseExpansion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E) (d y : E) : Prop :=
  Tendsto (fun t : ℝ => (t ^ 2)⁻¹ • (F t - F 0 - t • d))
    (𝓝[≠] 0) (𝓝 ((1 / 2 : ℝ) • y))

/-- Strong continuity at zero for operators acting on convergent columns. -/
def ResponseStrong {H : Hilbert} (A : ℝ → Op H) : Prop :=
  ∀ {F : ℝ → H.E} {v : H.E}, Tendsto F (𝓝[≠] 0) (𝓝 v) →
    Tendsto (fun t => A t (F t)) (𝓝[≠] 0) (𝓝 (A 0 v))

/-- An isometric family that is continuous on each fixed column is also
continuous on convergent columns. -/
theorem ResponseStrong.of_isometry {H : Hilbert} {A : ℝ → Op H}
    (hIso : ∀ t v, ‖A t v‖ = ‖v‖) (hCont : ∀ v, Continuous (fun t => A t v)) :
    ResponseStrong A := by
  intro F v hF
  have hFixed : Tendsto (fun t => A t v) (𝓝[≠] 0) (𝓝 (A 0 v)) :=
    (hCont v).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hMoved : Tendsto (fun t => A t (F t - v)) (𝓝[≠] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [hIso, sub_self, norm_zero] using (hF.sub_const v).norm
  simpa only [map_sub, sub_add_cancel, zero_add] using hMoved.add hFixed

/-- The expansion of an operator acting on a moving column uses its
expansions on the fixed input value and first variation. -/
theorem ResponseExpansion.comp {H : Hilbert} {F : ℝ → H.E} {A : ℝ → Op H}
    {d y d₀ y₀ d₁ y₁ : H.E} (hF : ResponseExpansion F d y) (hStrong : ResponseStrong A)
    (h₀ : ResponseExpansion (fun t => A t (F 0)) d₀ y₀)
    (h₁ : ResponseExpansion (fun t => A t d) d₁ y₁) :
    ResponseExpansion (fun t => A t (F t)) (d₀ + A 0 d) (y₀ + (2 : ℝ) • d₁ + A 0 y) := by
  let qF (t : ℝ) := (t ^ 2)⁻¹ • (F t - F 0 - t • d)
  let q₀ (t : ℝ) := (t ^ 2)⁻¹ • (A t (F 0) - A 0 (F 0) - t • d₀)
  let q₁ (t : ℝ) := (t ^ 2)⁻¹ • (A t d - A 0 d - t • d₁)
  have hMove : Tendsto (fun t => A t (qF t)) (𝓝[≠] 0) (𝓝 (A 0 ((1 / 2 : ℝ) • y))) :=
    hStrong hF
  have hTime : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hCross : Tendsto (fun t => d₁ + t • q₁ t) (𝓝[≠] 0) (𝓝 d₁) := by
    have hq₁ : Tendsto q₁ (𝓝[≠] 0) (𝓝 ((1 / 2 : ℝ) • y₁)) := h₁
    simpa only [zero_smul, add_zero] using (hTime.smul hq₁).const_add d₁
  have hq₀ : Tendsto q₀ (𝓝[≠] 0) (𝓝 ((1 / 2 : ℝ) • y₀)) := h₀
  have hCoeffs : (1 / 2 : ℝ) • (y₀ + (2 : ℝ) • d₁ + A 0 y) =
      (1 / 2 : ℝ) • y₀ + d₁ + A 0 ((1 / 2 : ℝ) • y) := by
    rw [smul_add, smul_add, smul_smul, LinearMapClass.map_smul_of_tower (A 0)]
    norm_num
  rw [ResponseExpansion, hCoeffs]
  apply ((hq₀.add hCross).add hMove).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht₀ : t ≠ 0 := ht
  have hCancel : t * ((t ^ 2)⁻¹ * t) = 1 := by field_simp
  have hSwap : t * (t ^ 2)⁻¹ = (t ^ 2)⁻¹ * t := mul_comm _ _
  simp only [qF, q₀, q₁, map_sub, LinearMapClass.map_smul_of_tower (A t), smul_sub,
    smul_add, smul_smul, hCancel, hSwap, one_smul]
  abel

/-- A constant column has zero linear and quadratic coefficients. -/
theorem ResponseExpansion.const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) : ResponseExpansion (fun _ => v) 0 0 := by
  simpa only [ResponseExpansion, sub_self, smul_zero, sub_zero] using
    (tendsto_const_nhds (f := 𝓝[≠] (0 : ℝ)) (x := (0 : E)))

/-- Reversing time changes the sign of the linear coefficient. -/
theorem ResponseExpansion.neg_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E} {d y : E} (hF : ResponseExpansion F d y) :
    ResponseExpansion (fun t => F (-t)) (-d) y := by
  have hNeg : Tendsto (fun t : ℝ => -t) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa only [neg_zero] using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact neg_ne_zero.mpr ht
  unfold ResponseExpansion at hF ⊢
  simpa only [Function.comp_def, neg_zero, neg_sq, neg_smul, smul_neg] using hF.comp hNeg

/-- Pairing with a fixed left vector pairs both coefficients with that vector. -/
theorem ResponseExpansion.inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {F : ℝ → E} {d y : E} (hF : ResponseExpansion F d y) (a : E) :
    ResponseExpansion (fun t => ⟪a, F t⟫_ℂ) ⟪a, d⟫_ℂ ⟪a, y⟫_ℂ := by
  let L : E →L[ℝ] ℂ := (innerSL ℂ a).restrictScalars ℝ
  change ResponseExpansion (fun t => L (F t)) (L d) (L y)
  unfold ResponseExpansion at hF ⊢
  simpa only [Function.comp_def, map_sub, map_smul] using (L.continuous.tendsto _).comp hF

end QG.Scalar.Fields
