import QG.Scalar.Scattering.Collision.Angular.SubleadingRegularized
import QG.Scalar.Scattering.Collision.Angular.SubleadingLoop

/-! The regulator limit of the scalar angular square on compact interiors. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering

open ScalarModel

private local instance : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)

private local instance : IsFiniteMeasure phaseTwo :=
  ⟨by rw [phaseTwo_univ_eq]; exact ENNReal.ofReal_lt_top⟩

private theorem angleParameter_mem_Icc (a b : Angle) :
    (1-⟪a.val,b.val⟫_ℝ)/2 ∈ Icc (0 : ℝ) 1 := by
  have hn (u : Angle) : ‖u.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using u.property
  have hdot : |⟪a.val,b.val⟫_ℝ| ≤ 1 := by
    simpa only [hn, mul_one] using abs_real_inner_le_norm a.val b.val
  obtain ⟨h₁, h₂⟩ := abs_le.mp hdot
  exact ⟨by linarith, by linarith⟩

/-- A finite pointwise bound for every angular row at a positive regulator. -/
theorem subleadingRegularized_row_bound {ε : ℝ} (hε : 0 < ε) (a l : Angle) :
    |subleadingRegularized ε ((1-⟪a.val,l.val⟫_ℝ)/2)| ≤ 2*ε⁻¹ + 2 := by
  let r := (1-⟪a.val,l.val⟫_ℝ)/2
  have hr : r ∈ Icc (0 : ℝ) 1 := angleParameter_mem_Icc a l
  have hy : 0 ≤ 1-r := sub_nonneg.mpr hr.2
  have h₁ : ε ≤ r+ε := by linarith [hr.1]
  have h₂ : ε ≤ 1-r+ε := by linarith
  have hi₁ : |(r+ε)⁻¹| ≤ ε⁻¹ := by
    rw [abs_of_nonneg (inv_nonneg.mpr (hε.le.trans h₁))]
    exact inv_anti₀ hε h₁
  have hi₂ : |(1-r+ε)⁻¹| ≤ ε⁻¹ := by
    rw [abs_of_nonneg (inv_nonneg.mpr (hε.le.trans h₂))]
    exact inv_anti₀ hε h₂
  have hp : |r*(1-r)-2| ≤ 2 := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith only [mul_nonneg hr.1 hy]
    · nlinarith only [sq_nonneg r, hr.2]
  change |subleadingRegularized ε r| ≤ _
  unfold subleadingRegularized
  calc
    _ ≤ |(r+ε)⁻¹ + (1-r+ε)⁻¹| + |r*(1-r)-2| := abs_add_le _ _
    _ ≤ (|(r+ε)⁻¹| + |(1-r+ε)⁻¹|) + |r*(1-r)-2| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ ≤ 2*ε⁻¹ + 2 := by linarith

private theorem subleadingRegularized_row_continuous {ε : ℝ} (hε : 0 < ε) (a : Angle) :
    Continuous (fun l : Angle => subleadingRegularized ε ((1-⟪a.val,l.val⟫_ℝ)/2)) := by
  let R (l : Angle) : ℝ := (1-⟪a.val,l.val⟫_ℝ)/2
  have hR : Continuous R := by dsimp only [R]; fun_prop
  have h₁ : Continuous (fun l => (R l+ε)⁻¹) :=
    (hR.add continuous_const).inv₀ fun l => (add_pos_of_nonneg_of_pos
      (angleParameter_mem_Icc a l).1 hε).ne'
  have h₂ : Continuous (fun l => (1-R l+ε)⁻¹) :=
    ((continuous_const.sub hR).add continuous_const).inv₀ fun l =>
      (add_pos_of_nonneg_of_pos (sub_nonneg.mpr (angleParameter_mem_Icc a l).2) hε).ne'
  have hp : Continuous (fun l => R l * (1-R l)-2) := by fun_prop
  exact (h₁.add h₂).add hp

/-- Each regularized row is integrable for the canonical two-body measure. -/
theorem subleadingRegularized_row_integrable {ε : ℝ} (hε : 0 < ε) (a : Angle) :
    Integrable (fun l : Angle => subleadingRegularized ε ((1-⟪a.val,l.val⟫_ℝ)/2)) phaseTwo :=
  (subleadingRegularized_row_continuous hε a).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Row products are integrable for the canonical two-body measure. -/
theorem subleadingRegularized_product_integrable {ε : ℝ} (hε : 0 < ε) (a b : Angle) :
    Integrable (fun l : Angle => subleadingRegularized ε ((1-⟪a.val,l.val⟫_ℝ)/2) *
      subleadingRegularized ε ((1-⟪b.val,l.val⟫_ℝ)/2)) phaseTwo :=
  ((subleadingRegularized_row_continuous hε a).mul
    (subleadingRegularized_row_continuous hε b)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

private theorem subleadingRegularized_correction_small {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), |ε-ε*(1+ε)*Real.log ((1+ε)/ε)| < η := by
  let G (ε : ℝ) := ε - (1+ε)*(ε*Real.log (1+ε)-ε*Real.log ε)
  have hArg : Continuous (fun ε : ℝ => 1+ε) := by fun_prop
  have hLog : ContinuousAt (fun ε : ℝ => Real.log (1+ε)) 0 :=
    (Real.continuousAt_log (show 1+(0 : ℝ) ≠ 0 by norm_num)).comp hArg.continuousAt
  have hG : ContinuousAt G 0 :=
    continuousAt_id.sub (hArg.continuousAt.mul
      ((continuousAt_id.mul hLog).sub Real.continuous_mul_log.continuousAt))
  have h0 : G 0 = 0 := by simp [G]
  have hLim : Tendsto G (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [h0] using hG.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hSmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |G ε| < η := by
    simpa only [Real.dist_eq, sub_zero] using Metric.tendsto_nhds.mp hLim η hη
  filter_upwards [hSmall, eventually_mem_nhdsWithin] with ε hSmall hε
  have hεPos : 0 < ε := hε
  have hEq : ε-ε*(1+ε)*Real.log ((1+ε)/ε) = G ε := by
    rw [Real.log_div (show 1+ε ≠ 0 by positivity) hεPos.ne']
    dsimp only [G]
    ring
  rwa [hEq]

private theorem subleadingRegularized_error (r ε : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
    let d := r*(1-r)
    let L := Real.log ((1+ε)/ε)
    2*subleadingPole ε r + 2*subleadingPole ε (1-r) +
      4*((d-2)*L + (1-6*d)*(1/2+ε-ε*(1+ε)*L)) + (101-d)/30 -
      4*L*(d⁻¹ - 2 + d) - subleadingScalarSquare r =
      (2*(subleadingPole ε r - 2/r*(L+Real.log r)) +
        2*(subleadingPole ε (1-r) - 2/(1-r)*(L+Real.log (1-r)))) +
      4*(1-6*d)*(ε-ε*(1+ε)*L) := by
  intro d L
  have hInv : r⁻¹ + (1-r)⁻¹ = d⁻¹ := by
    dsimp only [d]
    field_simp [hr.1.ne', (sub_pos.mpr hr.2).ne']
    ring
  have hSquare : subleadingScalarSquare r =
      (161-361*d)/30 + 4*(Real.log r/r + Real.log (1-r)/(1-r)) := by
    dsimp only [subleadingScalarSquare, d]
    ring
  rw [hSquare]
  linear_combination (4*L)*hInv

/-- The subtracted regularized square converges uniformly when the relative
angle parameter ranges over a compact subset of the open unit interval. -/
theorem subleadingRegularized_uniform (K : Set ℝ) (hK : IsCompact K) (hk : K ⊆ Ioo 0 1) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a b : Angle,
      (1-⟪a.val,b.val⟫_ℝ)/2 ∈ K →
      let r := (1-⟪a.val,b.val⟫_ℝ)/2
      let d := r*(1-r)
      let F (u l : Angle) := subleadingRegularized ε ((1-⟪u.val,l.val⟫_ℝ)/2)
      |8*Real.pi*(∫ l, F a l * F b l ∂phaseTwo) -
        4*Real.log ((1+ε)/ε)*(d⁻¹ - 2 + d) - subleadingScalarSquare r| < δ := by
  intro δ hδ
  let K' := (fun r : ℝ => 1-r) '' K
  have hK' : IsCompact K' := hK.image (by fun_prop)
  have hk' : K' ⊆ Ioo 0 1 := by
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨sub_pos.mpr (hk hr).2, sub_lt_self _ (hk hr).1⟩
  have hη : 0 < δ/8 := by positivity
  filter_upwards [eventually_mem_nhdsWithin, subleadingPole_uniform K hK hk (δ/8) hη,
    subleadingPole_uniform K' hK' hk' (δ/8) hη, subleadingRegularized_correction_small hη]
    with ε hε hPole hPole' hCorrection
  intro a b hab r d F
  change r ∈ K at hab
  have hεPos : 0 < ε := hε
  have hr : r ∈ Ioo (0 : ℝ) 1 := hk hab
  have hOpp : 1-r ∈ K' := ⟨r, hab, rfl⟩
  have hd₀ : 0 ≤ d := mul_nonneg hr.1.le (sub_nonneg.mpr hr.2.le)
  have hd₁ : d ≤ 1/4 := by
    dsimp only [d]
    nlinarith only [sq_nonneg (r-1/2)]
  have hC : |1-6*d| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  let L := Real.log ((1+ε)/ε)
  let E (u : ℝ) := subleadingPole ε u - 2/u*(L+Real.log u)
  let B := ε-ε*(1+ε)*L
  have hE₁ : |E r| < δ/8 := hPole r hab
  have hE₂ : |E (1-r)| < δ/8 := hPole' (1-r) hOpp
  have hB : |B| < δ/8 := hCorrection
  have hSq := subleadingRegularized_square a b hεPos hr
  dsimp only at hSq
  dsimp only [F]
  rw [hSq, subleadingRegularized_error r ε hr]
  change |(2*E r + 2*E (1-r)) + 4*(1-6*d)*B| < δ
  have hCB : |1-6*d| * |B| ≤ |B| := mul_le_of_le_one_left (abs_nonneg B) hC
  calc
    _ ≤ |2*E r + 2*E (1-r)| + |4*(1-6*d)*B| := abs_add_le _ _
    _ ≤ (|2*E r| + |2*E (1-r)|) + |4*(1-6*d)*B| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ < δ := by
      simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), mul_assoc]
      linarith only [hE₁, hE₂, hB, hCB]

end QG.Scalar.Scattering
