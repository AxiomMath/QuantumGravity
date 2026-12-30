import QG.Scalar.Geometry.Dirichlet.EnergyPlanes
import QG.Scalar.Geometry.Dirichlet.Fourier

/-! Comparison of the phase and energy norms, and the common linear
bound implied by analyticity on the Fourier image at the vacuum. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Geometry
open ScalarModel Canonical Canonical.BH.RegularFlow

variable {m : ℕ} {y : Amp} {R : ℝ} {E : Amp → ℝ} {grad : Amp → Amp}

theorem xNorm_sq (hy : X m y) :
    xNorm m y ^ 2 = ∑ i, ‖coordinates m y i‖ ^ 2 := by
  have h (i : Component) : ⇑(coordinates m y i) =ᵐ[volume] fun k => xWeight m y k i := by
    simp only [coordinates, dite_eq_left (hy.1 i)]
    exact (hy.1 i).coeFn_toLp
  have he : pairAmp (xWeight m y) (xWeight m y) =
      ∑ i, ⟪coordinates m y i, coordinates m y i⟫_ℂ := by
    simp only [L2.inner_def]
    rw [← integral_finsetSum _ (fun i _ =>
      L2.integrable_inner (𝕜 := ℂ) (coordinates m y i) (coordinates m y i))]
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr h] with k hk
    exact Finset.sum_congr rfl fun i _ => by simp only [RCLike.inner_apply', hk]
  rw [Boson.pair_norm_sq hy] at he
  simpa only [xNorm, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re] using congrArg Complex.re he

theorem xNorm_le_coordinates (hy : X m y) :
    xNorm m y ≤ Real.sqrt (Fintype.card Component) * ‖coordinates m y‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [xNorm_sq hy, mul_pow, Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ∑ _ : Component, ‖coordinates m y‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ i) 2
    _ = _ := by simp

private theorem analytic_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Phase → F} {S : Set Phase} (ha : AnalyticOn ℝ f S) (hS : 0 ∈ S) (hf : f 0 = 0) :
    ∃ K > (0 : ℝ), ∃ r > (0 : ℝ), ∀ u ∈ S, ‖u‖ < r → ‖f u‖ ≤ K * ‖u‖ := by
  obtain ⟨K, hK, hb⟩ := (ha 0 hS).differentiableWithinAt.isBigO_sub.exists_pos
  obtain ⟨r, hr, h⟩ := Metric.mem_nhdsWithin_iff.mp hb.bound
  refine ⟨K, hK, r, hr, fun u hu hs => ?_⟩
  simpa only [Set.mem_ofPred_eq, hf, sub_zero] using h (show u ∈ Metric.ball (0 : Phase) r ∩ insert 0 S from
    ⟨by rwa [Metric.mem_ball, dist_zero_right], Set.mem_insert_of_mem _ hu⟩)

/-- Both analytic inequalities hold with a common constant and a single
radius on the whole X₂ ball. The gradient vacuum value is an a.e. equality. -/
theorem strongAnalyticBounds (A : SmallBranch.AnalyticExtension R E grad)
    (hR : 0 < R) (he : E 0 = 0) (hg : grad 0 =ᵐ[volume] 0) :
    ∃ r > (0 : ℝ), r ≤ R ∧ ∃ K > (0 : ℝ), ∀ y, inBall r y → X 2 (grad y) ∧
      |E y| + xNorm 2 (grad y) ≤ K * xNorm 2 y ∧
      ∀ n (v : Fin n → Amp), (∀ i, X 2 (v i)) →
        AnalyticAt ℝ (fun a : Fin n → ℝ => E (y + ∑ i, a i • v i)) 0 := by
  let S := coordinates 2 '' {y | inBall R y}
  have hz : inBall R 0 := ⟨x_zero _, by rwa [xNorm_zero]⟩
  have hS : 0 ∈ S := ⟨0, hz, coordinates_zero _⟩
  obtain ⟨F, ha, hf⟩ := A.energy
  obtain ⟨G, hb, hG⟩ := A.gradient
  have hF₀ : F 0 = 0 := by simpa only [coordinates_zero, he] using hf _ hz
  have hG₀ : G 0 = 0 := by
    obtain ⟨hx, heq⟩ := hG _ hz
    rw [SmallBranch.coordinates_congr hx (x_zero 2) hg, coordinates_zero] at heq
    exact heq
  obtain ⟨B, hB, s, hs, hE⟩ := analytic_bound ha hS hF₀
  obtain ⟨C, hC, t, ht, hgrad⟩ := analytic_bound hb hS hG₀
  let D := Real.sqrt (Fintype.card Component)
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  refine ⟨min R (min s t), lt_min hR (lt_min hs ht), min_le_left _ _, B + D*C, by positivity, ?_⟩
  intro y hy
  obtain ⟨hr, hst⟩ := lt_min_iff.mp hy.2
  have hy' : inBall R y := ⟨hy.1, hr⟩
  have hyS : coordinates 2 y ∈ S := ⟨y, hy', rfl⟩
  have hn := coordinates_norm_le_xNorm hy.1
  obtain ⟨hys, hyt⟩ := lt_min_iff.mp (hn.trans_lt hst)
  obtain ⟨hx, hq⟩ := hG y hy'
  refine ⟨hx, ?_, energy_analytic_plane A hy'⟩
  rw [add_mul, mul_assoc]
  apply add_le_add
  · rw [← Real.norm_eq_abs, ← hf y hy']
    exact (hE _ hyS hys).trans (mul_le_mul_of_nonneg_left hn hB.le)
  · refine (xNorm_le_coordinates hx).trans (mul_le_mul_of_nonneg_left ?_ hD)
    rw [← hq]
    exact (hgrad _ hyS hyt).trans (mul_le_mul_of_nonneg_left hn hC.le)

end QG.Scalar.Geometry
