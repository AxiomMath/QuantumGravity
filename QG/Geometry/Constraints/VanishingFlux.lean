import QG.Geometry.Constraints.Boundary
import QG.Geometry.Constraints.Variations

/-! Bounds on individual Taylor fields and the vanishing of their
quadratic boundary terms. -/

noncomputable section
open MeasureTheory Filter
open scoped Topology BoundedContinuousFunction
namespace QG.Geometry
open ScalarModel

/-- A fixed field with weight d/4. -/
def Falls (d : ℕ) (f : Function3) : Prop := Decay d (fun _ : ℝ => f)

variable {d e m : ℕ} {f g : Function3}

theorem Falls.rep (hf : Falls d f) :
    ∃ F : BoundedField, ∀ x, f x = weight d x * F x := by
  obtain ⟨F, _, hF⟩ := hf
  exact ⟨F 0, hF.self_of_nhds⟩

theorem Falls.integrable (hf : Falls d f) (h : 12 < d) : Integrable f :=
  ((Decay.integral hf h).1).self_of_nhds

theorem Falls.mul (hf : Falls d f) (hg : Falls e g) :
    Falls (d+e) (fun x => f x * g x) := Decay.mul hf hg

theorem Falls.add (hf : Falls d f) (hg : Falls d g) :
    Falls d (fun x => f x + g x) := Decay.add hf hg

theorem Falls.scale (hf : Falls d f) (r : ℝ) : Falls d (fun x => r * f x) := by
  simpa only [Falls, Nat.zero_add] using (Decay.const r).mul (show Decay d (fun _ : ℝ => f) from hf)

theorem Falls.sum {ι : Type*} {u : ι → Function3} (s : Finset ι)
    (h : ∀ i ∈ s, Falls d (u i)) : Falls d (fun x => ∑ i ∈ s, u i x) :=
  Decay.sum (u := fun i _ => u i) s h

theorem Decay.falls {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → Function3} (h : Decay d u) (v : Fin m → E) : Falls d (variation u v) := by
  obtain ⟨F, ha, he⟩ := h
  exact ⟨fun _ => iteratedFDeriv ℝ m F 0 v, analyticAt_const, .of_forall fun _ =>
    variation_weight ha he v⟩

theorem radial_decay {p : ℝ} (hp : 0 < p) :
    Tendsto (fun r : ℝ => (1 + r^2) ^ (-p)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hp).comp
    (tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0)))

theorem Falls.limit (hf : Falls d f) (h : 0 < d) :
    Tendsto f (Bornology.cobounded Space3) (𝓝 0) := by
  obtain ⟨F, he⟩ := hf.rep
  have hw : Tendsto (weight d) (Bornology.cobounded Space3) (𝓝 0) := by
    unfold weight
    simp_rw [neg_div]
    exact (radial_decay (p := d / 4 / 2) (by positivity)).comp tendsto_norm_cobounded_atTop
  refine squeeze_zero_norm (a := fun x => ‖weight d x‖ * ‖F‖) (fun x => ?_) ?_
  · rw [he, norm_mul]
    exact mul_le_mul_of_nonneg_left (F.norm_coe_le_norm x) (norm_nonneg _)
  · simpa using hw.norm.mul_const ‖F‖

theorem area_weight (r : ℝ) (n : UnitSphere) :
    r^2 * ‖weight 10 (r • n.val)‖ ≤ (1 + r^2) ^ (-(1/4 : ℝ)) := by
  have he : ‖r • n.val‖ ^ 2 = r^2 := by simp [norm_smul, Real.norm_eq_abs]
  rw [show 10 = 8 + 2 by decide, weight_add, norm_mul, ← mul_assoc]
  have h₂ : r^2 * ‖weight 8 (r • n.val)‖ ≤ 1 := by
    rw [weight, he, Real.norm_of_nonneg (by positivity), show -((8 : ℕ) / (4 : ℝ)) / 2 = -1
      by norm_num, Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  apply (mul_le_of_le_one_left (norm_nonneg _) h₂).trans
  rw [weight, he, Real.norm_of_nonneg (by positivity)]
  norm_num

theorem surface_zero {v : Vector3} (hv : ∀ i, Falls 10 (v i)) :
    Tendsto (surfaceFlux v) atTop (𝓝 0) := by
  choose F he using fun i => (hv i).rep
  let M := ∑ i, ‖F i‖
  let c := angular.real Set.univ
  have ht := ((radial_decay (p := 1/4) (by norm_num)).mul_const M).mul_const c
  rw [zero_mul, zero_mul] at ht
  refine squeeze_zero_norm (fun r => ?_) ht
  rw [surfaceFlux, ← integral_const_mul]
  apply norm_integral_le_of_norm_le_const
  filter_upwards with n
  simp only [normalComponent, Finset.mul_sum, M]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  have hn : ‖n.val i‖ ≤ 1 := (PiLp.norm_apply_le n.val i).trans (by simp)
  rw [he i, norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (sq_nonneg r)]
  apply (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) hn)
    (sq_nonneg r)).trans
  rw [← mul_assoc]
  exact mul_le_mul (area_weight r n) ((F i).norm_coe_le_norm _) (norm_nonneg _) (by positivity)

theorem divergence_zero {v : Vector3} (hc : ∀ i, ContDiff ℝ 1 (v i))
    (hv : ∀ i, Falls 10 (v i)) (hd : Integrable (divergence v)) :
    ∫ x, divergence v x = 0 :=
  tendsto_nhds_unique (surface_limit hc hd) (surface_zero hv)

theorem divergence_nonneg_zero {v : Vector3} (hc : ∀ i, ContDiff ℝ 1 (v i))
    (hv : ∀ i, Falls 10 (v i)) (hd : Integrable (divergence v)) (hp : 0 ≤ divergence v) :
    divergence v = 0 :=
  Measure.eq_of_ae_eq ((integral_eq_zero_iff_of_nonneg hp hd).mp (divergence_zero hc hv hd))
    (continuous_finsetSum _ fun i _ => partialD_continuous (hc i) i) continuous_zero

theorem flat_const_zero (hc : Differentiable ℝ f) (hf : Falls 3 f)
    (hd : ∀ i x, partialD f i x = 0) : f = 0 := by
  have he (x : Space3) : fderiv ℝ f x = 0 := by rw [fderiv_partialD]; simp [hd]
  funext x
  have h : Tendsto f (Bornology.cobounded Space3) (𝓝 (f x)) :=
    tendsto_const_nhds.congr fun y => is_const_of_fderiv_eq_zero hc he x y
  exact tendsto_nhds_unique h (hf.limit (by decide))

end QG.Geometry
