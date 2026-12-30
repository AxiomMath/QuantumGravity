import QG.Scalar.Scattering.Products.FieldClockForm

/-! Forms approximated in operator norm on both sides of the field span. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c} {out : Bool}
  {q : x.H.E → x.H.E → ℂ}

def FieldStarForm (x : Realized c) (out : Bool) (q : x.H.E → x.H.E → ℂ) : Prop :=
  ∃ T : Op x.H, (∀ u v, ⟪v,T u⟫_ℂ = q u v) ∧
    FieldAction out (fieldFamilies x) (fieldFamilies x) T ∧
    FieldAction out (fieldFamilies x) (fieldFamilies x) T.adjoint

private theorem fieldForm_bound (T : Op x.H) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ u v : x.H.E, ‖⟪v,T u⟫_ℂ‖ ≤ B * ‖u‖ * ‖v‖) : ‖T‖ ≤ B := by
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro u
  have hu := h u (T u)
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, pow_two] at hu
  rcases (norm_nonneg (T u)).eq_or_lt with h₀ | h₀
  · rw [← h₀]
    exact mul_nonneg hB (norm_nonneg _)
  exact le_of_mul_le_mul_right hu h₀

namespace FieldStarForm

theorem mul (z : ℂ) (h : FieldStarForm x out q) :
    FieldStarForm x out (fun u v => z * q u v) := by
  obtain ⟨T,he,ha,hb⟩ := h
  exact ⟨z • T,fun u v => by rw [smul_apply, inner_smul_right, he], ha.smul z,
    by rw [map_smulₛₗ]; exact hb.smul _⟩

theorem cut (h : FieldStarForm x out q) {P : Op x.H} (hP : P.adjoint = P)
    (ha : FieldAction out (fieldFamilies x) (fieldFamilies x) P) :
    FieldStarForm x out (fun u v => q (P u) (P v)) := by
  obtain ⟨T,he,ht,hb⟩ := h
  refine ⟨P*T*P,?_,(ha.mul ht).mul ha,?_⟩
  · intro u v
    rw [mul_apply_eq_comp, mul_apply_eq_comp, ← P.adjoint_inner_left, hP, he]
  · rw [← ContinuousLinearMap.star_eq_adjoint, star_mul, star_mul,
      ContinuousLinearMap.star_eq_adjoint, hP, ContinuousLinearMap.star_eq_adjoint]
    exact ha.mul (hb.mul ha)

theorem sum {ι : Type*} (s : Finset ι) (f : ι → x.H.E → x.H.E → ℂ)
    (h : ∀ i ∈ s, FieldStarForm x out (f i)) :
    FieldStarForm x out (fun u v => ∑ i ∈ s, f i u v) := by
  choose T he ha hb using fun i : s => h i i.property
  refine ⟨∑ i, T i, ?_, FieldAction.sum _ _ (fun i _ => ha i), ?_⟩
  · intro u v
    simp only [sum_apply, inner_sum, he]
    exact Finset.sum_attach s (fun i => f i u v)
  · rw [map_sum]
    exact FieldAction.sum _ _ (fun i _ => hb i)

private theorem limit {ι : Type*} {l : Filter ι} [l.NeBot]
    (f : ι → x.H.E → x.H.E → ℂ) (h : ∀ i, FieldStarForm x out (f i))
    {b : ι → ℝ} (hb : Tendsto b l (𝓝 0)) (hn : ∀ i, 0 ≤ b i)
    (he : ∀ i u v, ‖f i u v - q u v‖ ≤ b i * ‖u‖ * ‖v‖) :
    FieldStarForm x out q := by
  choose T ht ha hd using h
  have hc : Cauchy (Filter.map T l) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩
    let S := {i | b i < ε/2}
    have hS : S ∈ l := hb (gt_mem_nhds (half_pos hε))
    refine ⟨T '' S, Filter.image_mem_map hS, ?_⟩
    rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (fieldForm_bound _ (add_nonneg (hn i) (hn j)) ?_)
      ((add_lt_add hi hj).trans_eq (add_halves ε))
    intro u v
    rw [sub_apply,inner_sub_right,ht,ht,add_mul,add_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (q u v) _).trans
      (add_le_add (he i u v) (by rw [norm_sub_rev]; exact he j u v))
  obtain ⟨T',hT⟩ := cauchy_map_iff_exists_tendsto.mp hc
  have hD : Tendsto (fun i => (T i).adjoint) l (𝓝 T'.adjoint) :=
    (ContinuousLinearMap.adjoint.continuous.tendsto T').comp hT
  refine ⟨T', ?_, fieldFamilies_limit hT ha, fieldFamilies_limit hD hd⟩
  intro u v
  have h₁ : Tendsto (fun i => ⟪v,T i u⟫_ℂ) l (𝓝 ⟪v,T' u⟫_ℂ) :=
    tendsto_const_nhds.inner (((ContinuousLinearMap.apply ℂ x.H.E u).continuous.tendsto _).comp hT)
  apply tendsto_nhds_unique h₁
  rw [tendsto_iff_dist_tendsto_zero]
  have h₂ := (hb.mul_const ‖u‖).mul_const ‖v‖
  rw [zero_mul,zero_mul] at h₂
  exact squeeze_zero (fun _ => dist_nonneg) (fun i => by rw [dist_eq_norm,ht]; exact he i u v) h₂

theorem approx (h : ∀ δ : ℝ, 0 < δ → ∃ r, FieldStarForm x out r ∧
    ∀ u v, ‖r u v - q u v‖ ≤ δ * ‖u‖ * ‖v‖) : FieldStarForm x out q := by
  let b (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hb (n : ℕ) : 0 < b n := by unfold b; positivity
  choose f hF hf using fun n => h (b n) (hb n)
  exact limit f hF tendsto_one_div_add_atTop_nhds_zero_nat (fun i => (hb i).le) hf

theorem tsum {ι : Type*} (f : ι → x.H.E → x.H.E → ℂ) (h : ∀ i, FieldStarForm x out (f i))
    {b : ι → ℝ} (hb : Summable b) (hn : ∀ i, 0 ≤ b i)
    (he : ∀ i u v, ‖f i u v‖ ≤ b i * ‖u‖ * ‖v‖) :
    FieldStarForm x out (fun u v => ∑' i, f i u v) := by
  classical
  choose T ht ha hd using h
  have hs : Summable T := Summable.of_norm_bounded hb fun i =>
    fieldForm_bound _ (hn i) fun u v => by rw [ht]; exact he i u v
  let A (s : Finset ι) := ∑ i ∈ s, T i
  have hT : Tendsto A atTop (𝓝 (∑' i, T i)) := hs.hasSum
  have hD : Tendsto (fun s => (A s).adjoint) atTop (𝓝 (∑' i, T i).adjoint) :=
    (ContinuousLinearMap.adjoint.continuous.tendsto _).comp hT
  refine ⟨_, ?_, fieldFamilies_limit hT (fun s => FieldAction.sum s T (fun i _ => ha i)),
    fieldFamilies_limit hD (fun s => ?_)⟩
  · intro u v
    have hm : HasSum (fun i => f i u v) ⟪v,(∑' i, T i) u⟫_ℂ := by
      have h₁ : Tendsto (fun s => ⟪v,A s u⟫_ℂ) atTop (𝓝 ⟪v,(∑' i, T i) u⟫_ℂ) :=
        tendsto_const_nhds.inner (((ContinuousLinearMap.apply ℂ x.H.E u).continuous.tendsto _).comp hT)
      change Tendsto (fun s : Finset ι => ∑ i ∈ s, f i u v) atTop _
      simpa only [A, sum_apply, inner_sum, ht] using h₁
    exact hm.tsum_eq.symm
  · unfold A
    rw [map_sum]
    exact FieldAction.sum s _ (fun i _ => hd i)

end FieldStarForm
end QG.Scalar.Scattering
