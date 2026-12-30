import QG.Oscillator.DisplacedScale
import QG.Oscillator.FieldScale
import QG.Oscillator.StrongWeyl
import QG.Spectral.Compact

/-! Continuous families in all integer number graphs. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Oscillator
open ScalarModel Spectral

variable {H : Hilbert} {n g s : ℕ} {hbar : ℝ} {X : Type} [TopologicalSpace X]

/-- A family whose image under every integer number power is defined and continuous. -/
def SmoothFamily (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n) {X : Type} [TopologicalSpace X]
    (f : X → H.E) : Prop :=
  ∀ k : ℕ, ∃ u : X → H.E, Continuous u ∧ ∀ x, Graph (numberOp hh U k) (f x) (u x)

private theorem graph_sub_pair {A : PartialOp H} {v w v' w' : H.E}
    (h : Graph A v w) (h' : Graph A v' w') : Graph A (v - v') (w - w') :=
  Recognition.graphMem.mpr (A.graph.sub_mem (Recognition.graphMem.mp h) (Recognition.graphMem.mp h'))

private theorem numberOp_interpolation (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n) (k : ℕ)
    {v u w : H.E} (hu : Graph (numberOp hh U k) v u) (hw : Graph (numberOp hh U (k+k)) v w) :
    ‖u‖ ^ 2 ≤ ‖v‖ * ‖w‖ := by
  have hA : IsSelfAdjoint (numberOp hh U k) := by
    rw [numberOp_eq]
    exact (basisSpectrum (occupationBasis hh U) (powerWeight k)).real id measurable_id
  obtain ⟨u', hu', hw'⟩ := (numberOp_add hh U k k v w).mp hw
  rw [graphUnique hu' hu] at hw'
  have he := symmetricPair (symmetricOfSelfAdjoint hA) hu hw'
  calc
    ‖u‖ ^ 2 = ‖⟪u, u⟫_ℂ‖ := by simp [inner_self_eq_norm_sq_to_K]
    _ = ‖⟪v, w⟫_ℂ‖ := by rw [he]
    _ ≤ _ := norm_inner_le_norm _ _

/-- Norm continuity and local bounds on all higher number images give number graph continuity. -/
theorem smooth_of_bound (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n) {f : X → H.E}
    (hc : Continuous f)
    (hb : ∀ k : ℕ, ∃ u : X → H.E, (∀ x, Graph (numberOp hh U k) (f x) (u x)) ∧
      ∀ x, ∃ C : ℝ, ∀ᶠ y in 𝓝 x, ‖u y‖ ≤ C) : SmoothFamily hh U f := by
  intro k
  obtain ⟨u, hu, _⟩ := hb k
  obtain ⟨v, hv, hvb⟩ := hb (k + k)
  refine ⟨u, continuous_iff_continuousAt.mpr fun x => ?_, hu⟩
  obtain ⟨C, hC⟩ := hvb x
  have hd : ∀ᶠ y in 𝓝 x, ‖u y - u x‖ ^ 2 ≤ ‖f y - f x‖ * (C + ‖v x‖) :=
    hC.mono fun y hy =>
      (numberOp_interpolation hh U k (graph_sub_pair (hu y) (hu x)) (graph_sub_pair (hv y) (hv x))).trans
        (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hy le_rfl)) (norm_nonneg _))
  have hf₀ : Tendsto (fun y => ‖f y - f x‖ * (C + ‖v x‖)) (𝓝 x) (𝓝 0) := by
    simpa only [sub_self, norm_zero, zero_mul] using
      (((hc.tendsto x).sub_const (f x)).norm.mul_const (C + ‖v x‖))
  have ht := squeeze_zero' (.of_forall fun y => sq_nonneg ‖u y - u x‖) hd hf₀
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  simpa only [dist_eq_norm, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using ht.sqrt

private theorem norm_eventually_le {v : X → H.E} (hv : Continuous v) (x : X) :
    ∀ᶠ y in 𝓝 x, ‖v y‖ ≤ ‖v x‖ + 1 :=
  ((hv.tendsto x).norm).eventually_le_const (lt_add_one _)

namespace SmoothFamily

variable {hh : 0 < hbar} {U : H.E ≃ₗᵢ[ℂ] Osc n} {f : X → H.E}

theorem continuous (hf : SmoothFamily hh U f) : Continuous f := by
  obtain ⟨u, hu, hg⟩ := hf 0
  have he : u = f := funext fun x => (numberOp_zero hh U _ _).mp (hg x)
  simpa only [he] using hu

theorem disp {U : H.E ≃ₗᵢ[ℂ] Osc (g + s)} (hf : SmoothFamily hh U f) (B : Resolution g s)
    {z : X → Label} (hz : Continuous z) :
    SmoothFamily hh U (fun x => QG.Oscillator.disp hh B U (z x) (f x)) := by
  have hc : Continuous (fun x => QG.Oscillator.disp hh B U (z x) (f x)) := by
    simpa only [Function.comp_def] using (continuous_disp hh B U).comp (hz.prodMk hf.continuous)
  apply smooth_of_bound hh U hc
  intro k
  obtain ⟨v, hv, hg⟩ := hf k
  have hex (x : X) : ∃ u, Graph (numberOp hh U k) (QG.Oscillator.disp hh B U (z x) (f x)) u := by
    let R := max ‖B.project (z x).1‖ ‖B.project (z x).2‖
    have hR : 0 ≤ R := (norm_nonneg _).trans (le_max_left _ _)
    obtain ⟨C, _, hC⟩ := disp_number_bound hh B U k R hR
    obtain ⟨u, hu, _⟩ := hC (z x) (le_max_left _ _) (le_max_right _ _) (f x) (v x) (hg x)
    exact ⟨u, hu⟩
  choose u hu using hex
  refine ⟨u, hu, fun x => ?_⟩
  let R := max (‖B.project (z x).1‖ + 1) (‖B.project (z x).2‖ + 1)
  have hR : 0 ≤ R := (by positivity : 0 ≤ ‖B.project (z x).1‖ + 1).trans (le_max_left _ _)
  obtain ⟨C, hC, hbound⟩ := disp_number_bound hh B U k R hR
  have hq := (((continuous_project B).comp hz.fst).tendsto x).norm.eventually_le_const (lt_add_one _)
  have hp := (((continuous_project B).comp hz.snd).tendsto x).norm.eventually_le_const (lt_add_one _)
  refine ⟨C * (‖v x‖ + 1), ?_⟩
  filter_upwards [hq, hp, norm_eventually_le hv x] with y hqy hpy hvy
  obtain ⟨t, ht, hb⟩ := hbound (z y) (hqy.trans (le_max_left _ _)) (hpy.trans (le_max_right _ _)) (f y) (v y) (hg y)
  rw [graphUnique ht (hu y)] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left hvy hC.le)

theorem field {U : H.E ≃ₗᵢ[ℂ] Osc (g + s)} (hf : SmoothFamily hh U f) (B : Resolution g s)
    {z : X → Label} (hz : Continuous z) :
    ∃ w : X → H.E, SmoothFamily hh U w ∧ ∀ x, Graph (fields hh B U (z x)).operator (f x) (w x) := by
  obtain ⟨v₁, _, hv₁⟩ := hf 1
  obtain ⟨_, _, hfirst⟩ := field_number_bound hh B U 0
  have hex (x : X) : ∃ w, Graph (fields hh B U (z x)).operator (f x) w := by
    obtain ⟨w, _, hw, _, _⟩ := hfirst (z x) (f x) (v₁ x) (hv₁ x)
    exact ⟨w, hw⟩
  choose w hw using hex
  refine ⟨w, ?_, hw⟩
  intro k
  obtain ⟨v, hv, hvg⟩ := hf (k + 1)
  obtain ⟨C, _, hC⟩ := field_number_bound hh B U k
  let size (l : Label) := ‖B.project l.1‖ + ‖B.project l.2‖
  have hs : Continuous size :=
    ((continuous_project B).comp continuous_fst).norm.add ((continuous_project B).comp continuous_snd).norm
  have hnorm (l : Label) {a b d e : H.E} (hg : Graph (numberOp hh U (k + 1)) a b)
      (hg₁ : Graph (fields hh B U l).operator a d) (hg₂ : Graph (numberOp hh U k) d e) :
      ‖e‖ ≤ C * size l * ‖b‖ := by
    obtain ⟨d', e', hd', he', hle⟩ := hC l a b hg
    rw [graphUnique hd' hg₁] at he'
    rwa [graphUnique he' hg₂] at hle
  have huₑ (x : X) : ∃ u, Graph (numberOp hh U k) (w x) u := by
    obtain ⟨w', u, hw', hu, _⟩ := hC (z x) (f x) (v x) (hvg x)
    rw [graphUnique hw' (hw x)] at hu
    exact ⟨u, hu⟩
  choose u hu using huₑ
  refine ⟨u, continuous_iff_continuousAt.mpr fun x => ?_, hu⟩
  have hle (y : X) : ‖u y - u x‖ ≤ C * size (z y) * ‖v y - v x‖ + C * size (z y - z x) * ‖v x‖ := by
    obtain ⟨d, e, hd, he, _⟩ := hC (z y) (f x) (v x) (hvg x)
    have h₁ := hnorm (z y) (graph_sub_pair (hvg y) (hvg x)) (graph_sub_pair (hw y) hd)
      (graph_sub_pair (hu y) he)
    have h₂ := hnorm (z y - z x) (hvg x) (field_sub hh B U _ _ (hv₁ x).choose hd (hw x))
      (graph_sub_pair he (hu x))
    rw [show u y - u x = (u y - e) + (e - u x) by abel]
    exact (norm_add_le _ _).trans (add_le_add h₁ h₂)
  have hv₀ : Tendsto (fun y => ‖v y - v x‖) (𝓝 x) (𝓝 0) := by
    simpa only [sub_self, norm_zero] using ((hv.tendsto x).sub_const (v x)).norm
  have hs₀ : Tendsto (fun y => size (z y - z x)) (𝓝 x) (𝓝 0) := by
    have h := (hs.comp (hz.sub (continuous_const (y := z x)))).tendsto x
    simpa only [Function.comp_def, Pi.sub_apply, sub_self, size, Prod.fst_zero, Prod.snd_zero, project_zero, norm_zero, add_zero] using h
  have hlim : Tendsto (fun y => C * size (z y) * ‖v y - v x‖ + C * size (z y - z x) * ‖v x‖)
      (𝓝 x) (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, zero_mul, add_zero] using
      ((((hs.comp hz).tendsto x).const_mul C).mul hv₀).add ((hs₀.const_mul C).mul_const ‖v x‖)
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  simpa only [dist_eq_norm] using squeeze_zero (fun _ => norm_nonneg _) hle hlim

end SmoothFamily
end QG.Oscillator
