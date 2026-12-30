import QG.Approximation.Symbols.Radial

/-! Uniqueness and invertibility of the prescribed changes. The ODE estimates are local
along two compact trajectories. -/

noncomputable section
open Set NormedSpace MeasureTheory
namespace QG.Approximation
open ScalarModel

def Motion (D : ShapeFlow) (B : ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt u (u t * D.cutoff (u t) * B) t

namespace Motion
variable {D : ShapeFlow} {B : ℝ} {u v : ℝ → ℝ}

theorem continuousOn (hu : Motion D B u) : ContinuousOn u (Icc (0:ℝ) 1) :=
  fun t ht => (hu t ht).continuousAt.continuousWithinAt

theorem stationary (D : ShapeFlow) (B : ℝ) : Motion D B (fun _ => 0) :=
  fun t _ => by simpa using hasDerivAt_const t (0:ℝ)

theorem endpoint (hu : Motion D B u) (hv : Motion D B v) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    u t = v t ↔ u 0 = v 0 := by
  let F (x : ℝ) := x * D.cutoff x * B
  have hF : ContDiff ℝ 1 F := (contDiff_id.mul (D.smooth 1)).mul contDiff_const
  have hc := (isCompact_Icc.image_of_continuousOn hu.continuousOn).union
    (isCompact_Icc.image_of_continuousOn hv.continuousOn)
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
    hF.locallyLipschitz.locallyLipschitzOn
  have sub : Icc (0:ℝ) t ⊆ Icc 0 1 := Icc_subset_Icc_right ht.2
  constructor
  · intro e
    exact ODE_solution_unique_of_mem_Icc_left (v := fun _ => F) (a := 0) (b := t)
      (s := fun _ => u '' Icc 0 1 ∪ v '' Icc 0 1) (fun _ _ => hK)
      (hu.continuousOn.mono sub) (fun x hx => (hu x (sub (Ioc_subset_Icc_self hx))).hasDerivWithinAt)
      (fun x hx => Or.inl (mem_image_of_mem u (sub (Ioc_subset_Icc_self hx))))
      (hv.continuousOn.mono sub) (fun x hx => (hv x (sub (Ioc_subset_Icc_self hx))).hasDerivWithinAt)
      (fun x hx => Or.inr (mem_image_of_mem v (sub (Ioc_subset_Icc_self hx))))
      e (left_mem_Icc.mpr ht.1)
  · intro e
    exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => F) (a := 0) (b := 1)
      (s := fun _ => u '' Icc 0 1 ∪ v '' Icc 0 1) (fun _ _ => hK)
      hu.continuousOn (fun x hx => (hu x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
      (fun x hx => Or.inl (mem_image_of_mem u (Ico_subset_Icc_self hx)))
      hv.continuousOn (fun x hx => (hv x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
      (fun x hx => Or.inr (mem_image_of_mem v (Ico_subset_Icc_self hx))) e ht

theorem positive (hu : Motion D B u) (h : 0 < u 0) : 0 < u 1 := by
  by_contra! h'
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' zero_le_one hu.continuousOn
    (show 0 ∈ Icc (u 1) (u 0) from ⟨h',h.le⟩)
  exact h.ne' ((hu.endpoint (stationary D B) ht).mp he)

end Motion

variable (D : ShapeFlow) (θ : Parameter)

theorem change_zero : D.change θ.val 0 = 0 := by
  obtain ⟨u, h0, hd, he⟩ := D.radial θ.val θ.property D.pole D.unit 0 le_rfl
  have hu : Motion D (speed D θ.val D.pole) u := hd
  have h1 : u 1 = 0 := (hu.endpoint (Motion.stationary D _) (right_mem_Icc.mpr zero_le_one)).mpr h0
  simpa [h1] using he

theorem change_ray {n : Space3} (hn : ‖n‖ = 1) {r : ℝ} (hr : 0 ≤ r) :
    D.change θ.val (r • n) = ‖D.change θ.val (r • n)‖ • n := by
  rcases hr.eq_or_lt with e|h
  · simp [← e, change_zero]
  obtain ⟨u, h0, hd, he⟩ := D.radial θ.val θ.property n hn r hr
  have hu : Motion D (speed D θ.val n) u := hd
  have h1 := hu.positive (h0.symm ▸ h)
  rw [he, norm_smul, hn, mul_one, Real.norm_of_nonneg (by positivity)]

theorem change_preserves_direction (k : Space3) :
    normalize (D.change θ.val k) = normalize k := by
  by_cases h : k = 0
  · rw [h, change_zero]
  have hn := norm_normalize h
  obtain ⟨u, h0, hd, he⟩ := D.radial θ.val θ.property (normalize k) hn ‖k‖ (norm_nonneg _)
  have hu : Motion D (speed D θ.val (normalize k)) u := hd
  have h1 := hu.positive (h0.symm ▸ norm_pos_iff.mpr h)
  rw [norm_smul_normalize] at he
  rw [he, normalize_smul_of_pos (by positivity)]
  simp

theorem change_injective : Function.Injective (D.change θ.val) := by
  intro x y h
  have hn : normalize x = normalize y := by
    rw [← change_preserves_direction D θ x, h, change_preserves_direction]
  by_cases hx : x = 0
  · rw [hx, normalize_zero_eq_zero] at hn
    exact hx.trans ((normalize_eq_zero_iff y).mp hn.symm).symm
  have hnx := norm_normalize hx
  obtain ⟨u, hu, du, eu⟩ := D.radial θ.val θ.property _ hnx ‖x‖ (norm_nonneg _)
  obtain ⟨v, hv, dv, ev⟩ := D.radial θ.val θ.property _ hnx ‖y‖ (norm_nonneg _)
  rw [norm_smul_normalize] at eu
  conv_lhs at ev => rw [hn, norm_smul_normalize]
  have e : u 1 = v 1 := by
    apply mul_left_cancel₀ (Real.exp_pos (θ.val 0)).ne'
    exact smul_left_injective ℝ (show normalize x ≠ 0 by simpa)
      (eu.symm.trans (h.trans ev))
  have hu' : Motion D (speed D θ.val (normalize x)) u := du
  have e0 := (hu'.endpoint (v := v) dv (right_mem_Icc.mpr zero_le_one)).mp e
  rw [hu, hv] at e0
  calc
    x = ‖x‖ • normalize x := (norm_smul_normalize x).symm
    _ = y := by rw [hn, e0, norm_smul_normalize]

theorem change_surjective {b : ℕ} (t : Shape b) :
    Function.Surjective (D.change (parameter t).val) := by
  intro k
  by_cases hk : k = 0
  · exact ⟨0, (change_zero D _).trans hk.symm⟩
  obtain ⟨C, hC, hc⟩ := cutoff_bound D
  let M := Real.exp (C * (b * Real.exp 1) + b)
  have hM : 0 < M := Real.exp_pos _
  let f (r : ℝ) := ‖D.change (parameter t).val (r • normalize k)‖
  have hf : Continuous f := ((D.regular _ (parameter t).property).continuous.comp
    (continuous_id.smul continuous_const)).norm
  have hlo : f 0 ≤ ‖k‖ := by simp [f, change_zero]
  have hhi : ‖k‖ ≤ f (M * ‖k‖) := by
    apply le_of_mul_le_mul_left _ hM
    have h := inverse_radius_bound D hC hc t ((M * ‖k‖) • normalize k)
    rw [norm_smul, norm_normalize hk, mul_one, Real.norm_of_nonneg (by positivity)] at h
    exact h
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc (show 0 ≤ M * ‖k‖ by positivity)
    hf.continuousOn (show ‖k‖ ∈ Icc (f 0) (f (M * ‖k‖)) from ⟨hlo,hhi⟩)
  refine ⟨r • normalize k, ?_⟩
  rw [change_ray D _ (norm_normalize hk) hr.1]
  exact (congrArg (fun s : ℝ => s • normalize k) he).trans (norm_smul_normalize k)

end QG.Approximation
