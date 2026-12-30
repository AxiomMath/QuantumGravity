import QG.Scalar.Fields.Reconstruction.CausalNormal

/-! The local geodesic endpoint map is a chart near its zero velocity. -/

noncomputable section
open Filter Metric Set
open scoped ContDiff NNReal Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Scalar.Fields

/-- The geodesic endpoint map at one positive date has strict derivative the
same date times the identity. The estimate uses Lipschitz dependence of the
flow and small local Lipschitz constants for the acceleration at rest. -/
theorem exists_geodesic_endpoint_hasStrictFDerivAt {U : Set Four} (hU : IsOpen U)
    {g : Metric4} {p : Four} (hp : p ∈ U)
    (hg : ∀ i j, ContDiffOn ℝ 2 (fun x => g x i j) U) (hn : ∀ x ∈ U, (g x).det ≠ 0) :
    ∃ r > 0, ∃ τ > 0, ∃ Z : Four → ℝ → Four × Four,
      (∀ v ∈ closedBall 0 r, Z v 0 = (p,v) ∧
        ∀ t ∈ Icc 0 τ, (Z v t).1 ∈ U ∧ HasDerivAt (Z v) (geodesicSpray g (Z v t)) t) ∧
      (Z 0 τ).1 = p ∧
      (∀ V ∈ 𝓝 (p, (0 : Four)), ∃ d > 0,
        ∀ v ∈ closedBall 0 d, ∀ t ∈ Icc 0 τ, Z v t ∈ V) ∧
      HasStrictFDerivAt (fun v => (Z v τ).1) (τ • ContinuousLinearMap.id ℝ Four) 0 := by
  obtain ⟨R, hR, T, hT, L, A, hA, hLip⟩ := geodesicSpray_local_flow hU hp hg hn
  let z₀ : Four × Four := (p,0)
  have hzero : z₀ ∈ closedBall z₀ R := mem_closedBall_self hR.le
  have hz₀ : A z₀ 0 = z₀ := (hA z₀ hzero).1
  have htime : ∀ᶠ t in 𝓝 0, t ∈ Ioo (-T) T := isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hT,hT⟩
  have hcont : ContinuousAt (A z₀) 0 := ((hA z₀ hzero).2 0 htime.self_of_nhds).continuousAt
  have hspray : ContDiffAt ℝ 1 (geodesicSpray g) z₀ :=
    (geodesicSpray_contDiffOn hU hg hn z₀ ⟨hp, mem_univ _⟩).contDiffAt
      ((hU.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩)
  obtain ⟨K, S, hS, hSK⟩ := (hspray.hasStrictFDerivAt one_ne_zero).exists_lipschitzOnWith
  have hAS : ∀ᶠ t in 𝓝 0, A z₀ t ∈ S := hcont.tendsto.eventually (hz₀.symm ▸ hS)
  have hstat : A z₀ =ᶠ[𝓝 0] fun _ => z₀ :=
    ODE_solution_unique_of_eventually (v := fun _ => geodesicSpray g) (s := fun _ => S)
      (Eventually.of_forall fun _ => hSK)
      (htime.and hAS |>.mono fun t ht => ⟨(hA z₀ hzero).2 t ht.1, ht.2⟩)
      (Eventually.of_forall fun t => ⟨by simpa [z₀] using hasDerivAt_const t z₀,
        mem_of_mem_nhds hS⟩) hz₀
  obtain ⟨η, hη, hηball⟩ := Metric.eventually_nhds_iff.mp (htime.and hstat)
  let τ := η / 2
  have hτ : 0 < τ := half_pos hη
  have ht (t : ℝ) (ht' : t ∈ Icc 0 τ) : t ∈ Ioo (-T) T ∧ A z₀ t = z₀ := by
    apply hηball
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht'.1]
    exact ht'.2.trans_lt (half_lt_self hη)
  have hclosed {v : Four} (hv : ‖v‖ ≤ R) : (p,v) ∈ closedBall z₀ R := by
    simpa [Metric.mem_closedBall, dist_eq_norm, z₀, Prod.norm_def,
      max_eq_right (norm_nonneg v)] using hv
  have hflowDiff {v w : Four} (hv : ‖v‖ ≤ R) (hw : ‖w‖ ≤ R)
      {t : ℝ} (ht' : t ∈ Icc 0 τ) :
      ‖A (p,v) t - A (p,w) t‖ ≤ (L : ℝ) * ‖v - w‖ := by
    have hl := (lipschitzOnWith_iff_norm_sub_le.mp (hLip t (Ioo_subset_Icc_self (ht t ht').1)))
      (hclosed hv) (hclosed hw)
    simpa [Prod.norm_def, max_eq_right (norm_nonneg (v - w))] using hl
  have hnear {V : Set (Four × Four)} (hV : V ∈ 𝓝 z₀) :
      ∃ d > 0, d ≤ R ∧ ∀ v : Four, ‖v‖ ≤ d → ∀ t ∈ Icc 0 τ, A (p,v) t ∈ V := by
    obtain ⟨d₀, hd₀, hball⟩ := Metric.mem_nhds_iff.mp hV
    let d := min R (d₀ / (2 * (1 + (L : ℝ))))
    have hden : 0 < 2 * (1 + (L : ℝ)) := by positivity
    have hd : 0 < d := lt_min hR (div_pos hd₀ hden)
    have hdR : d ≤ R := min_le_left _ _
    refine ⟨d, hd, hdR, fun v hv t ht' => hball ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, ← (ht t ht').2]
    have hflow := hflowDiff (hv.trans hdR) (by simpa using hR.le : ‖(0 : Four)‖ ≤ R) ht'
    have hL : (L : ℝ) * ‖v‖ ≤ d₀ / 2 := by
      have hv₀ : (1 + (L : ℝ)) * ‖v‖ ≤ d₀ / 2 := by
        have hbound := (le_div_iff₀ hden).mp (hv.trans (min_le_right R _))
        nlinarith only [hbound]
      nlinarith only [hv₀, norm_nonneg v]
    exact (by simpa only [sub_zero, z₀] using hflow : ‖A (p,v) t - A z₀ t‖ ≤ (L : ℝ) * ‖v‖)
      |>.trans_lt (hL.trans_lt (half_lt_self hd₀))
  obtain ⟨r, hr, hrR, hrU⟩ := hnear ((hU.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩)
  refine ⟨r, hr, τ, hτ, fun v => A (p,v), ?_, ?_, ?_, ?_⟩
  · intro v hv
    have hv' : ‖v‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hv
    have hvR := hclosed (hv'.trans hrR)
    exact ⟨(hA _ hvR).1, fun t ht' => ⟨(hrU v hv' t ht').1, (hA _ hvR).2 t (ht t ht').1⟩⟩
  · exact congrArg Prod.fst (ht τ ⟨hτ.le,le_rfl⟩).2
  · intro V hV
    obtain ⟨d, hd, _, h⟩ := hnear hV
    exact ⟨d, hd, fun v hv t ht' => h v (by simpa only [Metric.mem_closedBall, dist_zero_right] using hv) t ht'⟩
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  let k : ℝ≥0 := ⟨c / ((1 + (L : ℝ)) * (1 + τ ^ 2)), by positivity⟩
  have hk : ‖(0 : Four × Four →L[ℝ] Four)‖₊ < k := by
    simp only [nnnorm_zero]
    exact div_pos hc (by positivity)
  obtain ⟨V, hV, hVLip⟩ := (geodesicSpray_acceleration_hasStrictFDerivAt_zero hU hp hg hn)
    |>.exists_lipschitzOnWith_of_nnnorm_lt k hk
  obtain ⟨d, hd, hdR, hnearV⟩ := hnear hV
  filter_upwards [prod_mem_nhds (closedBall_mem_nhds (0 : Four) hd)
    (closedBall_mem_nhds (0 : Four) hd)] with v hvo
  let v₁ := v.1
  let v₂ := v.2
  have hv₁ : ‖v₁‖ ≤ d := by simpa only [Metric.mem_closedBall, dist_zero_right] using hvo.1
  have hv₂ : ‖v₂‖ ≤ d := by simpa only [Metric.mem_closedBall, dist_zero_right] using hvo.2
  have ha₁ := hA (p,v₁) (hclosed (hv₁.trans hdR))
  have ha₂ := hA (p,v₂) (hclosed (hv₂.trans hdR))
  let D : ℝ → Four := fun t => (A (p,v₁) t).2 - (A (p,v₂) t).2
  let P : ℝ → Four := fun t => (A (p,v₁) t).1 - (A (p,v₂) t).1
  let Q : ℝ → Four := fun t => P t - t • (v₁ - v₂)
  let C := (k : ℝ) * (L : ℝ) * ‖v₁ - v₂‖
  have hC : 0 ≤ C := by positivity
  have hD (t : ℝ) (ht' : t ∈ Icc 0 τ) : ‖D t - (v₁ - v₂)‖ ≤ C * t := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t ht' => HasDerivAt.hasDerivWithinAt (HasDerivAt.fun_sub
        (ha₁.2 t (ht t ht').1).snd (ha₂.2 t (ht t ht').1).snd))
      (fun t ht' => by
        have ht'' := Ico_subset_Icc_self ht'
        have hLip' := lipschitzOnWith_iff_norm_sub_le.mp hVLip
          (hnearV v₁ hv₁ t ht'') (hnearV v₂ hv₂ t ht'')
        exact hLip'.trans (by
          change (k : ℝ) * _ ≤ (k : ℝ) * (L : ℝ) * ‖v₁ - v₂‖
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (hflowDiff (hv₁.trans hdR) (hv₂.trans hdR) ht'') k.coe_nonneg))
      t ht'
    simpa only [D, ha₁.1, ha₂.1, sub_zero] using h
  have hQ0 : Q 0 = 0 := by simp [Q, P, ha₁.1, ha₂.1]
  have hQD (t : ℝ) (ht' : t ∈ Icc 0 τ) : HasDerivWithinAt Q (D t - (v₁ - v₂)) (Icc 0 τ) t := by
    apply HasDerivAt.hasDerivWithinAt
    have h₁ : HasDerivAt (fun s => (A (p,v₁) s).1) (A (p,v₁) t).2 t :=
      (ha₁.2 t (ht t ht').1).fst
    have h₂ : HasDerivAt (fun s => (A (p,v₂) s).1) (A (p,v₂) t).2 t :=
      (ha₂.2 t (ht t ht').1).fst
    have hlin : HasDerivAt (fun s : ℝ => s • (v₁ - v₂)) (v₁ - v₂) t := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const (v₁ - v₂))
    exact (h₁.fun_sub h₂).fun_sub hlin
  have hQ := norm_image_sub_le_of_norm_deriv_le_segment' hQD
    (fun t ht' => by
      have he := hD t (Ico_subset_Icc_self ht')
      simpa only [one_smul, D] using he.trans (mul_le_mul_of_nonneg_left ht'.2.le hC))
    τ ⟨hτ.le,le_rfl⟩
  change ‖Q τ‖ ≤ c * ‖v₁ - v₂‖
  have hQ' : ‖Q τ‖ ≤ (C * τ) * τ := by
    simpa only [Q, P, hQ0, sub_zero] using hQ
  refine hQ'.trans ?_
  have hcmp : ((k : ℝ) * (L : ℝ)) * (τ * τ) ≤ c := by
    have hden : 0 < (1 + (L : ℝ)) * (1 + τ ^ 2) := by positivity
    have he : (k : ℝ) * ((1 + (L : ℝ)) * (1 + τ ^ 2)) = c := div_mul_cancel₀ c hden.ne'
    nlinarith only [he, mul_nonneg k.coe_nonneg (mul_nonneg L.coe_nonneg (sq_nonneg τ)),
      k.coe_nonneg, mul_nonneg k.coe_nonneg L.coe_nonneg, mul_nonneg k.coe_nonneg (sq_nonneg τ)]
  rw [show (C * τ) * τ = ((k : ℝ) * (L : ℝ) * (τ * τ)) * ‖v₁ - v₂‖ by dsimp [C]; ring]
  exact mul_le_mul_of_nonneg_right hcmp (norm_nonneg _)

end QG.Scalar.Geometry
