import QG.Scalar.Geometry.MassVariation.MassRayWeakContinuity
import QG.Scalar.Geometry.MassVariation.MassRayJointContinuity

/-! Local spatial gradient convergence of the selected weakly continuous ray. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology BoundedContinuousFunction NNReal
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 2048

open private onBranch_full_spatial_jet_bound from QG.Scalar.Geometry.MassVariation.MassRaySpatialJetRecovery
open private scalarValue_lipschitz_uniform from QG.Scalar.Geometry.MassVariation.MassRayJointContinuity
open private spatialDerivative_sub_smooth from QG.Geometry.Constraints.SmoothLift

/-- The first spatial derivative of the selected ray is jointly continuous
even though the encoded time jets give only pointwise time smoothness. -/
theorem onBranch_auxiliary_partialD_ray_continuousOn
    {y w : Amp} {a : Aux} {d : ℝ} {B : ℕ → ℝ} {solve : Amp → Aux}
    (hbranch : Canonical.BH.onBranch y a 6 d B solve)
    (hy : SmoothEnergy y) (hw : SmoothEnergy w) (hn : xNorm 6 w ≤ 1)
    {I : Set ℝ} (hnear : ∀ t ∈ I, xNorm 6 (y+t • w-y) < d) (q : AuxiliarySlot) (i : Axis) :
    ContinuousOn (fun p : ℝ × Space3 => partialD (auxiliarySlot (solve (y+p.1 • w)) q) i p.2)
      (I ×ˢ (univ : Set Space3)) := by
  let F (t : ℝ) := auxiliarySlot (solve (y+t • w)) q
  let D := dirichletValue 3 ∘L dirichletDeriv 5 i
  let E (x : Space3) := BoundedContinuousFunction.evalCLM ℝ x ∘L D
  obtain ⟨U,hU,hUF⟩ := onBranch_weakly_continuous_auxiliary_ray hbranch hy hw hn hnear q
  have he (t : ℝ) (ht : t ∈ I) (u : ScalarCompletion 6) (h : ∀ x, dirichletValue 4 u x = F t x) :
      partialD (F t) i = ⇑(D u) := by
    rw [← funext h, dirichletValue_partialD]
    rfl
  let C := max (B 0) 0
  let M := (Fintype.card (Orders 6) : ℝ) * (Fintype.card (Axis × Axis) : ℝ) * C
  have hC : 0 ≤ C := le_max_right _ _
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hb (t : ℝ) (ht : t ∈ I) : ∃ u : ScalarCompletion 6, ‖u‖ ≤ M ∧
      ∀ x, dirichletValue 4 u x = F t x := by
    have hs := (hbranch.2 _ (fun m => x_add (hy m) (x_smul t (hw m))) (hnear t ht)).1
    have hm := auxiliarySlot_mem (solve (y+t • w)) q
    have hzero : auxiliarySlot (parameterJetAux (fun s => solve (y+s • w)) 0 t) q = F t :=
      funext fun x => by simp only [F, parameterJetAux_apply, iteratedDeriv_zero]
    exact exists_dirichletValue_of_spatial_jets 4 (F t) (hs.regular _ hm).1
      (hs.dirichlet _ hm) hC (fun l hl hl' => hzero ▸
        onBranch_full_spatial_jet_bound hbranch hy hw hn (hnear t ht) 0 q hl hl')
  let R := dirichletForget (by decide : 2 ≤ 5) ∘L dirichletDeriv 5 i
  obtain ⟨L, hL⟩ := scalarValue_lipschitz_uniform (mul_nonneg (norm_nonneg R) hM)
  apply continuousOn_prod_of_continuousOn_lipschitzOnWith' _ L
  · intro t ht
    obtain ⟨u,hu,h⟩ := hb t ht
    change LipschitzOnWith L (partialD (F t) i) univ
    rw [he t ht u h, lipschitzOnWith_univ]
    exact hL (R u) ((R.le_opNorm u).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg R)))
  · intro x _
    exact (hU (E x)).congr (fun t ht => (congrFun (he t ht (U t) (hUF t ht)) x))

/-- On each spatial compact set the selected gradient converges uniformly
to the radial centre as the normalized affine input returns to its centre. -/
theorem onBranch_auxiliary_partialD_ray_eventually_uniformOn_compact
    {y w : Amp} {a : Aux} {d : ℝ} {B : ℕ → ℝ} {solve : Amp → Aux}
    (hbranch : Canonical.BH.onBranch y a 6 d B solve) (hd : 0 < d)
    (hy : SmoothEnergy y) (hw : SmoothEnergy w) (hn : xNorm 6 w ≤ 1)
    (q : AuxiliarySlot) (i : Axis) {K : Set Space3} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ K, ‖partialD (auxiliarySlot (solve (y+t • w)) q) i x -
      partialD (auxiliarySlot a q) i x‖ < ε := by
  let I := Icc (-(d/2)) (d/2)
  have hnear (t : ℝ) (ht : t ∈ I) : xNorm 6 (y+t • w-y) < d := by
    rw [add_comm y, add_sub_cancel_right, xNorm_smul t (hw 6)]
    have htd : |t| ≤ d/2 := abs_le.mpr ht
    exact (mul_le_mul_of_nonneg_left hn (abs_nonneg t)).trans_lt (by rw [mul_one]; linarith)
  have hco := onBranch_auxiliary_partialD_ray_continuousOn hbranch hy hw hn hnear q i
  let f (p : ℝ × Space3) := partialD (auxiliarySlot (solve (y+p.1 • w)) q) i p.2
  have hU : UniformContinuousOn f (I ×ˢ K) :=
    (isCompact_Icc.prod hK).uniformContinuousOn_of_continuous (hco.mono (prod_mono Subset.rfl (subset_univ K)))
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp hU ε hε
  have hz : (0 : ℝ) ∈ I := ⟨by linarith, by linarith⟩
  have hIn : I ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by linarith) (by linarith)
  filter_upwards [hIn, Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht htδ x hx
  have he : dist (t,x) (0,x) < δ := by simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using Metric.mem_ball.mp htδ
  have hb : f (0,x) = partialD (auxiliarySlot a q) i x := by simp [f,hbranch.1]
  simpa only [Real.dist_eq, Real.norm_eq_abs, hb, f] using h (t,x) ⟨ht,hx⟩ (0,x) ⟨hz,hx⟩ he

/-- The selected ray converges strongly in spatial Dirichlet norm if
its gradient increments are asymptotically tight in Lebesgue L². -/
theorem onBranch_auxiliary_partialD_tendsto_of_tight
    {y w : Amp} {a : Aux} {d : ℝ} {B : ℕ → ℝ} {solve : Amp → Aux}
    (hbranch : Canonical.BH.onBranch y a 6 d B solve) (hd : 0 < d)
    (hy : SmoothEnergy y) (hw : SmoothEnergy w) (hn : xNorm 6 w ≤ 1)
    (q : AuxiliarySlot) (i : Axis) :
    let G (t : ℝ) := partialD (auxiliarySlot (solve (y+t • w)) q - auxiliarySlot a q) i
    (∀ η > (0 : ℝ), ∃ K : Set Space3, IsCompact K ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), (∫ x in Kᶜ, ‖G t x‖ ^ (2 : ℕ)) < η) →
    Tendsto (fun t => lpNorm (G t) 2 volume) (𝓝 (0 : ℝ)) (𝓝 0) := by
  intro G htail
  let I := Metric.ball (0 : ℝ) d
  have hnear (t : ℝ) (ht : t ∈ I) : xNorm 6 (y+t • w-y) < d := by
    rw [add_comm y, add_sub_cancel_right, xNorm_smul t (hw 6)]
    have ht' : |t| < d := by simpa only [I, Metric.mem_ball, Real.dist_eq, sub_zero] using ht
    exact (mul_le_mul_of_nonneg_left hn (abs_nonneg t)).trans_lt (by simpa only [mul_one] using ht')
  have hstat (t : ℝ) (ht : t ∈ I) := (hbranch.2 _
    (fun n => x_add (hy n) (x_smul t (hw n))) (hnear t ht)).1
  have hreg (t : ℝ) (ht : t ∈ I) := (hstat t ht).regular _ (auxiliarySlot_mem _ q)
  have h0 : (0 : ℝ) ∈ I := Metric.mem_ball_self hd
  have ha : (∀ n : ℕ, ContDiff ℝ n (auxiliarySlot a q)) ∧
      ∀ i, MemLp (partialD (auxiliarySlot a q) i) 2 volume := by
    have h := hreg 0 h0
    simp only [zero_smul, add_zero, hbranch.1] at h
    exact ⟨h.1,h.2.2⟩
  have he (t : ℝ) (ht : t ∈ I) : G t = partialD (auxiliarySlot (solve (y+t • w)) q) i -
      partialD (auxiliarySlot a q) i :=
    spatialDerivative_sub_smooth (hreg t ht).1 ha.1 [i]
  apply tendsto_order.mpr
  refine ⟨fun z hz => .of_forall (fun _ => hz.trans_le lpNorm_nonneg), fun ε hε => ?_⟩
  obtain ⟨K,hK,hout⟩ := htail (ε^2/2) (by positivity)
  let m : ℝ := (volume K).toReal
  let δ := ε / (2 * (m+1))
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hlocal := onBranch_auxiliary_partialD_ray_eventually_uniformOn_compact
    hbranch hd hy hw hn q i hK hδ
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hd,hout,hlocal] with t ht ho hl
  have hed := he t ht
  have hLp : MemLp (G t) 2 volume := by
    rw [hed]
    exact ((hreg t ht).2.2 i).sub (ha.2 i)
  have hint : Integrable (fun x => ‖G t x‖ ^ (2 : ℕ)) volume := hLp.integrable_norm_pow (by norm_num)
  have hpoint : ∀ x ∈ K, ‖G t x‖ ≤ δ := by
    intro x hx
    rw [hed, Pi.sub_apply]
    exact (hl x hx).le
  have hkin : (∫ x in K, ‖G t x‖ ^ (2 : ℕ)) ≤ m * δ^2 := by
    calc
      _ ≤ ∫ _ in K, δ^2 := setIntegral_mono_on hint.integrableOn
        (integrableOn_const (C := δ^2) (hK.measure_lt_top (μ := volume)).ne) hK.measurableSet
        (fun x hx => pow_le_pow_left₀ (norm_nonneg _) (hpoint x hx) _)
      _ = _ := by rw [setIntegral_const, smul_eq_mul, measureReal_def]
  have hmd : m * δ^2 ≤ ε^2/4 := by
    dsimp only [δ]
    rw [div_pow, ← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < (2 * (m+1))^2)).mpr
    have hm2 : m ≤ (m+1)^2 := by nlinarith [sq_nonneg m]
    nlinarith only [mul_le_mul_of_nonneg_right hm2 (sq_nonneg ε)]
  have hsum := integral_add_compl hK.measurableSet hint
  have htot : (∫ x, ‖G t x‖ ^ (2 : ℕ)) < ε^2 := by
    rw [← hsum]
    linarith only [hkin.trans hmd,ho,sq_pos_of_pos hε]
  have hpow : lpNorm (G t) 2 volume ^ (2 : ℕ) = ∫ x, ‖G t x‖ ^ (2 : ℕ) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hLp.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, pow_two]
    rw [show (2 : ℝ)⁻¹ = 1/2 by norm_num, ← Real.sqrt_eq_rpow,
      Real.mul_self_sqrt (integral_nonneg fun _ => mul_self_nonneg _)]
  exact (sq_lt_sq₀ lpNorm_nonneg hε.le).mp (hpow ▸ htot)

end QG.Scalar.Geometry.Dirichlet
