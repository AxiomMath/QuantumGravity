import QG.Scalar.Scattering.Collision.Occupation.FixedTotalMiddleEvolution
import QG.Scalar.Scattering.Collision.Mixed.MixedRestSpinLimit
import QG.Scalar.Scattering.UpperClock.Operators.UpperGroupIntertwine
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! A graph identity on a core suffices to disintegrate the full signed
evolution. Only strong measurability of the exponentials enters the
integrals. No measurable choice of an unbounded generator is required. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Recognition Spectral
open private stone_zero stone_orbit_deriv stone_graph_orbit from QG.Scalar.Scattering.UpperClock.Operators.UpperGroupIntertwine
open private tendsto_L2_zero_of_dominated from QG.Scalar.Scattering.Collision.Mixed.MixedRestSpinLimit

namespace SectionEvolution

variable {H K : Hilbert} {X : Type} [MeasurableSpace X] [PseudoMetricSpace X]
  [SecondCountableTopology X] [BorelSpace X] {μ : Measure X}

variable (V : X → BoundedInteraction.Group K)
  (hc : ∀ s v, Continuous (fun t => (V t).U s v))

include hc in
private theorem mem (s : ℝ) (f : Lp K.E 2 μ) :
    MemLp (fun t => (V t).U s (f t)) 2 μ := by
  have h : Continuous (fun p : X × K.E => (V p.1).U s p.2) := by
    simpa only [univ_prod_univ, continuousOn_univ] using
      continuousOn_prod_of_continuousOn_lipschitzOnWith'
        (fun p : X × K.E => (V p.1).U s p.2) (s := univ) (t := univ) 1
        (fun t _ => ((V t).U s).isometry.lipschitzWith.lipschitzOnWith)
        (fun v _ => (hc s v).continuousOn)
  refine (Lp.memLp f).mono ?_ (Eventually.of_forall fun t => ((V t).U s).norm_map _ |>.le)
  exact h.comp_aestronglyMeasurable (stronglyMeasurable_id.aestronglyMeasurable.prodMk
    (Lp.aestronglyMeasurable f))

private def act (s : ℝ) (f : Lp K.E 2 μ) : Lp K.E 2 μ :=
  (mem V hc s f).toLp _

private theorem ae_act (s : ℝ) (f : Lp K.E 2 μ) :
    ∀ᵐ t ∂μ, act V hc s f t = (V t).U s (f t) :=
  (mem V hc s f).coeFn_toLp

private theorem act_zero (f : Lp K.E 2 μ) : act V hc 0 f = f :=
  Lp.ext ((ae_act V hc 0 f).mono fun t ht => ht.trans ((V t).zero _))

private theorem act_add (s r : ℝ) (f : Lp K.E 2 μ) :
    act V hc s (act V hc r f) = act V hc (s+r) f := by
  apply Lp.ext
  filter_upwards [ae_act V hc s (act V hc r f),ae_act V hc r f,ae_act V hc (s+r) f] with t h h₁ h₂
  rw [h,h₁,h₂,(V t).add]

private theorem act_norm_sub (s : ℝ) (f g : Lp K.E 2 μ) :
    ‖act V hc s f - act V hc s g‖ = ‖f - g‖ := by
  have he : ∀ᵐ t ∂μ, ‖(act V hc s f - act V hc s g) t‖ = ‖(f - g) t‖ := by
    filter_upwards [Lp.coeFn_sub (act V hc s f) (act V hc s g), Lp.coeFn_sub f g,
      ae_act V hc s f, ae_act V hc s g] with t h h' hf hg
    rw [h,h',Pi.sub_apply,Pi.sub_apply,hf,hg,← map_sub, LinearIsometryEquiv.norm_map]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (he.mono fun _ h => h.le))
    (Lp.norm_le_norm_of_ae_le (he.mono fun _ h => h.ge))

private theorem act_continuous (s : ℝ) :
    Continuous (act V hc s : Lp K.E 2 μ → Lp K.E 2 μ) :=
  Isometry.continuous (isometry_iff_dist_eq.mpr fun f g => by
    rw [dist_eq_norm,dist_eq_norm,act_norm_sub])

private theorem slope_le {T : Spectrum K} {W : BoundedInteraction.Group K} (hW : Stone T W.U)
    {x y : K.E} (h : Graph T.operator x y) (s : ℝ) :
    ‖slope (fun r : ℝ => W.U r x) 0 s‖ ≤ ‖y‖ := by
  have hd := stone_orbit_deriv hW h
  have hh : ‖W.U s x - W.U 0 x‖ ≤ ‖y‖ * ‖s - 0‖ :=
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (hd t).hasDerivWithinAt)
      (fun t _ => by rw [norm_smul, Complex.norm_I, one_mul, LinearIsometryEquiv.norm_map])
      (mem_univ _) (mem_univ _)
  rw [slope_def_module,norm_smul,norm_inv]
  rcases eq_or_ne s 0 with rfl|hs
  · simp
  rw [inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs)), mul_comm]
  exact hh

private theorem act_deriv (T : X → Spectrum K) (hT : ∀ t, Stone (T t) (V t).U)
    {f g : Lp K.E 2 μ} (hfg : ∀ᵐ t ∂μ, Graph (T t).operator (f t) (g t)) :
    HasDerivAt (fun r : ℝ => act V hc r f) (Complex.I • g) 0 := by
  let F (s : ℝ) := slope (fun r : ℝ => act V hc r f) 0 s - Complex.I • g
  have he (s : ℝ) : ∀ᵐ t ∂μ, F s t =
      slope (fun r : ℝ => (V t).U r (f t)) 0 s - Complex.I • g t := by
    simp only [F,slope_def_module]
    filter_upwards [Lp.coeFn_sub ((s-0)⁻¹ • (act V hc s f - act V hc 0 f)) (Complex.I • g),
      Lp.coeFn_smul (s-0)⁻¹ (act V hc s f - act V hc 0 f), Lp.coeFn_smul Complex.I g,
      Lp.coeFn_sub (act V hc s f) (act V hc 0 f),ae_act V hc s f,ae_act V hc 0 f]
      with t h₁ h₂ h₃ h₄ h₅ h₆
    simp only [h₁,h₂,h₃,h₄,h₅,h₆,Pi.smul_apply,Pi.sub_apply]
  have hb : Integrable (fun t => (2 * ‖g t‖)^2) μ := by
    simpa only [mul_pow] using ((Lp.memLp g).integrable_norm_pow (by decide : 2 ≠ 0)).const_mul (2^2)
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_iff_seq_tendsto.mpr
  intro s hs
  refine tendsto_zero_iff_norm_tendsto_zero.mp
    (tendsto_L2_zero_of_dominated (fun n => F (s n)) hb ?_ ?_)
  · intro n
    filter_upwards [hfg,he (s n)] with t ht heq
    rw [heq]
    apply (norm_sub_le _ _).trans
    rw [two_mul,norm_smul,Complex.norm_I,one_mul]
    exact add_le_add_left (slope_le (hT t) ht _) _
  · filter_upwards [hfg,ae_all_iff.mpr fun n => he (s n)] with t ht heq
    simp only [heq]
    exact tendsto_iff_norm_sub_tendsto_zero.mp (((hT t).2 _ _ |>.mpr ht).tendsto_slope.comp hs)

omit [PseudoMetricSpace X] [SecondCountableTopology X] [BorelSpace X] in
private theorem graph_closure {S : Spectrum H} {D : Set H.E} (hD : IsGraphCore S.operator D)
    (J : H.E →L[ℂ] Lp K.E 2 μ) (T : X → Spectrum K)
    (hJ : ∀ u ∈ D, ∀ y, Graph S.operator u y →
      ∀ᵐ t ∂μ, Graph (T t).operator ((J u) t) ((J y) t))
    {u y : H.E} (hu : Graph S.operator u y) :
    ∀ᵐ t ∂μ, Graph (T t).operator ((J u) t) ((J y) t) := by
  obtain ⟨a,b,hab,ha,hb⟩ := hD.approximate hu
  have hl := (J.continuous.tendsto _).comp ha
  have hr := (J.continuous.tendsto _).comp hb
  obtain ⟨σ,hσ,h₁⟩ := (tendstoInMeasure_of_tendsto_Lp hl).exists_seq_tendsto_ae
  obtain ⟨τ,hτ,h₂⟩ := (tendstoInMeasure_of_tendsto_Lp (hr.comp hσ.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [h₁,h₂,ae_all_iff.mpr fun n => hJ _ (hab n).1 _ (hab n).2] with t h₁ h₂ h
  exact graphMem.mpr (((T t).real id measurable_id).isClosed.mem_of_tendsto
    ((h₁.comp hτ.tendsto_atTop).prodMk_nhds h₂)
    (Eventually.of_forall fun n => graphMem.mp (h (σ (τ n)))))

include hc in
/-- Propagate a generator identity on a graph core to the full exponential
at every signed time. The null set may depend on the vector and the time. -/
theorem intertwines {S : Spectrum H} {U : ℝ → Unitary H H} (hU : Stone S U)
    {D : Set H.E} (hD : IsGraphCore S.operator D) (J : H.E →L[ℂ] Lp K.E 2 μ)
    (hJ : ∀ u ∈ D, ∀ y, Graph S.operator u y → ∀ᵐ t ∂μ,
      HasDerivAt (fun s => (V t).U s ((J u) t)) (Complex.I • (J y) t) 0)
    (s : ℝ) (u : H.E) :
    ∀ᵐ t ∂μ, J (U s u) t = (V t).U s ((J u) t) := by
  choose T hT using fun t => Boson.stone_exists (V t).U (V t).add (V t).continuous
  have hgraph (a b : H.E) (h : Graph S.operator a b) :
      ∀ᵐ t ∂μ, Graph (T t).operator ((J a) t) ((J b) t) :=
    graph_closure hD J T
      (fun z hz w hzw => (hJ z hz w hzw).mono fun t ht => ((hT t).2 _ _).mp ht) h
  have hdense : Dense (S.operator.domain : Set H.E) := (S.real id measurable_id).dense_domain
  suffices he : (fun z => J (U s z)) = (fun z => act V hc s (J z)) by
    rw [show J (U s u) = _ from congrFun he u]
    exact ae_act V hc s (J u)
  refine Continuous.ext_on hdense (J.continuous.comp (U s).continuous)
    ((act_continuous V hc s).comp J.continuous) ?_
  intro a ha
  let b := S.operator ⟨a,ha⟩
  have hab : Graph S.operator a b := ⟨ha,rfl⟩
  let f := fun r : ℝ => J (U r a)
  let F := fun r => act V hc (-r) (f r)
  have hF (r : ℝ) : HasDerivAt F 0 r := by
    have h₁ : HasDerivAt f (Complex.I • J (U r b)) r := by
      have hd := (J.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r (stone_orbit_deriv hU hab r)
      change HasDerivAt f (J (Complex.I • U r b)) r at hd
      rwa [map_smul] at hd
    have h₂ := (act_deriv V hc T hT (hgraph _ _ (stone_graph_orbit hU hab r))).scomp_of_eq r
      ((hasDerivAt_id' r).sub_const r) (sub_self r).symm
    let g := fun q => f q - act V hc (q-r) (f r)
    have hg : HasDerivAt g 0 r := by
      have hg := h₁.sub h₂
      rw [one_smul, sub_self] at hg
      exact hg
    have he (q : ℝ) : ‖F q - F r‖ = ‖g q - g r‖ := by
      have hz : g r = 0 := by simp only [g,sub_self,act_zero]
      rw [hz,sub_zero]
      change _ = ‖f q - act V hc (q-r) (f r)‖
      rw [← act_norm_sub V hc (-q) (f q) (act V hc (q-r) (f r))]
      simp only [F,act_add,show -q + (q-r) = -r by ring]
    refine hasDerivAt_iff_tendsto_slope.mpr (tendsto_zero_iff_norm_tendsto_zero.mpr ?_)
    refine (tendsto_zero_iff_norm_tendsto_zero.mp hg.tendsto_slope).congr' (Eventually.of_forall fun q => ?_)
    simp only [slope_def_module,norm_smul,he]
  have hconst := is_const_of_deriv_eq_zero (fun r => (hF r).differentiableAt) (fun r => (hF r).deriv) s 0
  have hk := congrArg (act V hc s) hconst
  simpa only [F,f,act_add,add_neg_cancel,neg_zero,stone_zero hU,act_zero] using hk

end SectionEvolution

end QG.Scalar.Scattering
