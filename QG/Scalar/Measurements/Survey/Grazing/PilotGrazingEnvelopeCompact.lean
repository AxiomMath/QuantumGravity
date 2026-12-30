import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingModulate
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.Ascoli

/-! Compactness of the closed boxes of grazing-envelope seminorms. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Metric Set QG.ScalarModel
open scoped ContDiff NNReal SchwartzMap Topology

set_option autoImplicit false

private abbrev EnvelopeJet (n : ℕ) := Space3 [×n]→L[ℝ] ℂ

private theorem envelopeJetFiniteDimensional (n : ℕ) : FiniteDimensional ℝ (EnvelopeJet n) := by
  induction n with
  | zero =>
    let e := continuousMultilinearCurryFin0 ℝ Space3 ℂ
    exact FiniteDimensional.of_injective e.toLinearEquiv.toLinearMap e.injective
  | succ n ih =>
    let _ : FiniteDimensional ℝ (EnvelopeJet n) := ih
    let incl : (Space3 →L[ℝ] EnvelopeJet n) →ₗ[ℝ] (Space3 →ₗ[ℝ] EnvelopeJet n) :=
      ContinuousLinearMap.coeLM ℝ
    have hIncl : Function.Injective incl := ContinuousLinearMap.coe_injective
    let _ : FiniteDimensional ℝ (Space3 →L[ℝ] EnvelopeJet n) :=
      FiniteDimensional.of_injective (V₂ := Space3 →ₗ[ℝ] EnvelopeJet n) incl hIncl
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => Space3) ℂ
    exact FiniteDimensional.of_injective e.toLinearEquiv.toLinearMap e.injective

/-- The derivative bounds yield compact convergence on every closed ball. -/
private theorem envelopeUniformOnBall {ι : Type} {l : Filter ι} {n : ℕ}
    {F : ι → Space3 → EnvelopeJet n} {G : Space3 → EnvelopeJet n}
    (h : ∀ x, Tendsto (fun f => F f x) l (𝓝 (G x))) {C : ℝ≥0}
    (hLip : ∀ f, LipschitzWith C (F f)) (R : ℝ) :
    TendstoUniformlyOn F G l (closedBall 0 R) := by
  let K := closedBall (0 : Space3) R
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  apply tendstoUniformlyOn_iff_restrict.mpr
  have hModulus : Tendsto (fun d : ℝ => (C:ℝ) * d) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun d : ℝ => (C:ℝ) * d) := continuous_const.mul continuous_id
    simpa only [mul_zero] using hc.tendsto (0 : ℝ)
  have hEqui : Equicontinuous (fun f (x : K) => F f x) :=
    Metric.equicontinuous_of_continuity_modulus _ hModulus _ fun x y f =>
      (hLip f).dist_le_mul x y
  apply UniformFun.tendsto_iff_tendstoUniformly.mp
  exact (hEqui.tendsto_uniformFun_iff_pi l _).mpr (tendsto_pi_nhds.mpr fun x => h x)

theorem pilotGrazingEnvelopeCompact (S : ℕ × ℕ → ℝ) :
    ∃ U : Set 𝓢(Space3, ℂ), IsCompact U ∧
    ∀ f : 𝓢(Space3, ℂ), (∀ a, schwartzSeminormFamily ℝ Space3 ℂ a f ≤ S a) → f ∈ U := by
  let U : Set 𝓢(Space3, ℂ) := {f | ∀ a, schwartzSeminormFamily ℝ Space3 ℂ a f ≤ S a}
  refine ⟨U, ?_, fun _ hf => hf⟩
  apply isCompact_iff_isCompact_univ.mpr
  apply isCompact_iff_ultrafilter_le_nhds'.mpr
  intro L _
  let F (n : ℕ) (f : U) := iteratedFDeriv ℝ n (f.val : Space3 → ℂ)
  have hBound (k n : ℕ) (f : U) (x : Space3) : ‖x‖^k * ‖F n f x‖ ≤ S (k,n) :=
    (SchwartzMap.le_seminorm ℝ k n f.val x).trans (f.property (k,n))
  have hPoint (n : ℕ) (x : Space3) :
      ∃ D : EnvelopeJet n, Tendsto (fun f => F n f x) (L : Filter U) (𝓝 D) := by
    let _ := envelopeJetFiniteDimensional n
    have hMem : closedBall (0 : EnvelopeJet n) (S (0,n)) ∈
        Ultrafilter.map (fun f => F n f x) L := by
      apply Ultrafilter.mem_map.mpr
      exact Eventually.of_forall fun f => mem_closedBall_zero_iff.mpr
        (by simpa only [pow_zero, one_mul] using hBound 0 n f x)
    obtain ⟨D, _, hD⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ hMem
    exact ⟨D, hD⟩
  choose D hD using hPoint
  have hLimit (k n : ℕ) (x : Space3) : ‖x‖^k * ‖D n x‖ ≤ S (k,n) :=
    le_of_tendsto_of_tendsto' ((hD n x).norm.const_mul _) tendsto_const_nhds (fun f => hBound k n f x)
  have hOnBall (n : ℕ) (R : ℝ) :
      TendstoUniformlyOn (F n) (D n) (L : Filter U) (closedBall 0 R) := by
    let C : ℝ≥0 := ⟨max 0 (S (0,n+1)), le_max_left _ _⟩
    apply envelopeUniformOnBall (hD n) (C := C) _ R
    intro f
    apply lipschitzWith_of_nnnorm_fderiv_le
      ((f.val.smooth ⊤).differentiable_iteratedFDeriv (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)))
    intro x
    change ‖fderiv ℝ (F n f) x‖ ≤ (C : ℝ)
    rw [norm_fderiv_iteratedFDeriv]
    exact (by simpa only [F, pow_zero, one_mul] using hBound 0 (n+1) f x :
      ‖iteratedFDeriv ℝ (n+1) (f.val : Space3 → ℂ) x‖ ≤ S (0,n+1)).trans (le_max_right _ _)
  have hWeighted (k n : ℕ) (e : ℝ) (he : 0 < e) :
      ∀ᶠ f in (L : Filter U), ∀ x, ‖x‖^k * ‖F n f x - D n x‖ ≤ e := by
    let R := 1 + |2*S (k+1,n)| / e
    have hR : 0 < R := by dsimp only [R]; positivity
    have hTailRadius : 2*S (k+1,n) ≤ R*e := by
      dsimp only [R]
      rw [add_mul, div_mul_cancel₀ _ he.ne']
      exact (le_abs_self _).trans (le_add_of_nonneg_left (by positivity))
    have hLocal := Metric.tendstoUniformlyOn_iff.mp (hOnBall n R)
      (e / R^k) (div_pos he (pow_pos hR _))
    filter_upwards [hLocal] with f hf x
    by_cases hx : x ∈ closedBall (0 : Space3) R
    · have hd := hf x hx
      rw [dist_comm, dist_eq_norm] at hd
      calc
        _ ≤ R^k * (e / R^k) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hx) _) hd.le
            (norm_nonneg _) (pow_nonneg hR.le _)
        _ = e := by field_simp
    · have hx' : R ≤ ‖x‖ := (lt_of_not_ge (fun hx' => hx (mem_closedBall_zero_iff.mpr hx'))).le
      have hxn : 0 < ‖x‖ := hR.trans_le hx'
      apply le_of_mul_le_mul_left _ hxn
      calc
        ‖x‖ * (‖x‖^k * ‖F n f x - D n x‖) =
            ‖x‖^(k+1) * ‖F n f x - D n x‖ := by rw [pow_succ]; ring
        _ ≤ ‖x‖^(k+1) * (‖F n f x‖ + ‖D n x‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
        _ ≤ 2*S (k+1,n) := by
          rw [mul_add]
          linarith only [hBound (k+1) n f x, hLimit (k+1) n x]
        _ ≤ R*e := hTailRadius
        _ ≤ ‖x‖*e := mul_le_mul_of_nonneg_right hx' he.le
  have hUniform (n : ℕ) : TendstoUniformly (F n) (D n) (L : Filter U) := by
    apply Metric.tendstoUniformly_iff.mpr
    intro e he
    filter_upwards [hWeighted 0 n (e/2) (half_pos he)] with f hf x
    rw [dist_comm, dist_eq_norm]
    have hx := hf x
    rw [pow_zero, one_mul] at hx
    exact hx.trans_lt (half_lt_self he)
  let u (x : Space3) : ℂ := (D 0 x).curry0
  have hTaylor : HasFTaylorSeriesUpTo ∞ u (fun x n => D n x) := by
    refine ⟨fun _ => rfl, fun n _ x => ?_, fun n _ => ?_⟩
    · let curry := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => Space3) ℂ
      exact hasFDerivAt_of_tendstoUniformly
        (curry.isometry.uniformContinuous.comp_tendstoUniformly (hUniform (n+1)))
        (fun f x => (f.val.smooth ⊤).ftaylorSeries.fderiv n
          (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)) x) (hD n) x
    · exact (hUniform n).continuous (Eventually.of_forall fun f : U =>
        (f.val.smooth n).continuous_iteratedFDeriv le_rfl).frequently
  have hDeriv (n : ℕ) (x : Space3) : iteratedFDeriv ℝ n u x = D n x :=
    (hTaylor.eq_iteratedFDeriv (by simp) x).symm
  let g : 𝓢(Space3, ℂ) := ⟨u, hTaylor.contDiff, fun k n => ⟨S (k,n), fun x => by
    rw [hDeriv]
    exact hLimit k n x⟩⟩
  have hg : g ∈ U := by
    rintro ⟨k,n⟩
    have hNonneg : 0 ≤ S (k,n) :=
      (mul_nonneg (pow_nonneg (norm_nonneg (0 : Space3)) _) (norm_nonneg _)).trans (hLimit k n 0)
    apply SchwartzMap.seminorm_le_bound ℝ k n g hNonneg
    intro x
    change ‖x‖^k * ‖iteratedFDeriv ℝ n u x‖ ≤ S (k,n)
    rw [hDeriv]
    exact hLimit k n x
  refine ⟨⟨g,hg⟩, mem_univ _, tendsto_subtype_rng.mpr ?_⟩
  apply ((schwartz_withSeminorms ℝ Space3 ℂ).tendsto_nhds _ _).mpr
  rintro ⟨k,n⟩ e he
  filter_upwards [hWeighted k n (e/2) (half_pos he)] with f hf
  refine (SchwartzMap.seminorm_le_bound ℝ k n (f.val-g) (half_pos he).le ?_).trans_lt (half_lt_self he)
  intro x
  change ‖x‖^k * ‖iteratedFDeriv ℝ n (fun x => f.val x - u x) x‖ ≤ e/2
  have hgu : ContDiff ℝ n u := g.smooth n
  rw [fun_iteratedFDeriv_sub_apply (f.val.smooth n).contDiffAt hgu.contDiffAt, hDeriv]
  exact hf x

end QG.Scalar.Measurements.Stations
