import QG.Approximation.Symbols.Moments

/-! Integrate continuous multipliers on a compact momentum domain. The target can be a table of continuous functions, with uniform control of all its entries. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace QG.Approximation
open ScalarModel

variable {X Y K I : Type*} [TopologicalSpace X] [CompactSpace X]
  [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K]
  [TopologicalSpace Y] (μ : Measure K) [IsFiniteMeasure μ]

theorem compact_integrable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : K → V} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def realIntegral : C(K,ℂ) →L[ℝ] ℝ :=
  let L : C(K,ℂ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => (∫ k, f k ∂μ).re
      map_add' := fun f g => by
        simp only [ContinuousMap.add_apply,
          integral_add (compact_integrable μ f.continuous) (compact_integrable μ g.continuous),
          Complex.add_re]
      map_smul' := fun r f => by
        simp only [ContinuousMap.smul_apply,integral_const_mul,RingHom.id_apply,Complex.real_smul,
          Complex.re_ofReal_mul,smul_eq_mul] }
  L.mkContinuous (μ.real univ) fun f =>
    (Complex.abs_re_le_norm _).trans ((norm_integral_le_of_norm_le_const
      (.of_forall f.norm_coe_le_norm)).trans_eq (mul_comm _ _))

variable [T2Space X] [T2Space K]

def average : C(X × K,ℂ) →L[ℝ] C(X,ℝ) where
  toFun f := (realIntegral μ).compLeftContinuous ℝ X f.curry
  map_add' f g := by
    ext x
    change realIntegral μ (f.curry x + g.curry x) = _
    exact map_add _ _ _
  map_smul' r f := by
    ext x
    change realIntegral μ (r • f.curry x) = _
    exact map_smul _ _ _
  cont := ((realIntegral μ).compLeftContinuous ℝ X).continuous.comp ContinuousMap.continuous_curry

def moments (u : C(K,Y)) (f : I → C(X × K,ℂ)) : C(Y,ℝ) →L[ℝ] (I → C(X,ℝ)) :=
  let P := (Complex.ofRealCLM.compLeftContinuous ℝ (X × K)).comp
    (ContinuousMap.compCLM ℝ ℝ (u.comp ⟨Prod.snd,continuous_snd⟩))
  ContinuousLinearMap.pi fun i =>
    (average μ).comp ((ContinuousLinearMap.mul ℝ _ (f i)).comp P)

theorem moments_apply (u : C(K,Y)) (f : I → C(X × K,ℂ)) (z : C(Y,ℝ))
    (i : I) (x : X) :
    moments μ u f z i x = (∫ k, (z (u k) : ℂ) * f i (x,k) ∂μ).re := by
  change (∫ k, f i (x,k) * (z (u k) : ℂ) ∂μ).re = _
  simp_rw [mul_comm _ (z _ : ℂ)]

theorem moments_tendsto {α : Type*} {l : Filter α} {f : α → I → C(X × K,ℂ)}
    {g : I → C(X × K,ℂ)} (u : C(K,Y)) (z : C(Y,ℝ)) (hf : ∀ i,
      Tendsto (fun a => f a i) l (𝓝 (g i))) :
    Tendsto (fun a => moments μ u (f a) z) l (𝓝 (moments μ u g z)) := by
  let v : C(X × K,ℂ) :=
    (Complex.ofRealCLM.compLeftContinuous ℝ _)
      (z.comp (u.comp ⟨Prod.snd,continuous_snd⟩))
  exact tendsto_pi_nhds.mpr fun i =>
    (average μ).continuous.continuousAt.tendsto.comp ((hf i).mul_const v)

end QG.Approximation
