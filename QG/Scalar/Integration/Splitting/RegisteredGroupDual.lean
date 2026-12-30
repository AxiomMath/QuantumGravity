import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.L2Space

/-! Adjoints of bounded operators acting pointwise in Hilbert-space fibres. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Integration.RegisteredSplitting

set_option autoImplicit false

/-- A pointwise representation of a bounded operator gives the pointwise adjoint
representation under the same two Hilbert-space identifications. -/
theorem groupSlice_adjoint {X E F H G : Type*} [MeasurableSpace X] {μ : Measure X}
    [SigmaFinite μ]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (J : H ≃ₗᵢ[ℂ] Lp E 2 μ) (K : G ≃ₗᵢ[ℂ] Lp F 2 μ)
    (T : H →L[ℂ] G) (A : X → E →L[ℂ] F)
    (hT : ∀ u, ∀ᵐ z ∂μ, K (T u) z = A z (J u z))
    (v : G) : ∀ᵐ z ∂μ, J (T.adjoint v) z = (A z).adjoint (K v z) := by
  let p := J (T.adjoint v)
  let q := K v
  have hTest (e : E) (s : Set X) (hs : MeasurableSet s) (hμs : μ s < ∞) :
      IntegrableOn (fun z => ⟪A z e, q z⟫_ℂ) s μ ∧
        (∫ z in s, ⟪e, p z⟫_ℂ ∂μ) = ∫ z in s, ⟪A z e, q z⟫_ℂ ∂μ := by
    let f : Lp E 2 μ := indicatorConstLp 2 hs hμs.ne e
    let u := J.symm f
    have hu : J u = f := J.apply_symm_apply f
    have hInd : ⇑(J u) =ᵐ[μ] s.indicator (fun _ => e) := by
      rw [hu]
      exact indicatorConstLp_coeFn ..
    have hRead : (fun z => ⟪K (T u) z, q z⟫_ℂ) =ᵐ[μ]
        s.indicator (fun z => ⟪A z e, q z⟫_ℂ) := by
      filter_upwards [hT u, hInd] with z hz he
      rw [hz, he]
      by_cases hz' : z ∈ s
      · simp only [Set.indicator_of_mem hz']
      · simp only [Set.indicator_of_notMem hz', map_zero, inner_zero_left]
    refine ⟨(integrable_indicator_iff hs).mp ((L2.integrable_inner (K (T u)) q).congr hRead), ?_⟩
    calc
      (∫ z in s, ⟪e, p z⟫_ℂ ∂μ) = ⟪f, p⟫_ℂ :=
        (L2.inner_indicatorConstLp_eq_setIntegral_inner ℂ p hs e hμs.ne).symm
      _ = ⟪u, T.adjoint v⟫_ℂ := by rw [← hu]; exact J.inner_map_map _ _
      _ = ⟪T u, v⟫_ℂ := T.adjoint_inner_right _ _
      _ = ⟪K (T u), q⟫_ℂ := (K.inner_map_map _ _).symm
      _ = ∫ z in s, ⟪A z e, q z⟫_ℂ ∂μ := by
        rw [L2.inner_def, integral_congr_ae hRead, integral_indicator hs]
  have hPair (e : E) : (fun z => ⟪e, p z⟫_ℂ) =ᵐ[μ] fun z => ⟪A z e, q z⟫_ℂ :=
    ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun _ _ hμs => (integrableOn_Lp_of_measure_ne_top p fact_one_le_two_ennreal.elim
        hμs.ne).const_inner e)
      (fun s hs hμs => (hTest e s hs hμs).1)
      (fun s hs hμs => (hTest e s hs hμs).2)
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq E
  filter_upwards [ae_all_iff.mpr (fun n => hPair (d n))] with z hz
  have hEq : (fun e : E => ⟪e, p z⟫_ℂ) = fun e => ⟪A z e, q z⟫_ℂ :=
    Continuous.ext_on hd (continuous_id.inner continuous_const)
      ((A z).continuous.inner continuous_const) (by rintro _ ⟨n, rfl⟩; exact hz n)
  apply ext_inner_left ℂ
  intro e
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact congrFun hEq e

end QG.Scalar.Integration.RegisteredSplitting
