import QG.Scalar.Fields.Probes.Moments.ResponseClockComparison
import QG.Scalar.Fields.Operators.StrongUnitaryComparison
import QG.Scalar.Scattering.Collision.Generators.CoreDense
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadCompression

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral
open private response_moving_clock_deriv from QG.Scalar.Fields.Probes.Moments.ResponseClockComparison
open private spectrum_Iic_tendsto from QG.Scalar.Scattering.Collision.Generators.CoreDense

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- A differentiable core-preserving unitary with the generator commutator
is transported exactly by the joint evolution on the signed interval. -/
theorem broad_weyl_covariance {H : Hilbert} {J : Spectrum H} (hJ : J.nonnegative)
    {A : ℝ → Module.End ℂ (movingEnergyCore J)} {t a : ℝ} {V : ℝ → ℝ → Unitary H H}
    (hId : ∀ r v, V r r v = v)
    (hCompose : ∀ r s t v, V s t (V r s v) = V r t v)
    (hDer : ∀ r s, s ∈ uIcc 0 t → ∀ v : movingEnergyCore J, ∃ w : movingEnergyCore J,
      V r s v.1 = w.1 ∧ HasDerivAt (fun q => V r q v.1) ((Complex.I * (a : ℂ)) • (A s w).1) s)
    (D : ℝ → Unitary H H)
    (hD : ∀ s ∈ uIcc 0 t, ∀ v : movingEnergyCore J, ∃ w : movingEnergyCore J,
      D s v.1 = w.1 ∧ HasDerivAt (fun q => D q v.1)
        ((Complex.I * (a : ℂ)) • ((A s w).1 - D s (A s v).1)) s)
    (v : H.E) : D t (V 0 t v) = V 0 t (D 0 v) := by
  have hTotal : Total (fun u : movingEnergyCore J => u.1) := by
    apply (totalSpan _).mpr
    intro u
    apply mem_closure_of_tendsto (spectrum_Iic_tendsto J u)
    exact Eventually.of_forall fun n => Submodule.subset_span ⟨broadCutCore hJ n u, rfl⟩
  have hVCont (s : ℝ) (hs : s ∈ uIcc 0 t) (u : H.E) :
      ContinuousAt (fun q => V 0 q u) s :=
    unitary_tendsto_of_total hTotal (V 0) (V 0 s)
      (fun w => (hDer 0 s hs w).choose_spec.2.continuousAt) u
  have hDCont (s : ℝ) (hs : s ∈ uIcc 0 t) (u : H.E) : ContinuousAt (fun q => D q u) s :=
    unitary_tendsto_of_total hTotal D (D s) (fun w => (hD s hs w).choose_spec.2.continuousAt) u
  have hCov : (V 0 t).trans (D t) = (D 0).trans (V 0 t) := by
    apply unitaryOnTotal hTotal
    intro u
    let F (s : ℝ) := D s (V 0 s u.1)
    let G (s : ℝ) := (V 0 s).symm (F s)
    let κ := Complex.I * (a : ℂ)
    have hZero (s : ℝ) (hs : s ∈ uIcc 0 t) : HasDerivAt G 0 s := by
      obtain ⟨w, hw, hVu⟩ := hDer 0 s hs u
      obtain ⟨x, hx, hDw⟩ := hD s hs w
      have hFx : F s = x.1 := by simp only [F, hw, hx]
      have hFixedD : HasDerivAt (fun q => D q (V 0 s u.1))
          (κ • ((A s x).1 - D s (A s w).1)) s := by
        rw [hw]
        exact hDw
      have hF : HasDerivAt F (κ • (A s x).1) s := by
        change HasDerivAt (fun q => V 0 q u.1) (κ • (A s w).1) s at hVu
        simpa only [F, map_smul, ← smul_add, sub_add_cancel] using
          response_moving_clock_deriv D (hDCont s hs) hVu hFixedD
      obtain ⟨z, hz, _⟩ := hDer s 0 left_mem_uIcc x
      have hReached : V 0 s z.1 = x.1 := by rw [← hz, hCompose, hId]
      have hPreimage : (V 0 s).symm (F s) = z.1 := by
        apply (V 0 s).injective
        rw [LinearIsometryEquiv.apply_symm_apply, hFx, hReached]
      obtain ⟨x', hx', hVz⟩ := hDer 0 s hs z
      have hxx : x' = x := Subtype.ext (hx'.symm.trans hReached)
      have hFixedV : HasDerivAt (fun q => V 0 q ((V 0 s).symm (F s))) (κ • (A s x).1) s := by
        rw [hPreimage]
        simpa only [hxx] using hVz
      simpa only [G, sub_self, map_zero] using
        inverse_unitary_column_deriv (U := V 0) (hVCont s hs) hFixedV hF
    have hBound := (convex_uIcc (𝕜 := ℝ) 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (C := 0) (f' := fun _ => (0 : H.E)) (fun s hs => (hZero s hs).hasDerivWithinAt)
      (fun _ _ => by simp) left_mem_uIcc right_mem_uIcc
    have hEq : G t = G 0 := by
      apply sub_eq_zero.mp
      exact norm_eq_zero.mp (le_antisymm (by simpa only [zero_mul] using hBound) (norm_nonneg _))
    have hG0 : G 0 = D 0 u.1 := by
      dsimp only [G, F]
      rw [hId]
      apply (V 0 0).injective
      rw [LinearIsometryEquiv.apply_symm_apply, hId]
    simpa only [G, F, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.trans_apply] using
      congrArg (V 0 t) (hEq.trans hG0)
  exact DFunLike.congr_fun hCov v

end QG.Scalar.Dynamics.Radiation
