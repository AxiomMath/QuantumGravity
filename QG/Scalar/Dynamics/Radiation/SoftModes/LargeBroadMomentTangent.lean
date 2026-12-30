import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalTangent

/-! Composition and inversion of fitted tangent implementers. -/

noncomputable section

open Filter
open scoped InnerProductSpace Topology ComplexConjugate

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson
open QG.Scalar.Geometry (amplitudeSpace amplitudePoint)
open private point_repr from QG.Scalar.Geometry.Normalization.EpochProjection

set_option autoImplicit false

local instance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E

private theorem tangent_apply_zero {l : Filter ℕ} (T : ℕ → amplitudeSpace →L[ℝ] amplitudeSpace)
    {B : ℝ} (hB : ∀ᶠ n in l, ‖T n‖ ≤ B) {u : ℕ → amplitudeSpace}
    (hu : Tendsto u l (𝓝 0)) :
    Tendsto (fun n => T n (u n)) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _
    (by simpa only [norm_zero,mul_zero] using hu.norm.const_mul B)
  filter_upwards [hB] with n hn
  exact ((T n).le_opNorm _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))

/-- Sequential physical composition implements the corresponding composition
of the amplitude maps, with inverse convergence in reverse order. -/
theorem FittedTangentAt.trans {H : Hilbert} {S : Sectors H}
    {V U : ℕ → Unitary H H} {l : Filter ℕ}
    (hV : FittedTangentAt S V l) (hU : FittedTangentAt S U l) :
    FittedTangentAt S (fun n => (V n).trans (U n)) l := by
  obtain ⟨T,F,B,hT,hTInv,hB,hW⟩ := hV
  obtain ⟨Q,G,C,hQ,hQInv,hC,hZ⟩ := hU
  refine ⟨fun n => (T n).trans (Q n),F.trans G,B*C,?_,?_,?_,?_⟩
  · intro n u v
    change (⟪Q n (T n u),Q n (T n v)⟫_ℂ).im = _
    rw [hQ,hT]
  · intro u
    change Tendsto (fun n => (T n).symm ((Q n).symm u)) l (𝓝 (F.symm (G.symm u)))
    have hDiff : Tendsto (fun n => (Q n).symm u - G.symm u) l (𝓝 0) := by
      simpa only [sub_self] using (hQInv u).sub (tendsto_const_nhds (x := G.symm u))
    have hMove := tangent_apply_zero (fun n => (T n).symm.toContinuousLinearMap) hB hDiff
    have hSum := hMove.add (hTInv (G.symm u))
    simpa only [ContinuousLinearEquiv.coe_coe,map_sub,sub_add_cancel,zero_add] using hSum
  · filter_upwards [hB,hC] with n hBn hCn
    change ‖(T n).symm.toContinuousLinearMap.comp (Q n).symm.toContinuousLinearMap‖ ≤ B*C
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hBn hCn (Q n).symm.toContinuousLinearMap.opNorm_nonneg
        ((T n).symm.toContinuousLinearMap.opNorm_nonneg.trans hBn))
  · filter_upwards [hW,hZ] with n hW hZ
    intro f g hf hg hfg v
    obtain ⟨a,ha,hPoint⟩ := point_repr (T n (amplitudePoint hf))
    have hQPoint : Q n (amplitudePoint ha) = amplitudePoint hg := by
      rw [hPoint]
      exact hfg
    change S.displacement g (U n (V n v)) = U n (V n (S.displacement f v))
    rw [hZ ha hg hQPoint,hW hf ha hPoint.symm]

private theorem tangent_forward_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (T : E ≃L[ℝ] E)
    (hT : ∀ u v : E, (⟪T u,T v⟫_ℂ).im = (⟪u,v⟫_ℂ).im) :
    ‖T.toContinuousLinearMap‖ ≤ ‖T.symm.toContinuousLinearMap‖ := by
  let A : E →L[ℝ] E := T.toContinuousLinearMap.adjoint
  have hAdj : ‖A‖ = ‖T.toContinuousLinearMap‖ := ContinuousLinearMap.adjoint.norm_map _
  rw [← hAdj]
  apply A.opNorm_le_bound T.symm.toContinuousLinearMap.opNorm_nonneg
  intro u
  change ‖T.toContinuousLinearMap.adjoint u‖ ≤ _
  rw [symplectic_adjoint_apply T hT,norm_smul,norm_neg,Complex.norm_I,one_mul]
  simpa only [ContinuousLinearEquiv.coe_coe,norm_smul,Complex.norm_I,one_mul] using
    (T.symm.toContinuousLinearMap.le_opNorm (Complex.I • u))

/-- The inverse implementer has the inverse tangent and a strongly
convergent inverse amplitude map. -/
theorem FittedTangentAt.symm {H : Hilbert} {S : Sectors H}
    {V : ℕ → Unitary H H} {l : Filter ℕ} (hV : FittedTangentAt S V l) :
    FittedTangentAt S (fun n => (V n).symm) l := by
  obtain ⟨T,F,B,hT,hInv,hB,hW⟩ := hV
  have hForward : ∀ᶠ n in l, ‖(T n).toContinuousLinearMap‖ ≤ B :=
    hB.mono (fun n hn => (tangent_forward_norm (T n) (hT n)).trans hn)
  refine ⟨fun n => (T n).symm,F.symm,B,?_,?_,hForward,?_⟩
  · intro n u v
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using
      (hT n ((T n).symm u) ((T n).symm v)).symm
  · intro u
    change Tendsto (fun n => T n u) l (𝓝 (F u))
    have hDiff : Tendsto (fun n => u - (T n).symm (F u)) l (𝓝 0) := by
      simpa only [LinearIsometryEquiv.symm_apply_apply,sub_self] using
        (tendsto_const_nhds (x := u)).sub (hInv (F u))
    have hMove := tangent_apply_zero (fun n => (T n).toContinuousLinearMap) hForward hDiff
    have hSum := hMove.add (tendsto_const_nhds (x := F u))
    simpa only [ContinuousLinearEquiv.coe_coe,map_sub,ContinuousLinearEquiv.apply_symm_apply,
      sub_add_cancel,zero_add] using hSum
  · filter_upwards [hW] with n hW
    intro f g hf hg hfg v
    have hgf : T n (amplitudePoint hg) = amplitudePoint hf := by
      rw [← hfg,ContinuousLinearEquiv.apply_symm_apply]
    have h := hW hg hf hgf ((V n).symm v)
    rw [LinearIsometryEquiv.apply_symm_apply] at h
    apply (V n).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact h.symm

end QG.Scalar.Dynamics.Radiation
