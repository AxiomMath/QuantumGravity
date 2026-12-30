import QG.Scalar.Fields.Returns.Laws.CoherentPhysicalCharge
import QG.Boson.AmpSpace
import QG.Boson.Ordinary

/-! Real adjoint transport and the vacuum covariance of the fitted tangent. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral

local instance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E

/-- The symplectic form is the imaginary part of the complex pairing.
Its preservation identifies the real Hilbert adjoint by the inverse. -/
theorem symplectic_adjoint_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (S : E ≃L[ℝ] E)
    (hS : ∀ u v : E, (⟪S u,S v⟫_ℂ).im = (⟪u,v⟫_ℂ).im) (v : E) :
    S.toContinuousLinearMap.adjoint v = (-Complex.I) • S.symm (Complex.I • v) := by
  apply ext_inner_left ℝ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right,real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ,
    inner_smul_right]
  have h := hS u (S.symm (Complex.I • v))
  rw [S.apply_symm_apply,inner_smul_right] at h
  simp only [RCLike.re_to_complex,Complex.neg_re,Complex.I_re,
    Complex.I_im,Complex.mul_re,zero_mul,neg_mul,one_mul,zero_sub,neg_neg] at *
  simpa only [Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add,ContinuousLinearEquiv.coe_coe] using h

/-- A uniform inverse bound carries convergence of moving one-particle
labels through strong convergence of the inverse tangent. -/
theorem symplectic_adjoint_tendsto {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {ι : Type*} {l : Filter ι}
    (S : ι → E ≃L[ℝ] E) (F : E ≃ₗᵢ[ℂ] E)
    (hS : ∀ n u v, (⟪S n u,S n v⟫_ℂ).im = (⟪u,v⟫_ℂ).im)
    (hInv : ∀ u, Tendsto (fun n => (S n).symm u) l (𝓝 (F.symm u)))
    {M : ℝ} (hM : ∀ᶠ n in l, ‖(S n).symm.toContinuousLinearMap‖ ≤ M)
    {g : ι → E} {p : E} (hg : Tendsto g l (𝓝 p)) :
    Tendsto (fun n => (S n).toContinuousLinearMap.adjoint (g n)) l (𝓝 (F.symm p)) := by
  have hgI : Tendsto (fun n => Complex.I • g n) l (𝓝 (Complex.I • p)) :=
    hg.const_smul _
  have h₁ : Tendsto
      (fun n => ‖(S n).symm (Complex.I • g n) - (S n).symm (Complex.I • p)‖) l (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _
      (by simpa only [sub_self,norm_zero,mul_zero] using (hgI.sub
        (tendsto_const_nhds (x := (Complex.I : ℂ) • p))).norm.const_mul M)
    filter_upwards [hM] with n hn
    rw [← map_sub]
    exact ((S n).symm.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  have h₂ := (tendsto_zero_iff_norm_tendsto_zero.mpr h₁).add (hInv (Complex.I • p))
  have h₂' : Tendsto (fun n => (S n).symm (Complex.I • g n)) l (𝓝 (F.symm (Complex.I • p))) := by
    simpa only [sub_add_cancel,zero_add] using h₂
  simp_rw [fun n => symplectic_adjoint_apply (S n) (hS n)]
  simpa only [map_smul, smul_smul, neg_mul, Complex.I_mul_I, neg_neg,one_smul] using
    h₂'.const_smul (-Complex.I)

/-- For real charge multipliers the physical one-particle pairings are
real. This identity includes zero residual amplitude. -/
theorem charge_label_pairing (r : Amp) (p q : Space3 → ℝ) :
    pairAmp (weightedAmp r p) (weightedAmp r q) =
      ((∫ k, p k * q k * sq r k : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  unfold pairAmp
  apply integral_congr_ae
  refine ae_of_all _ fun k => ?_
  simp only [weightedAmp, Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal,
    ScalarModel.sq, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  ring

end QG.Scalar.Dynamics.Radiation
