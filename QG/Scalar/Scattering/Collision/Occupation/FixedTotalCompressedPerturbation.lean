import QG.Scalar.Scattering.Collision.Generators.StrongInteractionLimit
import QG.Scalar.Scattering.UpperClock.Operators.UpperGroupIntertwine
import QG.Scalar.Scattering.UpperClock.Operators.FiniteCountGroup

/-! Bounded symmetric exponentials are the exact finite-occupation
approximants of the realized perturbed count group. -/

noncomputable section
open Filter NormedSpace
open scoped NNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel Recognition Spectral

variable {H : Hilbert}
local instance fixedTotalCompressedPerturbationRat : NormedAlgebra ℚ (Op H) := NormedAlgebra.restrictScalars ℚ ℂ _

private def boundedExp (T : Op H) (s : ℝ) : Op H :=
  exp (s • (Complex.I • T))

private theorem boundedExp_norm (T : Op H) (hT : IsSelfAdjoint T) (r : ℝ) (v : H.E) :
    ‖boundedExp T r v‖ = ‖v‖ := by
  have hk : r • (Complex.I • T) ∈ skewAdjoint (Op H) := by
    rw [skewAdjoint.mem_iff, star_smul, star_smul, hT.star_eq]
    simp [Complex.conj_I]
  have hu := (Unitary.mem_iff.mp (exp_mem_unitary_of_mem_skewAdjoint hk)).1
  exact ((boundedExp T r).norm_map_iff_adjoint_comp_self.mpr hu) v

private theorem boundedExp_add (T : Op H) (s t : ℝ) (v : H.E) :
    boundedExp T s (boundedExp T t v) = boundedExp T (s+t) v := by
  have h := ((Commute.refl (Complex.I • T)).smul_left s).smul_right t
  simp only [boundedExp, add_smul, exp_add_of_commute h]
  rfl

private theorem boundedExp_zero (T : Op H) (v : H.E) : boundedExp T 0 v = v := by
  simp [boundedExp]

private def boundedExpIsometry (T : Op H) (hT : IsSelfAdjoint T) (s : ℝ) : Iso H H where
  toFun := boundedExp T s
  map_add' := map_add (boundedExp T s)
  map_smul' := map_smul (boundedExp T s)
  norm_map' := boundedExp_norm T hT s

private def boundedExpGroup (T : Op H) (hT : IsSelfAdjoint T) : BoundedInteraction.Group H where
  U s := LinearIsometryEquiv.ofSurjective (boundedExpIsometry T hT s) fun v => by
    refine ⟨boundedExp T (-s) v, ?_⟩
    change boundedExp T s (boundedExp T (-s) v) = v
    rw [boundedExp_add, add_neg_cancel, boundedExp_zero]
  add := boundedExp_add T
  continuous v := by
    change Continuous (fun s => boundedExp T s v)
    unfold boundedExp
    exact (exp_continuous.comp (continuous_id.smul continuous_const)).clm_apply continuous_const

private theorem boundedExpGroup_stone (T : Op H) (hT : IsSelfAdjoint T) :
    ∃ S : Spectrum H, Stone S (boundedExpGroup T hT).U ∧
      ∀ v w, Graph S.operator v w ↔ w = T v := by
  let G := boundedExpGroup T hT
  obtain ⟨S, hS⟩ := Boson.stone_exists G.U G.add G.continuous
  refine ⟨S, hS, fun v w => ?_⟩
  have hd := hasDerivAt_exp_smul_const (𝕂 := ℝ) (Complex.I • T) (0 : ℝ)
  have hv := ((ContinuousLinearMap.apply ℂ H.E v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
  have hderiv : HasDerivAt (fun r => G.U r v) (Complex.I • T v) 0 := by
    change HasDerivAt (fun r => boundedExp T r v) (Complex.I • T v) 0
    simpa only [boundedExp, Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.apply_apply, mul_apply_eq_comp, zero_smul, exp_zero, one_mul, smul_apply]
      using hv
  rw [← hS.2 v w]
  refine ⟨fun h => ?_, fun h => h ▸ hderiv⟩
  exact (smul_right_injective _ Complex.I_ne_zero) (h.unique hderiv)

private theorem boundedExp_perturb (T K : Op H) (hT : IsSelfAdjoint T) (hK : IsSelfAdjoint K)
    (r : ℝ) (v : H.E) :
    (boundedExpGroup T hT).orbit K r v = boundedExp (T+K) r v := by
  obtain ⟨S, hS, hSgraph⟩ := boundedExpGroup_stone T hT
  obtain ⟨U, hU, hUgraph⟩ := (boundedExpGroup T hT).exists_perturbedSpectrum hS hK
  obtain ⟨R, hR, hRgraph⟩ := boundedExpGroup_stone (T+K) (hT.add hK)
  change (boundedExpGroup T hT).orbit K r v = (boundedExpGroup (T+K) (hT.add hK)).U r v
  simpa only [BoundedInteraction.Group.perturb_apply, one_smul, one_mul, one_apply_eq_self] using
    stone_group_intertwines hU hR (1 : Op H) 1 (fun x y h => by
      have ht := (hSgraph x (y-K x)).mp ((hUgraph x y).mp h)
      simpa only [one_smul, one_apply_eq_self] using (hRgraph x y).mpr (by
        rw [add_apply]
        exact eq_add_of_sub_eq ht)) r v

/-- Strong convergence of the one-step count groups and of a bounded
symmetric perturbation yields strong convergence of the exponentials of the
literal sums of the two compressed generators. -/
theorem finiteCount_perturbed_exponent_tendsto (A : FiniteCount.Action H)
    (B : ℕ → Op H) (K : Op H) (hB : ∀ N, IsSelfAdjoint (B N)) (hK : IsSelfAdjoint K)
    {C : ℝ≥0} (hC : ∀ N, ‖B N‖₊ ≤ C)
    (hlim : ∀ v, Tendsto (fun N => B N v) atTop (𝓝 (K v))) (s : ℝ) (v : H.E) :
    let G : BoundedInteraction.Group H :=
      ⟨A.unitaryGroup, A.unitaryGroup_add, A.unitaryGroup_continuous⟩
    Tendsto (fun N => exp (s • (Complex.I • (A.compression N+B N))) v) atTop
      (𝓝 ((G.perturb K hK).U s v)) := by
  intro G
  let F (N : ℕ) := boundedExpGroup (A.compression N) (A.selfAdjoint N)
  have hg (r : ℝ) (u : H.E) : Tendsto (fun N => (F N).U r u) atTop (𝓝 (G.U r u)) :=
    A.unitaryGroup_tendsto r u
  have h := BoundedInteraction.Group.orbit_tendsto F G B K hC hg hlim s v
  exact h.congr (fun N => boundedExp_perturb (A.compression N) (B N) (A.selfAdjoint N) (hB N) s v)

end QG.Scalar.Scattering
