import QG.Scalar.Scattering.Reserves.FittedFibreSumFields
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialBundleCuts

/-! Contractive operator fields act on the physical momentum bundle.
The initial and final identities imply that this action restricts to the
original positive Fock range in both directions. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical QG.Scalar.Binding
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering

open BindingSourceBundle (InternalFibre MomentumBundle)
open private trialBundleLift_adjoint from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialBundleCuts
local notation "K" => internalFibreHilbert

section Bundle

variable [MeasurableSpace InternalFibre] [BorelSpace InternalFibre]
variable (A : Space3 → Op K)
  (hMeas : ∀ (w : Space3 → InternalFibre), Measurable w → Measurable (fun P => A P (w P)))
  (hNorm : ∀ P v, ‖A P v‖ ≤ ‖v‖)

include hMeas hNorm in
private theorem fibreContraction_memLp (v : MomentumBundle) :
    MemLp (fun P => A P (v P)) 2 (volume : Measure Space3) := by
  let : TopologicalSpace.SeparableSpace InternalFibre := internalFibreHilbert.separable
  have hv := Lp.aestronglyMeasurable v
  have hm := (hMeas (hv.mk v) hv.stronglyMeasurable_mk.measurable).stronglyMeasurable
  have hmv : AEStronglyMeasurable (fun P => A P (v P)) (volume : Measure Space3) :=
    hm.aestronglyMeasurable.congr (hv.ae_eq_mk.symm.mono fun P he => congrArg (A P) he)
  exact (Lp.memLp v).norm.mono' hmv (Eventually.of_forall fun P => hNorm P (v P))

include hMeas hNorm in
private def fibreContractionLinear : MomentumBundle →ₗ[ℂ] MomentumBundle where
  toFun v := (fibreContraction_memLp A hMeas hNorm v).toLp _
  map_add' v w := by
    let r (u : MomentumBundle) := (fibreContraction_memLp A hMeas hNorm u).toLp _
    change r (v + w) = r v + r w
    apply Lp.ext
    filter_upwards [(fibreContraction_memLp A hMeas hNorm (v + w)).coeFn_toLp,
      (fibreContraction_memLp A hMeas hNorm v).coeFn_toLp,
      (fibreContraction_memLp A hMeas hNorm w).coeFn_toLp,
      Lp.coeFn_add v w, Lp.coeFn_add (r v) (r w)] with P h₁ h₂ h₃ h₄ h₅
    change r (v + w) P = A P ((v + w) P) at h₁
    change r v P = A P (v P) at h₂
    change r w P = A P (w P) at h₃
    change r (v + w) P = (r v + r w) P
    rw [h₁, h₅]
    change A P ((v + w) P) = r v P + r w P
    change (v + w) P = v P + w P at h₄
    rw [h₂, h₃, h₄, map_add]
  map_smul' z v := by
    let r (u : MomentumBundle) := (fibreContraction_memLp A hMeas hNorm u).toLp _
    change r (z • v) = z • r v
    apply Lp.ext
    filter_upwards [(fibreContraction_memLp A hMeas hNorm (z • v)).coeFn_toLp,
      (fibreContraction_memLp A hMeas hNorm v).coeFn_toLp,
      Lp.coeFn_smul z v, Lp.coeFn_smul z (r v)] with P h₁ h₂ h₃ h₄
    change r (z • v) P = A P ((z • v) P) at h₁
    change r v P = A P (v P) at h₂
    change r (z • v) P = (z • r v) P
    rw [h₁, h₄]
    change A P ((z • v) P) = z • r v P
    change (z • v) P = z • v P at h₃
    rw [h₂, h₃, map_smul]

private def fibreContractionBundle : MomentumBundle →L[ℂ] MomentumBundle :=
  (fibreContractionLinear A hMeas hNorm).mkContinuous 1 fun v => by
    rw [one_mul]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(fibreContraction_memLp A hMeas hNorm v).coeFn_toLp] with P hp
    let r := (fibreContraction_memLp A hMeas hNorm v).toLp _
    change r P = A P (v P) at hp
    change ‖r P‖ ≤ ‖v P‖
    rw [hp]
    exact hNorm P (v P)

private theorem fibreContractionBundle_ae (v : MomentumBundle) :
    fibreContractionBundle A hMeas hNorm v =ᵐ[volume] fun P => A P (v P) :=
  (fibreContraction_memLp A hMeas hNorm v).coeFn_toLp

end Bundle

section Compression

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] [CompleteSpace E] [CompleteSpace F]

private theorem map_supported_by_compression (J : E →ₗᵢ[ℂ] F) (A : F →L[ℂ] F)
    (T : E →L[ℂ] E)
    (h : A.adjoint ∘L A = J.toContinuousLinearMap ∘L T ∘L J.toContinuousLinearMap.adjoint)
    (v : F) : A (J (J.toContinuousLinearMap.adjoint v)) = A v := by
  let j := J.toContinuousLinearMap
  have hj (v : E) : j.adjoint (J v) = v :=
    DFunLike.congr_fun J.adjoint_comp_self v
  have hv : v - J (j.adjoint v) ∈ (A.adjoint ∘L A).ker := by
    rw [h]
    change J (T (j.adjoint (v - J (j.adjoint v)))) = 0
    rw [map_sub, hj, sub_self, map_zero, map_zero]
  rw [ContinuousLinearMap.ker_adjoint_comp_self] at hv
  change A (v - J (j.adjoint v)) = 0 at hv
  rw [map_sub, sub_eq_zero] at hv
  exact hv.symm

private theorem extended_adjoint (J : E →ₗᵢ[ℂ] F) (A : E →L[ℂ] E) :
    (J.toContinuousLinearMap ∘L A ∘L J.toContinuousLinearMap.adjoint).adjoint =
      J.toContinuousLinearMap ∘L A.adjoint ∘L J.toContinuousLinearMap.adjoint := by
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc]

end Compression

private theorem trialBundleLift_injective {c : Constants} (x : Realized c) :
    Function.Injective (trialBundleLift x) := by
  intro T U h
  apply ContinuousLinearMap.ext
  intro v
  apply (trialPositiveBundle x).injective
  rw [← trialBundleLift_apply x, h, trialBundleLift_apply x]

set_option maxHeartbeats 900000 in
/-- A contractive fibre field with the original compressed initial and
final projections defines an operator on the positive Fock sector, with
the original forward and adjoint actions on its bundle vectors. -/
theorem exists_fittedFibrePositiveMap
    [MeasurableSpace InternalFibre] [BorelSpace InternalFibre]
    {c : Constants} (x : Realized c) (T U : trialPositive x →L[ℂ] trialPositive x)
    (X Z A : Space3 → Op K)
    (hT : ∀ w, trialBundleLift x T w =ᵐ[volume] fun P => X P (w P))
    (hU : ∀ w, trialBundleLift x U w =ᵐ[volume] fun P => Z P (w P))
    (hMeas : ∀ w : Space3 → InternalFibre, Measurable w →
      Measurable (fun P => A P (w P)) ∧ Measurable (fun P => (A P).adjoint (w P)))
    (hNorm : ∀ P v, ‖A P v‖ ≤ ‖v‖ ∧ ‖(A P).adjoint v‖ ≤ ‖v‖)
    (hSpec : ∀ᵐ P ∂volume, (A P).adjoint * A P = X P ∧ A P * (A P).adjoint = Z P) :
    ∃ R : trialPositive x →L[ℂ] trialPositive x, R.adjoint * R = T ∧ R * R.adjoint = U ∧
      (∀ v, trialPositiveBundle x (R v) =ᵐ[volume] fun P => A P (trialPositiveBundle x v P)) ∧
      (∀ v, trialPositiveBundle x (R.adjoint v) =ᵐ[volume]
        fun P => (A P).adjoint (trialPositiveBundle x v P)) := by
  let M := fibreContractionBundle A (fun w hw => (hMeas w hw).1) (fun P v => (hNorm P v).1)
  let N := fibreContractionBundle (fun P => (A P).adjoint) (fun w hw => (hMeas w hw).2)
    (fun P v => (hNorm P v).2)
  have hM (w : MomentumBundle) : M w =ᵐ[volume] fun P => A P (w P) :=
    fibreContractionBundle_ae A _ _ w
  have hN (w : MomentumBundle) : N w =ᵐ[volume] fun P => (A P).adjoint (w P) :=
    fibreContractionBundle_ae _ _ _ w
  have hAdj : M.adjoint = N := by
    ext v : 1
    apply ext_inner_left ℂ
    intro u
    rw [M.adjoint_inner_right, L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hM u, hN v] with P hu hv
    change ⟪M u P, v P⟫_ℂ = ⟪u P, N v P⟫_ℂ
    rw [hu, hv, (A P).adjoint_inner_right]
  have hInitial : N * M = trialBundleLift x T := by
    ext w : 1
    apply Lp.ext
    change N (M w) =ᵐ[volume] trialBundleLift x T w
    filter_upwards [hN (M w), hM w, hT w, hSpec] with P hN' hM' hT' hP
    rw [hN', hM', hT']
    exact DFunLike.congr_fun hP.1 (w P)
  have hFinal : M * N = trialBundleLift x U := by
    ext w : 1
    apply Lp.ext
    change M (N w) =ᵐ[volume] trialBundleLift x U w
    filter_upwards [hM (N w), hN w, hU w, hSpec] with P hM' hN' hU' hP
    rw [hM', hN', hU']
    exact DFunLike.congr_fun hP.2 (w P)
  let J := trialPositiveBundle x
  let j := J.toContinuousLinearMap
  let R := j.adjoint ∘L M ∘L j
  have hMFix : ∀ w, M (J (j.adjoint w)) = M w := by
    apply map_supported_by_compression J M T
    change M.adjoint * M = trialBundleLift x T
    rw [hAdj, hInitial]
  have hNFix : ∀ w, N (J (j.adjoint w)) = N w := by
    apply map_supported_by_compression J N U
    change N.adjoint * N = trialBundleLift x U
    have hNAdj : N.adjoint = M := by rw [← hAdj, ContinuousLinearMap.adjoint_adjoint]
    rw [hNAdj, hFinal]
  have hR (w : MomentumBundle) : trialBundleLift x R w = M w := by
    change J (j.adjoint (M (J (j.adjoint w)))) = M w
    rw [hMFix]
    apply ext_inner_left ℂ
    intro u
    calc
      ⟪u, J (j.adjoint (M w))⟫_ℂ = ⟪J (j.adjoint u), M w⟫_ℂ := by
        change ⟪u, j (j.adjoint (M w))⟫_ℂ = ⟪j (j.adjoint u), M w⟫_ℂ
        rw [← j.adjoint_inner_left, ← j.adjoint_inner_right]
      _ = ⟪u, M w⟫_ℂ := by
        rw [← M.adjoint_inner_left, hAdj, hNFix, ← hAdj, M.adjoint_inner_left]
  have hLift : trialBundleLift x R = M := ContinuousLinearMap.ext hR
  have hLiftAdj : trialBundleLift x R.adjoint = N :=
    (trialBundleLift_adjoint x R).symm.trans ((congrArg ContinuousLinearMap.adjoint hLift).trans hAdj)
  refine ⟨R, trialBundleLift_injective x ?_, trialBundleLift_injective x ?_, ?_, ?_⟩
  · rw [trialBundleLift_mul, hLift, hLiftAdj, hInitial]
  · rw [trialBundleLift_mul, hLift, hLiftAdj, hFinal]
  · intro v
    rw [← trialBundleLift_apply x R, hLift]
    exact hM (J v)
  · intro v
    rw [← trialBundleLift_apply x R.adjoint, hLiftAdj]
    exact hN (J v)

end QG.Scalar.Scattering
