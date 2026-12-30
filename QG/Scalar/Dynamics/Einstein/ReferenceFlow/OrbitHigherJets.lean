import QG.Scalar.Laboratory.Newton.Flow.NewtonJetTest
import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelEstimate

/-! The pointwise jet packages needed for the higher-order orbit estimate. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Dynamics.Einstein

open Scattering Geometry.Dirichlet QG.Scalar.Laboratory
open private weakHilbert weakNorm weakNorm_nonneg weakPair_abs
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

/-- Complete the pointwise jets without changing the price of either
weak test slot. The other two prices need only be finite here. -/
theorem orbit_higher_kernel_jets {f : E → ℝ} {z : E} {k : ℕ} {D : ℝ}
    (hD : 0 ≤ D) (hPair : NewtonKernelPair f) (hSmooth : ContDiff ℝ ∞ (newtonGradient f))
    (hSecond : ∀ v w, NewtonJets k z (fun x => fderiv ℝ (fderiv ℝ f) x v w)
      (D * weakNorm v * weakNorm w)) :
    ∃ A B, NewtonKernelJets k z f A B D := by
  have hFDeriv : fderiv ℝ f = trialWeakPhasePair ∘ newtonGradient f :=
    funext fun x => (hPair x).fderiv
  have hf : ContDiff ℝ ∞ f := by
    refine contDiff_infty_iff_fderiv.mpr ⟨fun x => (hPair x).differentiableAt, ?_⟩
    rw [hFDeriv]
    let pairMap : E →L[ℝ] (E →L[ℝ] ℝ) := trialWeakPhasePair
    change ContDiff ℝ ∞ (pairMap ∘ newtonGradient f)
    have hMap : ContDiff ℝ ∞ (fun x : E => pairMap x) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E) (F := E →L[ℝ] ℝ) (n := ∞) pairMap
    exact hMap.comp hSmooth
  let orders := Finset.range (k+1)
  have hOrders : orders.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
  let A := orders.sup' hOrders fun i => ‖iteratedFDeriv ℝ i f z‖
  let G := orders.sup' hOrders fun i => ‖iteratedFDeriv ℝ i (newtonGradient f) z‖
  let B := max G (2*‖weakHilbert‖*G)
  have hValue : NewtonJets k z f A := by
    refine ⟨hf, fun i hi => ?_⟩
    exact Finset.le_sup' (f := fun j => ‖iteratedFDeriv ℝ j f z‖)
      (show i ∈ orders from Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have hGradient : NewtonJets k z (newtonGradient f) G := by
    refine ⟨hSmooth, fun i hi => ?_⟩
    exact Finset.le_sup' (f := fun j => ‖iteratedFDeriv ℝ j (newtonGradient f) z‖)
      (show i ∈ orders from Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have hTest (v : E) : ‖trialWeakPhasePair.flip v‖ ≤ 2*‖weakHilbert‖*weakNorm v := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by have := weakNorm_nonneg v; positivity)
    intro x
    rw [ContinuousLinearMap.flip_apply, Real.norm_eq_abs]
    calc
      _ ≤ 2 * (weakNorm x * weakNorm v) := weakPair_abs x v
      _ ≤ 2 * ((‖weakHilbert‖ * ‖x‖) * weakNorm v) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (weakHilbert.le_opNorm x) (weakNorm_nonneg v)) (by norm_num)
      _ = _ := by ring
  have hFirst (v : E) : NewtonJets k z (fun x => fderiv ℝ f x v) (B * weakNorm v) := by
    let test := trialWeakPhasePair.flip v
    have hEq : (fun x => fderiv ℝ f x v) = test ∘ newtonGradient f :=
      funext fun x => DFunLike.congr_fun (hPair x).fderiv v
    rw [hEq]
    refine ⟨test.contDiff.comp hSmooth, fun i hi => ?_⟩
    rw [test.iteratedFDeriv_comp_left (contDiff_infty.mp hSmooth i).contDiffAt le_rfl]
    calc
      _ ≤ ‖test‖ * ‖iteratedFDeriv ℝ i (newtonGradient f) z‖ :=
        test.norm_compContinuousMultilinearMap_le _
      _ ≤ (2*‖weakHilbert‖*weakNorm v)*G :=
        mul_le_mul (hTest v) (hGradient.bound i hi) (norm_nonneg _)
          (by have := weakNorm_nonneg v; positivity)
      _ = (2*‖weakHilbert‖*G)*weakNorm v := by ring
      _ ≤ B*weakNorm v := mul_le_mul_of_nonneg_right (le_max_right _ _) (weakNorm_nonneg v)
  exact ⟨A, B, hPair z, hValue, hGradient.mono (le_max_left _ _), hFirst, hSecond, hD⟩

/-- A pointwise weak derivative bound gives the order-zero Hessian price
while the differentiated weak tests give the independently priced higher jets. -/
theorem orbit_higher_jets {f : E → ℝ} {z : E} {k : ℕ} {D : ℝ}
    (hD : 0 ≤ D) (hPair : NewtonKernelPair f) (hSmooth : ContDiff ℝ ∞ (newtonGradient f))
    (hSecond : ∀ v w, NewtonJets k z (fun x => fderiv ℝ (fderiv ℝ f) x v w)
      (D * weakNorm v * weakNorm w))
    (hWeak : ∀ v, weakNorm (fderiv ℝ (newtonGradient f) z v) ≤ 1/2 * weakNorm v) :
    ∃ A B, NewtonKernelJets 0 z f A B 1 ∧ NewtonKernelJets k z f A B D := by
  obtain ⟨A,B,hAll⟩ := orbit_higher_kernel_jets hD hPair hSmooth hSecond
  have hHessian (v w : E) :
      |fderiv ℝ (fderiv ℝ f) z v w| ≤ 1 * weakNorm v * weakNorm w := by
    have hIdentity := newton_jet_test hPair hAll (Fin.elim0 : Fin 0 → E) v w
    have hIndex : Fin.snoc (α := fun _ : Fin 1 => E) Fin.elim0 v (0 : Fin 1) = v :=
      Fin.snoc_last (α := fun _ : Fin 1 => E) v Fin.elim0
    rw [iteratedFDeriv_one_apply, hIndex, iteratedFDeriv_zero_apply] at hIdentity
    rw [← hIdentity]
    calc
      _ ≤ 2 * (weakNorm (fderiv ℝ (newtonGradient f) z v) * weakNorm w) := weakPair_abs _ _
      _ ≤ 2 * ((1/2 * weakNorm v) * weakNorm w) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hWeak v) (weakNorm_nonneg w)) (by norm_num)
      _ = _ := by ring
  have hPrice : NewtonKernelPrice z f A B 1 :=
    ⟨by simpa only [Real.norm_eq_abs] using hAll.value.value,
      ⟨newtonGradient f z, hPair z, hAll.gradient.value⟩, hHessian⟩
  obtain ⟨K, _, hZero⟩ := newton_kernel_zero
  have hOrderZero := hZero hAll hPrice zero_le_one
  exact ⟨A, max B (K*B), hOrderZero.mono le_rfl (le_max_right _ _) le_rfl,
    hAll.mono le_rfl (le_max_left _ _) le_rfl⟩

end QG.Scalar.Dynamics.Einstein
