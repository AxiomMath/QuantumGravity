import QG.Scalar.Scattering.Collision.Angular.SubleadingSlotPrice
import QG.Scalar.Scattering.Collision.Angular.SubleadingExitPairing

/-! The actual zero-spectator exit Gram matrix. The two-body change
of total is unitary, and the tensor sum uses ordered spin slots. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical InnerProductSpace ComplexConjugate
namespace QG.Scalar.Scattering
open ScalarModel

open private physicalRestCentre from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedAdjustment
open private pairOccupation_inner pairOccupationWave from QG.Scalar.Scattering.Collision.Angular.SubleadingExitPairing
open private symmetrizeAngularLp symmetrizeAngularLp_ae from QG.Scalar.Scattering.Collision.Angular.SubleadingInjection
open private ae_regular_transfer from QG.Scalar.Scattering.Collision.Angular.SubleadingMollifier
open private tensorPair tensorPair_iff from QG.Scalar.Scattering.Collision.Angular.SubleadingExitKernel

private local instance : IsFiniteMeasure phaseTwo := ⟨by rw [phaseTwo_univ_eq]; exact ENNReal.ofReal_lt_top⟩

private theorem tensorSlot_sum (F : Spins 2 → ℂ) (h : ∀ k, ¬tensorPair k → F k = 0) :
    (∑ k, F k) = ∑ i : Hel, ∑ j : Hel, F ![.inl i,.inl j] := by
  let e := piFinTwoEquiv (fun _ => Component)
  have he (a b : Component) : e.symm (a,b) = ![a,b] := by
    funext j
    fin_cases j <;> rfl
  have h₁ (a : Unit) (b : Component) : F ![.inr a,b] = 0 := by
    cases a
    exact h _ (by simp [tensorPair_iff, sc])
  have h₂ (a : Hel) (b : Unit) : F ![.inl a,.inr b] = 0 := by
    cases b
    exact h _ (by simp [tensorPair_iff, sc])
  calc
    _ = ∑ p : Component × Component, F (e.symm p) := (e.symm.sum_comp F).symm
    _ = _ := by
      simp only [he, Fintype.sum_prod_type, Fintype.sum_sum_type, h₁, h₂,
        Finset.sum_const_zero, add_zero]

private theorem tensorSlot_integral (c : Constants) (A : CollisionData) {ξ : ℝ} (hξ : 0 < ξ)
    (u : Lp ℂ 2 phaseTwo) (i j : Hel) :
    let m := c.mass * Real.sqrt ξ
    let B := (subleadingTensorOperator c A hξ i j).operator phaseTwo
    ∀ᵐ l ∂phaseTwo,
      (∫ a, pairKernel A c true (opposite m a.val) (opposite m l.val)
        (fun _ => sc) ![.inl i,.inl j] * subleadingEven u a ∂phaseTwo) =
        (ξ : ℂ) * B (symmetrizeAngularLp u) l := by
  intro m B
  let K := subleadingTensorOperator c A hξ i j
  filter_upwards [K.operator_ae_eq phaseTwo (symmetrizeAngularLp u)] with l hl
  change B (symmetrizeAngularLp u) l = _ at hl
  rw [hl, K.act_congr_ae phaseTwo (symmetrizeAngularLp_ae u),
    BoundedFibreKernel.act, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_regular_transfer l] with a ha
  rw [subleadingTensorEntry_pairKernel c A hξ i j _ _ ha, mul_assoc]
  rfl

namespace SmoothMixedCollision
variable {c : Constants} {A : CollisionData} {T : ℝ} (D : SmoothMixedCollision c A T)

private def tensorSlotWave {ξ : ℝ} (hξ : 0 < ξ) (u : Lp ℂ 2 phaseTwo)
    (l : Angle) (k : Spins 2) :=
  let P := physicalRestCentre c ⟨ξ,hξ⟩
  let e := fixedTotalOccupationSumUnitary P P.property
  pairOccupationWave P (e (D.subleadingExit hξ u) 0) l k

private theorem tensorSlotWave_ae {ξ : ℝ} (hξ : 0 < ξ) (u : Lp ℂ 2 phaseTwo) (i j : Hel) :
    let B := (subleadingTensorOperator c A hξ i j).operator phaseTwo
    ∀ᵐ l ∂phaseTwo, D.tensorSlotWave hξ u l ![.inl i,.inl j] =
      (ξ : ℂ) * B (symmetrizeAngularLp u) l := by
  intro B
  have h : tensorPair ![.inl i,.inl j] := by simp [tensorPair_iff, sc]
  filter_upwards [D.ae_subleadingExit_physicalSpin hξ u, tensorSlot_integral c A hξ u i j]
    with l hl hl'
  exact (hl _).trans ((ite_eq_left h).trans hl')

private theorem tensorSlotWave_inner {ξ : ℝ} (hξ : 0 < ξ) (u v : Lp ℂ 2 phaseTwo) (i j : Hel) :
    let B := (subleadingTensorOperator c A hξ i j).operator phaseTwo
    let k : Spins 2 := ![.inl i,.inl j]
    (∫ l, conj (D.tensorSlotWave hξ v l k) * D.tensorSlotWave hξ u l k ∂phaseTwo) =
      (ξ : ℂ)^2 * ⟪B (symmetrizeAngularLp v), B (symmetrizeAngularLp u)⟫_ℂ := by
  intro B k
  rw [L2.inner_def, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [D.tensorSlotWave_ae hξ u i j, D.tensorSlotWave_ae hξ v i j] with l hu hv
  dsimp only [k, B]
  rw [hv, hu, map_mul, Complex.conj_ofReal, RCLike.inner_apply']
  ring

theorem subleadingSlotGram : D.SubleadingSlotGram := by
  intro ξ hξ u v f g hu hv V
  let P := physicalRestCentre c ⟨ξ,hξ⟩
  let e := fixedTotalOccupationSumUnitary P P.property
  let F (k : Spins 2) :=
    ∫ l, conj (D.tensorSlotWave hξ v l k) * D.tensorSlotWave hξ u l k ∂phaseTwo
  have hzero (k) (hk : ¬tensorPair k) : F k = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [D.ae_subleadingExit_physicalSpin hξ u] with l hl
    have h : D.tensorSlotWave hξ u l k = 0 := (hl k).trans (ite_eq_right hk)
    rw [h,mul_zero,Pi.zero_apply]
  let K := subleadingTensorOperator c A hξ
  have hGram := subleadingModeGram_pairing K (symmetrizeAngularLp u) (symmetrizeAngularLp v)
    ((symmetrizeAngularLp_ae u).trans hu) ((symmetrizeAngularLp_ae v).trans hv)
  calc
    _ = ⟪e (V v) 0, e (V u) 0⟫_ℂ :=
      ((fixedTotalOccupationUnitary 0 P P.property).inner_map_map (V v 0) (V u 0)).symm
    _ = ∑ k, F k := pairOccupation_inner P _ _
    _ = ∑ i : Hel, ∑ j : Hel, F ![.inl i,.inl j] := tensorSlot_sum F hzero
    _ = _ := by
      rw [subleadingChargedGram, ← hGram, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => D.tensorSlotWave_inner hξ u v i j

end SmoothMixedCollision
end QG.Scalar.Scattering
