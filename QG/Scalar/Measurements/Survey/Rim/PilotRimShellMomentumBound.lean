import QG.Scalar.Measurements.Survey.Rim.PilotRimShellMomentumAction
import QG.Scalar.Measurements.Survey.Rim.PilotRimShellSupport
import QG.Scalar.Measurements.Survey.Rim.PilotRimShellInverse

/-! The reduced momentum remainder with a squared support radius. -/

noncomputable section

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow
open Matrix MeasureTheory Set Metric
open scoped Topology

open private symmetricShiftRate from QG.Scalar.Measurements.Survey.Rim.PilotRimShellMomentumMixed

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2000000

private theorem shiftRate_pair (q : TT) (a : Aux) (x : Space3) :
    dot3 (symmetricShiftRate (densityRatesDirection a x)) (tensorAt q x) =
      ∑ i, ∑ j, q.val i j x * longitudinal a.2.2 i j x := by
  have he : symmetricShiftRate (densityRatesDirection a x) =
      longitudinalAt a.2.2 x + ((2/3)*divergence a.2.2 x) • (1 : Mat3) := by
    ext i j
    simp only [symmetricShiftRate,densityRatesDirection,longitudinalAt,Matrix.of_apply,
      longitudinal,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,kr]
    ring
  have hTrace : dot3 (1 : Mat3) (tensorAt q x) = 0 := by
    rw [dot3_comm, QG.Geometry.Hamiltonian.trace_pair, tensorAt_trace]
  rw [he,dot3_add_left,dot3_scale,hTrace,mul_zero,add_zero,dot3_comm]
  rfl

/-- With bounded spatial gradients of the two coefficients on the support,
the reduced TT momentum diagonal differs from the weighted momentum
energy by the square of a radius times an L² norm. -/
theorem StationaryEnergy.rimShell_momentumRemainder {c : Constants} :
    ∃ d > (0 : ℝ), ∀ (B : StationaryEnergy c) {y : Amp}
      (_hy : inBall B.radius y) (_hs : SmoothEnergy y) (q : TT)
      {x₀ : Space3} {r M : ℝ} (_hr : 0 ≤ r) (_hM : 0 ≤ M)
      (_hq : ∀ i j, tsupport (q.val i j : Function3) ⊆ closedBall x₀ r)
      (ψ : Function3) (_hψ : ∀ x, 0 < ψ x) (_hψS : ContDiff ℝ 2 ψ),
      xNorm 2 y + ‖B.w (coordinates 2 y)‖ < d →
      (∀ x, spatialMetric c y (B.lift y) x = ψ x ^ 4 • (1 : Mat3)) →
      spatialMomentum c y (B.lift y) = 0 → (B.lift y).2.2 = 0 →
      let w₁ := fun x => (1+(B.lift y).2.1 x) * (2*c.gamma*ψ x^2)
      let w₂ := fun x => ψ x^4
      (∀ j x, x ∈ closedBall x₀ r → ‖partialD w₁ j x‖ ≤ M ∧ ‖partialD w₂ j x‖ ≤ M) →
      let p := coordinates 2 y
      let v := coordinates 2 (energyData c ((0,0),(q,0)))
      |fderiv ℝ (fderiv ℝ B.e) p v v -
        ∫ x, (1+(B.lift y).2.1 x) * ψ x^2 * (∑ i, ∑ j, q.val i j x * q.val i j x)| ≤
        B.bound * (4 * |c.kappa⁻¹| * (M * ((Real.pi * 4 / 3) ^ (1/3 : ℝ) * r)) *
          (3 * compactSobolevConstant) * (∑ i, ∑ j, lpNorm (q.val i j : Function3) 2 volume))^2 := by
  obtain ⟨d₁,hd₁,hFree⟩ := StationaryEnergy.rimShell_momentumFree (c := c)
  obtain ⟨d₂,hd₂,hMixed⟩ := StationaryEnergy.rimShell_momentumMixedAction (c := c)
  refine ⟨min d₁ d₂,lt_min hd₁ hd₂,?_⟩
  intro B y hy hs q x₀ r M hr hM hq ψ hψ hψS hd hm hMomentum hShift w₁ w₂ hDer p v
  let a := B.lift y
  let D := fun x => fderiv ℝ (fderiv ℝ B.A) (p,B.w p) (v,0) (0,includeAux 2 x)
  let L₀ := M * ((Real.pi * 4 / 3) ^ (1/3 : ℝ) * r) * (3 * compactSobolevConstant)
  let Q := ∑ i, ∑ j, lpNorm (q.val i j : Function3) 2 volume
  let L := 4 * |c.kappa⁻¹| * L₀ * Q
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => lpNorm_nonneg
  have hL₀ : 0 ≤ L₀ := by
    unfold L₀
    exact mul_nonneg (mul_nonneg hM (mul_nonneg (Real.rpow_nonneg (by positivity) _) hr))
      (mul_nonneg (by norm_num) compactSobolevConstant_nonneg)
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hA := (B.constrained y hy hs).1
  have hw₁ : ContDiff ℝ 2 w₁ :=
    (contDiff_const.add ((hA.regular _ (auxiliarySlot_mem a (true,none))).1 2)).mul
      (contDiff_const.mul (hψS.pow 2))
  have hw₂ : ContDiff ℝ 2 w₂ := hψS.pow 4
  have hPrice (b : TestAux) (hb : compactAux b) : |D b| ≤ L * dirichlet (testAux b) := by
    let β := testAux b
    let F₁ : Function3 := fun x => w₁ x * (∑ i, ∑ j, q.val i j x * longitudinal β.1.2 i j x)
    let F₂ : Function3 := fun x => w₂ x * (∑ i, ∑ j, q.val i j x * longitudinal β.2.2 i j x)
    have hMixed' := hMixed B hy hs q (isCompact_closedBall x₀ r) hq ψ hψ hψS
      (hd.trans_le (min_le_right _ _)) hm hMomentum hShift b hb
    change D b = _ at hMixed'
    have hcont {Y : Vector3} (hY : ∀ i, Y i ∈ auxFields β) (w : Function3) (hw : Continuous w) :
        Integrable (fun x => w x * (∑ i, ∑ j, q.val i j x * longitudinal Y i j x)) := by
      have hLc (i j : Axis) : Continuous (longitudinal Y i j) := by
        have hD' (i j : Axis) : Continuous (partialD (Y j) i) :=
          (partialD_smooth (m := 0) ((hb _ (hY j)).2 1) i).continuous
        exact ((hD' i j).add (hD' j i)).sub
          (continuous_const.mul (continuous_finsetSum _ (fun k _ => hD' k k)))
      have hQ' (x : Space3) (hx : x ∉ closedBall x₀ r) (i j : Axis) : q.val i j x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun he => hx (hq i j he))
      have hc : Continuous (fun x => w x * (∑ i, ∑ j, q.val i j x * longitudinal Y i j x)) :=
        hw.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
          (q.val i j).continuous.mul (hLc i j))
      refine hc.integrable_of_hasCompactSupport ((isCompact_closedBall x₀ r).of_isClosed_subset
        (isClosed_tsupport _) (closure_minimal ?_ isClosed_closedBall))
      intro x hx
      by_contra h
      exact hx (by simp only [hQ' x h,mul_zero,zero_mul,Finset.sum_const_zero])
    have hY₁ (i : Axis) : β.1.2 i ∈ auxFields β := auxiliarySlot_mem β (false,some i)
    have hY₂ (i : Axis) : β.2.2 i ∈ auxFields β := auxiliarySlot_mem β (true,some i)
    have hI₁ : Integrable F₁ := hcont hY₁ w₁ hw₁.continuous
    have hI₂ : Integrable F₂ := hcont hY₂ w₂ hw₂.continuous
    have hD' : D b = c.kappa⁻¹ * ((∫ x,F₁ x) + ∫ x,F₂ x) := by
      rw [hMixed',← integral_add hI₁ hI₂, ← integral_const_mul]
      apply integral_congr_ae
      exact .of_forall fun x => by
        simp only [dot3_comm _ (c.kappa⁻¹ • tensorAt q x),dot3_scale,
          dot3_comm (tensorAt q x) _,shiftRate_pair]
        have hl : dot3 (densityRatesDirection β x).momentum (tensorAt q x) =
            ∑ i, ∑ j, q.val i j x * longitudinal β.1.2 i j x := by
          rw [dot3_comm]
          rfl
        rw [hl]
        dsimp only [F₁,F₂,w₁,w₂,a,β]
        ring
    have h₁ := rimShell_weightedLongitudinal_bound q hr hM hq hw₁ (fun j x hx => (hDer j x hx).1) hb hY₁
    have h₂ := rimShell_weightedLongitudinal_bound q hr hM hq hw₂ (fun j x hx => (hDer j x hx).2) hb hY₂
    rw [hD',abs_mul]
    calc
      _ ≤ |c.kappa⁻¹| * (|∫ x,F₁ x| + |∫ x,F₂ x|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
      _ ≤ |c.kappa⁻¹| * (2 * (M * ((Real.pi * 4 / 3) ^ (1/3 : ℝ) * r) *
          ((3 * compactSobolevConstant) * dirichlet β)) * Q +
        2 * (M * ((Real.pi * 4 / 3) ^ (1/3 : ℝ) * r) *
          ((3 * compactSobolevConstant) * dirichlet β)) * Q) :=
        mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (abs_nonneg _)
      _ = L * dirichlet β := by dsimp only [L,L₀]; ring
  have hCorr := B.rimShell_auxiliaryCorrection hy hs (CarrierLabels.smoothLabels c ((0,0),(q,0))) hL hPrice
  have h := hFree B hy hs q ψ (hd.trans_le (min_le_left _ _)) hψ hm
  change |fderiv ℝ (fderiv ℝ B.e) p v v -
    fderiv ℝ (fderiv ℝ B.A) (p,B.w p) (v,0) (v,0)| ≤ _ at hCorr
  rw [h] at hCorr
  convert hCorr using 1
  dsimp only [L,L₀]
  ring


end QG.Scalar.Geometry.Dirichlet
