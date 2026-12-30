import QG.Scalar.Measurements.Stations.Pulses.StationPortAlgebra
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A logarithm for the small Cayley lift in the Euclidean operator norm. -/

noncomputable section

open MeasureTheory Set Filter NormedSpace
open scoped Classical Matrix.Norms.L2Operator Topology Interval

namespace QG.Scalar.Measurements.Stations

open QG.Canonical.StationFlags

set_option autoImplicit false

section BanachAlgebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

private def pulseResolvent (X : A) (t : ℝ) : A :=
  X * Ring.inverse (1 - t • X)

private def pulsePrimitive (X : A) (t : ℝ) : A :=
  ∫ u in 0..t, pulseResolvent X u

private theorem pulseResolvent_unit {X : A} (hX : ‖X‖ ≤ 1/4)
    {t : ℝ} (ht : t ∈ Ioo (-2 : ℝ) 2) : IsUnit (1 - t • X) := by
  have ht' : |t| < 2 := abs_lt.mpr ht
  apply (Units.oneSub (t • X) ?_).isUnit
  rw [norm_smul, Real.norm_eq_abs]
  calc
    |t| * ‖X‖ ≤ |t| * (1/4) := mul_le_mul_of_nonneg_left hX (abs_nonneg _)
    _ < 1 := by linarith

private theorem pulseResolvent_contAt {X : A} (hX : ‖X‖ ≤ 1/4)
    {t : ℝ} (ht : t ∈ Ioo (-2 : ℝ) 2) : ContinuousAt (pulseResolvent X) t := by
  have hBase : ContinuousAt (fun u : ℝ => 1 - u • X) t := by fun_prop
  have hInv := (differentiableAt_inverse (𝕜 := ℝ) (pulseResolvent_unit hX ht)).continuousAt
  exact continuousAt_const.mul (hInv.comp (f := fun u : ℝ => 1 - u • X) hBase)

private theorem pulseResolvent_integrable {X : A} (hX : ‖X‖ ≤ 1/4)
    {t : ℝ} (ht : t ∈ Ioo (-2 : ℝ) 2) : IntervalIntegrable (pulseResolvent X) volume 0 t := by
  apply ContinuousOn.intervalIntegrable
  intro u hu
  have hu' : min 0 t ≤ u ∧ u ≤ max 0 t := hu
  apply (pulseResolvent_contAt hX ?_).continuousWithinAt
  exact ⟨(lt_min (by norm_num) ht.1).trans_le hu'.1,
    hu'.2.trans_lt (max_lt (by norm_num) ht.2)⟩

private theorem pulseResolvent_commute {X C : A} (hCX : Commute C X)
    (hX : ‖X‖ ≤ 1/4) {t : ℝ} (ht : t ∈ Ioo (-2 : ℝ) 2) :
    Commute C (pulseResolvent X t) := by
  have hMain : Commute C (1 - t • X) := (Commute.one_right C).sub_right (hCX.smul_right _)
  obtain ⟨u, hu⟩ := pulseResolvent_unit hX ht
  have hInv : Commute C (Ring.inverse (1 - t • X)) := by
    rw [← hu, Ring.inverse_unit]
    rw [← hu] at hMain
    exact hMain.units_inv_right
  exact hCX.mul_right hInv

private theorem pulsePrimitive_commute {X C : A} (hCX : Commute C X)
    (hX : ‖X‖ ≤ 1/4) {t : ℝ} (ht : t ∈ Ioo (-2 : ℝ) 2) :
    Commute C (pulsePrimitive X t) := by
  let left := ContinuousLinearMap.mul ℝ A C
  let right := (ContinuousLinearMap.mul ℝ A).flip C
  have hInt := pulseResolvent_integrable hX ht
  change left (∫ u in 0..t, pulseResolvent X u) = right (∫ u in 0..t, pulseResolvent X u)
  rw [← left.intervalIntegral_comp_comm hInt, ← right.intervalIntegral_comp_comm hInt]
  apply intervalIntegral.integral_congr
  intro u hu
  have hu' : min 0 t ≤ u ∧ u ≤ max 0 t := hu
  exact (pulseResolvent_commute hCX hX
    ⟨(lt_min (by norm_num) ht.1).trans_le hu'.1,
      hu'.2.trans_lt (max_lt (by norm_num) ht.2)⟩).eq

private theorem pulsePrimitive_deriv {X : A} (hX : ‖X‖ ≤ 1/4)
    {t : ℝ} (ht : t ∈ Ioo (-2 : ℝ) 2) :
    HasDerivAt (pulsePrimitive X) (pulseResolvent X t) t :=
  intervalIntegral.integral_hasDerivAt_right (pulseResolvent_integrable hX ht)
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo
      (fun _ hu => pulseResolvent_contAt hX hu) t ht) (pulseResolvent_contAt hX ht)

private theorem pulsePrimitive_exp {X : A} (hX : ‖X‖ ≤ 1/4) :
    NormedSpace.exp (pulsePrimitive X 1) * (1 - X) = 1 := by
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  let J := pulsePrimitive X
  let f (t : ℝ) := NormedSpace.exp (J t) * (1 - t • X)
  have hDeriv (t : ℝ) (ht : t ∈ Ioo (-2 : ℝ) 2) : HasDerivAt f 0 t := by
    have hJ := pulsePrimitive_deriv hX ht
    have hShift : HasDerivAt (fun u => J u - J t) (pulseResolvent X t) t := hJ.sub_const _
    have hExpShift : HasDerivAt (fun u => NormedSpace.exp (J u - J t)) (pulseResolvent X t) t := by
      have hZero : HasFDerivAt (NormedSpace.exp : A → A) (1 : A →L[ℝ] A) (J t - J t) := by
        rw [sub_self]
        exact hasFDerivAt_exp_zero
      change HasDerivAt ((NormedSpace.exp : A → A) ∘ fun u => J u - J t) _ t
      simpa only [one_apply_eq_self] using hZero.comp_hasDerivAt t hShift
    have hExp : HasDerivAt (fun u => NormedSpace.exp (J u))
        (NormedSpace.exp (J t) * pulseResolvent X t) t := by
      refine (hExpShift.const_mul _).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
      have hC : Commute (J t) X := (pulsePrimitive_commute (Commute.refl X) hX ht).symm
      have hSub : Commute (J t) (J u - J t) :=
        (pulsePrimitive_commute hC hX hu).sub_right (Commute.refl _)
      rw [← NormedSpace.exp_add_of_commute hSub]
      congr 1
      abel
    have hLine : HasDerivAt (fun u : ℝ => 1 - u • X) (-X) t := by
      change HasDerivAt ((fun _ : ℝ => (1 : A)) - fun u => u • X) _ t
      simpa only [zero_sub, one_smul, id_eq] using
        (hasDerivAt_const t (1 : A)).sub ((hasDerivAt_id t).smul_const X)
    have hThrough : pulseResolvent X t * (1 - t • X) = X :=
      Ring.inverse_mul_cancel_right _ _ (pulseResolvent_unit hX ht)
    have h := hExp.mul hLine
    rw [mul_assoc _ (pulseResolvent X t) _, hThrough, mul_neg, add_neg_cancel] at h
    exact h
  have hc : f 1 = f 0 :=
    isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-2 : ℝ) 2).isPreconnected
      (fun t ht => (hDeriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hDeriv t ht).deriv) (by norm_num) (by norm_num)
  simpa [f, J, pulsePrimitive] using hc

private theorem pulsePrimitive_error {X : A} (hX : ‖X‖ ≤ 1/4) (hOne : ‖(1 : A)‖ ≤ 1) :
    ‖pulsePrimitive X 1 - pulsePrimitive (-X) 1 - (X + X)‖ ≤ 4 * ‖X‖^3 := by
  let tail (Y : A) (t : ℝ) := (t • Y)^2 * Ring.inverse (1 - t • Y)
  have hAt (t : ℝ) (ht : t ∈ Ι (0 : ℝ) 1) :
      ‖pulseResolvent X t - pulseResolvent (-X) t - (X + X)‖ ≤ 4 * ‖X‖^3 := by
    rw [uIoc_of_le zero_le_one] at ht
    have hScale (Y : A) (hY : ‖Y‖ = ‖X‖) : ‖t • Y‖ ≤ ‖X‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1.le, hY]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    have hExpand (Y : A) (hY : ‖Y‖ = ‖X‖) :
        pulseResolvent Y t = Y + Y * (t • Y) + Y * tail Y t := by
      have hs : ‖t • Y‖ < 1 := (hScale Y hY).trans_lt (by linarith)
      rw [pulseResolvent, NormedRing.inverse_one_sub_nth_order' 2 hs]
      change Y * ((∑ i ∈ Finset.range 2, (t • Y)^i) + tail Y t) = _
      simp [Finset.sum_range_succ, mul_add]
    have hTail (Y : A) (hY : ‖Y‖ = ‖X‖) : ‖tail Y t‖ ≤ ‖X‖^2 * 2 := by
      have hSmall : ‖t • Y‖ ≤ 1/4 := (hScale Y hY).trans hX
      have hLT : ‖t • Y‖ < 1 := by linarith
      have hInv : ‖Ring.inverse (1 - t • Y)‖ ≤ 2 := by
        rw [NormedRing.inverse_one_sub _ hLT]
        change ‖∑' n : ℕ, (t • Y)^n‖ ≤ 2
        have hRecip : (1 - ‖t • Y‖)⁻¹ ≤ 2 :=
          (inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith)
        exact (tsum_geometric_le_of_norm_lt_one _ hLT).trans (by linarith)
      calc
        _ ≤ ‖(t • Y)^2‖ * ‖Ring.inverse (1 - t • Y)‖ := norm_mul_le _ _
        _ ≤ ‖X‖^2 * 2 := by
          apply mul_le_mul _ hInv (norm_nonneg _) (by positivity)
          rw [pow_two, pow_two]
          exact (norm_mul_le _ _).trans
            (mul_le_mul (hScale Y hY) (hScale Y hY) (norm_nonneg _) (norm_nonneg _))
    have hDiff : pulseResolvent X t - pulseResolvent (-X) t - (X + X) =
        X * tail X t + X * tail (-X) t := by
      rw [hExpand X rfl, hExpand (-X) (norm_neg X)]
      simp only [smul_neg, mul_neg, neg_mul, neg_neg]
      abel
    rw [hDiff]
    calc
      _ ≤ ‖X * tail X t‖ + ‖X * tail (-X) t‖ := norm_add_le _ _
      _ ≤ ‖X‖ * ‖tail X t‖ + ‖X‖ * ‖tail (-X) t‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ ‖X‖ * (‖X‖^2 * 2) + ‖X‖ * (‖X‖^2 * 2) :=
        add_le_add (mul_le_mul_of_nonneg_left (hTail X rfl) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (hTail (-X) (norm_neg X)) (norm_nonneg _))
      _ = _ := by ring
  have hPlus := pulseResolvent_integrable hX (t := 1) (by norm_num)
  have hMinus := pulseResolvent_integrable (show ‖-X‖ ≤ 1/4 by simpa using hX)
    (t := 1) (by norm_num)
  have hConst : (∫ _ in (0:ℝ)..1, X + X) = X + X := by simp
  rw [pulsePrimitive, pulsePrimitive, ← hConst,
    ← intervalIntegral.integral_sub hPlus hMinus,
    ← intervalIntegral.integral_sub (hPlus.sub hMinus) intervalIntegrable_const]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hAt

end BanachAlgebra

section Matrix

variable {α : Type} [Fintype α]

private abbrev PulseMatrix (α : Type) := Matrix (AxisIndex α) (AxisIndex α) ℝ

private def pulseAdjoint : PulseMatrix α →L[ℝ] PulseMatrix α :=
  ({ toFun := symplecticAdjoint
     map_add' := fun B C => by
       simp [symplecticAdjoint, Matrix.mul_add, Matrix.add_mul, add_comm]
     map_smul' := fun s B => by
       simp [symplecticAdjoint] } : PulseMatrix α →ₗ[ℝ] PulseMatrix α).toContinuousLinearMap

private theorem pulseAdjoint_one {β : Type} [Fintype β] :
    pulseAdjoint (1 : PulseMatrix β) = 1 := by
  change symplecticAdjoint (1 : PulseMatrix β) = 1
  rw [symplecticAdjoint, Matrix.transpose_one, mul_one, neg_mul, station_symplectic_sq, neg_neg]

private theorem pulseAdjoint_mul (B C : PulseMatrix α) : pulseAdjoint (B * C) = pulseAdjoint C * pulseAdjoint B := by
  let J := symplecticMatrix α
  change -J * (B * C).transpose * J = (-J * C.transpose * J) * (-J * B.transpose * J)
  rw [Matrix.transpose_mul]
  calc
    _ = (-J * C.transpose) * (-(J * J)) * (B.transpose * J) := by
      rw [show J * J = -1 from station_symplectic_sq α]
      simp [mul_assoc]
    _ = _ := by noncomm_ring

private theorem pulseAdjoint_resolvent (X : PulseMatrix α) (hX : ‖X‖ ≤ 1/4)
    (hAdj : pulseAdjoint X = -X) {t : ℝ} (ht : t ∈ Ioo (-2 : ℝ) 2) :
    pulseAdjoint (pulseResolvent X t) = pulseResolvent (-X) t := by
  classical
  let B : PulseMatrix α := 1 - t • X
  let C : PulseMatrix α := 1 - t • (-X)
  have hB : IsUnit B := pulseResolvent_unit hX ht
  have hC : IsUnit C := pulseResolvent_unit (by simpa using hX) ht
  have hBase : pulseAdjoint B = C := by
    simp only [B, C, map_sub, map_smul, pulseAdjoint_one, hAdj]
  have hInverse : pulseAdjoint (Ring.inverse B) = Ring.inverse C := calc
    _ = 1 * Ring.inverse C := by
      apply (Ring.eq_mul_inverse_iff_mul_eq _ _ _ hC).mpr
      rw [← hBase, ← pulseAdjoint_mul, Ring.mul_inverse_cancel B hB, pulseAdjoint_one]
    _ = _ := one_mul _
  change pulseAdjoint (X * Ring.inverse B) = -X * Ring.inverse C
  rw [pulseAdjoint_mul, hInverse, hAdj]
  have hCommute : Commute (-X) C := (Commute.one_right _).sub_right ((Commute.refl _).smul_right _)
  obtain ⟨c, hc⟩ := hC
  rw [← hc, Ring.inverse_unit]
  rw [← hc] at hCommute
  exact hCommute.units_inv_right.eq.symm

private theorem pulseAdjoint_primitive (X : PulseMatrix α) (hX : ‖X‖ ≤ 1/4)
    (hAdj : pulseAdjoint X = -X) :
    pulseAdjoint (pulsePrimitive X 1) = pulsePrimitive (-X) 1 := by
  change pulseAdjoint (∫ u in (0:ℝ)..1, pulseResolvent X u) = _
  have hTime : (1 : ℝ) ∈ Ioo (-2 : ℝ) 2 := by norm_num
  rw [← (pulseAdjoint : PulseMatrix α →L[ℝ] PulseMatrix α).intervalIntegral_comp_comm
    (pulseResolvent_integrable hX hTime)]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le zero_le_one] at hu
  exact pulseAdjoint_resolvent X hX hAdj ⟨by linarith [hu.1], by linarith [hu.2]⟩

/-- A small symplectic-skew generator has a symplectic-skew logarithm
of its Cayley transform, with a cubic error in the generator. -/
theorem stationPulseLog {α : Type} [Fintype α]
    (K : Matrix (AxisIndex α) (AxisIndex α) ℝ)
    (hK : symplecticAdjoint K = -K) (h : ‖K‖ ≤ 1/2) :
    ∃ L : Matrix (AxisIndex α) (AxisIndex α) ℝ,
      symplecticAdjoint L = -L ∧ ‖L - K‖ ≤ ‖K‖^3 ∧
      (1 - (1/2:ℝ) • K) * NormedSpace.exp L = 1 + (1/2:ℝ) • K := by
  classical
  let : NormedAlgebra ℚ (PulseMatrix α) := NormedAlgebra.restrictScalars ℚ ℝ _
  let X : PulseMatrix α := (1/2:ℝ) • K
  let J₁ := pulsePrimitive X 1
  let J₂ := pulsePrimitive (-X) 1
  have hXNorm : ‖X‖ = (1/2:ℝ) * ‖K‖ := by simp [X, norm_smul]
  have hX : ‖X‖ ≤ 1/4 := by rw [hXNorm]; linarith
  have hXneg : ‖-X‖ ≤ 1/4 := by simpa using hX
  have hHalf : X + X = K := by
    change ((1/2:ℝ) • K) + ((1/2:ℝ) • K) = K
    rw [← add_smul]
    norm_num
  have hAdj : pulseAdjoint X = -X := by
    change pulseAdjoint ((1/2:ℝ) • K) = -((1/2:ℝ) • K)
    rw [map_smul, show pulseAdjoint K = -K from hK, smul_neg]
  have hTime : (1 : ℝ) ∈ Ioo (-2 : ℝ) 2 := by norm_num
  have hSwap : pulseAdjoint J₁ = J₂ := pulseAdjoint_primitive X hX hAdj
  have hSwapNeg : pulseAdjoint J₂ = J₁ := by
    simpa only [neg_neg] using pulseAdjoint_primitive (-X) hXneg (by rw [map_neg, hAdj])
  have hOne : ‖(1 : PulseMatrix α)‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM, map_one]
    exact ContinuousLinearMap.norm_id_le
  refine ⟨J₁ - J₂, ?_, ?_, ?_⟩
  · change pulseAdjoint (J₁ - J₂) = _
    rw [map_sub, hSwap, hSwapNeg, neg_sub]
  · have hError := pulsePrimitive_error hX hOne
    change ‖J₁ - J₂ - (X + X)‖ ≤ 4 * ‖X‖^3 at hError
    rw [hHalf, hXNorm] at hError
    exact hError.trans (by nlinarith [pow_nonneg (norm_nonneg K) 3])
  · have hComm₁ : Commute X J₁ := pulsePrimitive_commute (Commute.refl X) hX hTime
    have hComm₂ : Commute J₁ J₂ := pulsePrimitive_commute hComm₁.symm.neg_right hXneg hTime
    have hLeft : Commute (1 - X) (NormedSpace.exp J₁) :=
      ((Commute.one_left J₁).sub_left hComm₁).exp_right
    have hExp₁ : NormedSpace.exp J₁ * (1 - X) = 1 := pulsePrimitive_exp hX
    have hExp₂ : NormedSpace.exp J₂ * (1 + X) = 1 := by
      simpa only [sub_neg_eq_add] using pulsePrimitive_exp hXneg
    have hExpNeg : NormedSpace.exp (-J₂) = 1 + X := calc
      _ = NormedSpace.exp (-J₂) * (NormedSpace.exp J₂ * (1 + X)) := by rw [hExp₂, mul_one]
      _ = _ := by
        rw [← mul_assoc, ← NormedSpace.exp_add_of_commute (Commute.refl J₂).neg_left,
          neg_add_cancel, NormedSpace.exp_zero, one_mul]
    change (1 - X) * NormedSpace.exp (J₁ - J₂) = 1 + X
    rw [sub_eq_add_neg J₁ J₂, NormedSpace.exp_add_of_commute hComm₂.neg_right, ← mul_assoc,
      hLeft.eq, hExp₁, one_mul, hExpNeg]

end Matrix

end QG.Scalar.Measurements.Stations
