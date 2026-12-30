import QG.Scalar.Fields.Flight.Columns.FlightFrameMoment
import QG.Scalar.Fields.Flight.Columns.FlightFrameScalarMaps
import QG.Scalar.Fields.Flight.Columns.FlightFrameBandGain

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open QG.Scalar.Geometry
open scoped Convolution ENNReal

variable {l : ℝ} {p : Space3} {m n : ℕ} {u v : FourierLp} {B C : ℝ}

theorem FlightFrameBandMultiplier.moment {A a : Space3 → ℂ}
    (hA : FlightFrameBandMultiplier A a n) (m : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ {l : ℝ}, 2 ≤ l → ∀ p : Space3, 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 →
      ∀ {u : FourierLp} {B : ℝ}, FlightFrameMoment l p (m+2*n) u B →
        FlightFrameMoment l p m (flightFrameMomentumOp A u) (C*B*(l⁻¹)^(2*n)) ∧
        ‖flightFrameMomentumOp A u - ((l:ℂ)⁻¹)^(2*n) •
          flightFrameMomentumOp (fun k => a ((l^2)⁻¹ • k)) u‖ ≤ C*B*(l⁻¹)^(m+2*n) := by
  obtain ⟨K, hK, hGain⟩ := hA.gain m
  obtain ⟨hAm, ⟨R, hR⟩, ha, hCompact, _⟩ := hA
  obtain ⟨D, hD⟩ := ha.continuous.bounded_above_of_compact_support hCompact
  obtain ⟨_, hRaw⟩ := flight_frame_momentum_op hAm hR
  refine ⟨K, hK, ?_⟩
  intro l hl p hp hp' u B hu
  let scaled (k : Space3) := a ((l^2)⁻¹ • k)
  let z : ℂ := ((l : ℂ)⁻¹)^(2*n)
  have hScaledMeas : Measurable scaled :=
    ha.continuous.measurable.comp ((continuous_id.const_smul (l^2)⁻¹).measurable)
  obtain ⟨_, hScaled⟩ := flight_frame_momentum_op hScaledMeas (fun k => hD ((l^2)⁻¹ • k))
  obtain ⟨hw, hW, _, hE⟩ := hGain hl p hp hp' (Lp.stronglyMeasurable u).measurable hu.1
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hInv : 0 ≤ l⁻¹ := inv_nonneg.mpr ((by norm_num : (0 : ℝ) ≤ 2).trans hl)
  refine ⟨(FlightFrameMoment.coe_iff (hRaw u)).mpr ⟨hw, hW.trans ?_⟩, ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu.2 hK0) (pow_nonneg hInv _)
  have he :
      ⇑(flightFrameMomentumOp A u - z • flightFrameMomentumOp scaled u) =ᵐ[volume]
        fun k => (A k - z * scaled k) * u k := by
    filter_upwards [Lp.coeFn_sub (flightFrameMomentumOp A u) (z • flightFrameMomentumOp scaled u),
      Lp.coeFn_smul z (flightFrameMomentumOp scaled u), hRaw u, hScaled u]
      with k hSub hSmul hAeval hSeval
    simp only [hSub, Pi.sub_apply, hSmul, Pi.smul_apply, hAeval, hSeval, smul_eq_mul,
      sub_mul, mul_assoc]
  change ‖flightFrameMomentumOp A u - z • flightFrameMomentumOp scaled u‖ ≤ _
  rw [Lp.norm_def, eLpNorm_congr_ae he, toReal_eLpNorm]
  exact hE.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu.2 hK0) (pow_nonneg hInv _))

theorem FlightFrameMoment.momentum (h : FlightFrameMoment l p m u B)
    {A : Space3 → ℂ} (hA : Measurable A) (hC : ∀ k, ‖A k‖ ≤ C) :
    FlightFrameMoment l p m (flightFrameMomentumOp A u) (C*B) := by
  obtain ⟨_, hRep⟩ := flight_frame_momentum_op hA hC
  let v (k : Space3) := (flightFrameOffset l p k)^m • u k
  let w (k : Space3) := (flightFrameOffset l p k)^m • (A k * u k)
  let major : Space3 → ℝ := C • fun k => ‖v k‖
  have hC0 := (norm_nonneg (A 0)).trans (hC 0)
  have hv : MemLp v 2 volume := h.1
  have hMajor : MemLp major 2 volume := hv.norm.const_smul C
  have hOffset : Continuous (flightFrameOffset l p) :=
    continuous_const.add ((continuous_id.sub (continuous_const (y := l^2 • p))).const_smul l⁻¹).norm
  have hwMeas : Measurable w :=
    (hOffset.pow m).measurable.smul (hA.mul (Lp.stronglyMeasurable u).measurable)
  have hDom (k : Space3) : ‖w k‖ ≤ major k := by
    change ‖(flightFrameOffset l p k)^m • (A k * u k)‖ ≤
      C * ‖(flightFrameOffset l p k)^m • u k‖
    rw [norm_smul, norm_mul, norm_smul]
    calc
      _ ≤ ‖(flightFrameOffset l p k)^m‖ * (C * ‖u k‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hC k) (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring
  refine (FlightFrameMoment.coe_iff (hRep u)).mpr
    ⟨hMajor.mono' hwMeas.aestronglyMeasurable (.of_forall hDom), ?_⟩
  change lpNorm w 2 volume ≤ C * B
  calc
    _ ≤ lpNorm major 2 volume := lpNorm_mono_real hMajor hDom
    _ = C * lpNorm v 2 volume := by
      dsimp only [major]
      rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hC0, lpNorm_norm hv.aestronglyMeasurable]
    _ ≤ _ := mul_le_mul_of_nonneg_left h.2 hC0

open scoped ComplexConjugate

theorem FlightFrameMoment.mate (h : FlightFrameMoment l p m u B)
    {J : FourierLp →L[ℝ] FourierLp} (hJ : ∀ u : FourierLp, ⇑(J u) =ᵐ[volume] fun k => conj (u (-k))) :
    FlightFrameMoment l (-p) m (J u) B := by
  let v (k : Space3) := (flightFrameOffset l p k)^m • u k
  let neg : Space3 → Space3 := fun k => -k
  have hv : MemLp v 2 volume := h.1
  have hNeg : MeasurePreserving neg volume volume := Measure.measurePreserving_neg volume
  have hOffset (k : Space3) : flightFrameOffset l (-p) k = flightFrameOffset l p (-k) := by
    rw [flightFrameOffset, flightFrameOffset, smul_neg, sub_neg_eq_add,
      show k + l^2 • p = -(-k - l^2 • p) by abel, smul_neg, norm_neg]
  have hEq : (fun k => (flightFrameOffset l (-p) k)^m • conj (u (-k))) = star (v ∘ neg) := by
    funext k
    change (flightFrameOffset l (-p) k)^m • conj (u (-k)) =
      conj ((flightFrameOffset l p (-k))^m • u (-k))
    simp only [hOffset, Complex.real_smul, map_mul, Complex.conj_ofReal]
  apply (FlightFrameMoment.coe_iff (hJ u)).mpr
  dsimp only
  rw [hEq]
  refine ⟨(hv.comp_measurePreserving hNeg).star, ?_⟩
  rw [← toReal_eLpNorm, eLpNorm_star, eLpNorm_comp_measurePreserving hv.aestronglyMeasurable hNeg,
    toReal_eLpNorm]
  exact h.2

end QG.Scalar.Fields
