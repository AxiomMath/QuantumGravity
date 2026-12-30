import QG.Scalar.Fields.Flight.Columns.FlightFrameLeftFit
import QG.Scalar.Fields.Flight.Columns.FlightFrameMomentGain
import QG.Scalar.Fields.Flight.Columns.FlightFrameOperatorComposition

/-! Moving a smooth compact multiplier across a finite left row.
The constant at infinity commutes exactly, so only the decaying
part enters the error. -/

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

open scoped FourierTransform ComplexConjugate

local notation "Op" => FourierLp →L[ℂ] FourierLp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I K : Set E} {A B D : E → ℝ → Op} {m : ℕ}

variable {a b : Space3 → ℂ} {f : E → Function3}

local notation "M" => flightFrameMomentumOp
local notation "P" => flightFramePositionOp

private theorem frame_right_multiplier (h : FlightFrameLeftForm I K A)
    (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) :
    FlightFrameLeftForm I K (fun t l => A t l ∘L M (fun k => b ((l^2)⁻¹ • k))) := by
  obtain ⟨ι,hι,p,c,a,d,hp,ha,hComp,hd,hA⟩ := h
  refine ⟨ι,hι,p,c,fun i => a i * b,d,hp,fun i => (ha i).mul hb,
    fun i => (hComp i).mul_right,hd,?_⟩
  obtain ⟨_,_,hR⟩ := flight_frame_scaled_multiplier hb hc
  intro t ht l hl
  dsimp only
  rw [hA t ht l hl,ContinuousLinearMap.finsetSum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨_,_,hL⟩ := flight_frame_scaled_multiplier (ha i) (hComp i)
  obtain ⟨hm,hB,_⟩ := hL (l^2)⁻¹
  obtain ⟨hn,hC,_⟩ := hR (l^2)⁻¹
  rw [ContinuousLinearMap.smul_comp,ContinuousLinearMap.comp_assoc,
    flight_frame_momentum_mul hm hB hn hC]
  rfl

private theorem frame_right_fit (h : FlightFrameLeftFit I K m A)
    (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) :
    FlightFrameLeftFit I K m (fun t l => A t l ∘L M (fun k => b ((l^2)⁻¹ • k))) := by
  obtain ⟨T,hT,N,C,hC,hA⟩ := h
  obtain ⟨D,hD,hR⟩ := flight_frame_scaled_multiplier hb hc
  refine ⟨_,frame_right_multiplier hT hb hc,N,C*D,mul_nonneg hC hD,?_⟩
  intro t ht l hl p hp hp' u R hu
  obtain ⟨hm,hB,_⟩ := hR (l^2)⁻¹
  rw [mul_assoc C D]
  exact hA t ht hl p hp hp' (hu.momentum hm hB)

theorem flight_frame_inv_weight (n : ℕ) (l : ℝ) (hl : 2 ≤ l) :
    ‖((l:ℂ)⁻¹)^n‖ ≤ 1 := by
  have hl₁ : 1 ≤ l := le_trans (by norm_num) hl
  have hl₀ := zero_le_one.trans hl₁
  rw [norm_pow,norm_inv,Complex.norm_real,Real.norm_of_nonneg hl₀]
  exact pow_le_one₀ (inv_nonneg.mpr hl₀) (inv_le_one_of_one_le₀ hl₁)

private theorem frame_compose_coefficient (hf : FlightFrameCoefficient I f)
    (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (m : ℕ) :
    FlightFrameLeftFit I K m (fun t l =>
      M (fun k => a ((l^2)⁻¹ • k)) ∘L P (fun x => (f t x : ℂ))) := by
  let T := fun t l => flightFrameOperatorComposition a (f t) m (l^2)⁻¹
  have hT : FlightFrameLeftFit I K m T := by
    unfold T flightFrameOperatorComposition
    refine FlightFrameLeftFit.sum _ fun j _ => FlightFrameLeftFit.sum _ fun v _ => ?_
    obtain ⟨hJ,hC⟩ := flight_frame_momentum_jet ha hc j v
    have hw := FlightFrameAtInfinity.vanishing (hf.word hI (List.ofFn v))
    refine ((FlightFrameLeftForm.single hw hJ hC).scale ?_).fit
    intro l hl
    simpa only [Complex.ofReal_inv,Complex.ofReal_pow,inv_pow,
      pow_mul] using flight_frame_inv_weight (2*j) l hl
  obtain ⟨C,hC,h⟩ := hf.composition hI hK hKI ha hc m
  refine hT.prepend (.of_op hC fun t ht l hl => ?_)
  have hl₁ : 1 ≤ l := le_trans (by norm_num) hl
  have hl₀ := zero_le_one.trans hl₁
  refine (h t ht (l^2)⁻¹ (by positivity)).trans (mul_le_mul_of_nonneg_left ?_ hC)
  rw [← inv_pow,← pow_mul]
  exact pow_le_pow_of_le_one (inv_nonneg.mpr hl₀) (inv_le_one_of_one_le₀ hl₁) (by omega)

private theorem frame_compose_flat {c : ℝ} (hf : FlightFrameAtInfinity I f c)
    (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (m : ℕ) :
    FlightFrameLeftFit I K m (fun t l =>
      M (fun k => a ((l^2)⁻¹ • k)) ∘L P (fun x => (f t x : ℂ))) := by
  let g (t : E) (x : Space3) := f t x - c
  have hg : FlightFrameCoefficient I g := hf
  have hL := frame_compose_coefficient hg hI hK hKI ha hc m
  have hR := FlightFrameLeftForm.single (K := K) (I := I) (FlightFrameAtInfinity.const c) ha hc
  refine (hL.add hR.fit).congr fun t ht l _ => ?_
  obtain ⟨_,_,hOp⟩ := (FlightFrameAtInfinity.vanishing hg).multiplier hI hK hKI
  obtain ⟨_,hm,hB,_⟩ := hOp t ht
  have he : (fun x => (f t x : ℂ)) =
      (fun x => (g t x : ℂ)) + (fun _ => (c:ℂ)) := by
    ext x
    simp [g]
  rw [he,flight_frame_position_add hm hB measurable_const (fun _ => le_rfl),
    ContinuousLinearMap.comp_add,flight_frame_position_const,ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.smul_comp,ContinuousLinearMap.comp_id,ContinuousLinearMap.id_comp]

theorem FlightFrameLeftForm.product (h : FlightFrameLeftForm I K A)
    (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (m : ℕ) :
    FlightFrameLeftFit I K m (fun t l => M (fun k => a ((l^2)⁻¹ • k)) ∘L A t l) := by
  obtain ⟨ι,hι,p,c,u,d,hp,hu,hC,hd,hA⟩ := h
  have hSum := FlightFrameLeftFit.sum Finset.univ fun i _ =>
    (frame_right_fit (frame_compose_flat (hp i) hI hK hKI ha hc m) (hu i) (hC i)).scale (hd i)
  refine hSum.congr fun t ht l hl => ?_
  rw [hA t ht l hl,ContinuousLinearMap.comp_finsetSum]
  exact Finset.sum_congr rfl fun i _ => ContinuousLinearMap.comp_smul _ _ _

end QG.Scalar.Fields
