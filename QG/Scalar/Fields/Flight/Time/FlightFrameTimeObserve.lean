import QG.Scalar.Fields.Flight.Time.FlightFrameTimeLowerPrice
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeUpper
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeAxis
import QG.Scalar.Fields.Flight.Time.FlightFrameTimePacketSum
import QG.Scalar.Fields.Flight.Time.FlightFrameTimePacketPath

/-! The observation of a scalar and of any of its first derivatives
on a moving line, with one common choice of spectrum. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

local notation "Slot" => Component ⊕ AuxiliarySlot

variable {c : Constants} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I K : Set E} {y : E → Amp}

def flightFrameTimeObserve (a : Option Axis) (z : Space3) (d : Space3 → ℂ) (ξ : Space3) : ℂ :=
  flightFrameTimePacket (fun k => flightFrameTimeMultiplier a z k * d k) ξ

theorem flight_frame_time_observe (B : StationaryEnergy c)
    (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    (hy : ∀ t ∈ I, inBall B.radius (y t) ∧ SmoothEnergy (y t))
    (hc : ∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ y) I) (i : Slot) (j : ℕ)
    {T : ℝ} (hT : 0 < T) :
    ∃ p : ℕ, ∃ C ≥ (0:ℝ), ∃ D ≥ (0:ℝ), ∀ {X Y : ℝ}, 0 ≤ X → 0 ≤ Y →
    ∀ {q : ℝ → E} {v : ℝ → Amp}, MapsTo q (Icc 0 T) K → ContinuousOn q (Icc 0 T) →
    ContinuousOn (coordinates 2 ∘ v) (Icc 0 T) →
    (∀ t ∈ Icc 0 T, AmpCore c (v t) ∧ xNorm 17 (v t) ≤ X ∧
      normAmp (weightedAmp (toAmp c (v t)) (fun k => (bracket k)⁻¹ ^ (j+1))) ≤ Y) →
    ∃ d : ℝ → Space3 → ℂ,
      (∀ t ∈ Icc 0 T, Measurable (d t) ∧
        (∀ a, derivWeight a (d t) =ᵐ[volume]
          ⇑(flightFrameTimeGradient B i (y (q t)) a (coordinates 2 (v t)))) ∧
        Integrable (fun k => (1+‖k‖)^11 * ‖d t k‖) ∧
        (∫ k, (1+‖k‖)^11 * ‖d t k‖) ≤ C*X) ∧
      ∀ (a : Option Axis) (z : ℝ → Space3), ContinuousOn z (Icc 0 T) →
      let P := fun t => flightFrameTimeObserve a (z t) (d t)
      (∀ ξ, ContinuousOn (fun t => P t ξ) (Icc 0 T)) ∧
      ∀ (g : ℝ → ℂ), ContinuousOn g (Icc 0 T) →
      ∀ {A : ℝ}, 0 ≤ A → (∀ t ∈ Icc 0 T, ‖g t‖ ≤ A) →
      let J := fun ξ => ∫ t in (0:ℝ)..T, g t * P t ξ
      Integrable J ∧
        ((∫ t in (0:ℝ)..T, g t *
          (flightFrameTimeAxis a (flightFrameTimeValue B i (y (q t)) (v t)) (z t) : ℂ)) =
          ((radialAngularFactor / flightFrameTimeVolume : ℝ) : ℂ) * ∫ ξ, J ξ) ∧
        (∀ ξ, ‖J ξ‖ ≤ D * A * X / (1+‖ξ‖)^4) ∧
        (∀ ξ, ‖J ξ‖ ≤ D * A * Y * (1+‖ξ‖)^p) := by
  obtain ⟨C,hC,upper⟩ := flight_frame_time_upper B hI hK hKI hy hc i
  obtain ⟨p,L,hL,lower⟩ := flight_frame_time_lower_price B hI hK hKI hy hc i j
  obtain ⟨R,hR,price⟩ := flight_frame_time_packet_sum hT
  refine ⟨p,C,hC,R * (C+L),by positivity,?_⟩
  intro X Y hX hY q v hq hq' hv' hv
  choose! d spec using fun (t : ℝ) (ht : t ∈ Icc 0 T) => upper (q t) (hq ht) (hv t ht).1.1
  have hd := fun t ht => (spec t ht).1
  have hi := fun t ht => (spec t ht).2.1
  have he := fun t ht => (spec t ht).2.2.1
  have hg := fun t ht => (spec t ht).2.2.2.1
  have hW := fun t ht => (spec t ht).2.2.2.2.1
  have hB := fun t ht => (spec t ht).2.2.2.2.2
  have bound (t) (ht : t ∈ Icc 0 T) : (∫ k, (1+‖k‖)^11 * ‖d t k‖) ≤ C*X :=
    (hB t ht).trans (mul_le_mul_of_nonneg_left (hv t ht).2.1 hC)
  refine ⟨d,fun t ht => ⟨hd t ht,hg t ht,hW t ht,bound t ht⟩,?_⟩
  intro a z hz P
  let m := fun t k => flightFrameTimeMultiplier a (z t) k
  let f := fun t k => m t k * d t k
  obtain ⟨hM,hN⟩ := flight_frame_time_multiplier a
  have hm (t) : Measurable (m t) :=
    (hM.comp ((continuous_const (y := z t)).prodMk continuous_id)).measurable
  have hf (t) (ht : t ∈ Icc 0 T) : AEStronglyMeasurable (f t) volume :=
    ((hm t).mul (hd t ht)).aestronglyMeasurable
  have hb (t k) : ‖f t k‖ ≤ (1+‖k‖) * ‖d t k‖ :=
    (norm_mul (m t k) (d t k)).trans_le (mul_le_mul_of_nonneg_right (hN (z t) k) (norm_nonneg _))
  have major (t k) : (1+‖k‖)^10 * ‖f t k‖ ≤ (1+‖k‖)^11 * ‖d t k‖ :=
    (mul_le_mul_of_nonneg_left (hb t k) (by positivity)).trans_eq (by rw [← mul_assoc,← pow_succ])
  have hfi (t) (ht : t ∈ Icc 0 T) : Integrable (fun k => (1+‖k‖)^10 * ‖f t k‖) := by
    have hR : Continuous (fun k : Space3 => (1+‖k‖)^10) := by fun_prop
    refine (hW t ht).mono' (hR.aestronglyMeasurable.mul (hf t ht).norm) (.of_forall fun k => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact major t k
  let G := fun a t => flightFrameTimeGradient B i (y (q t)) a (coordinates 2 (v t))
  have hG (a) : ContinuousOn (G a) (Icc 0 T) := by
    have hq₀ : ContinuousOn (fun t => flightFrameTimeGraph B i (y (q t))) (Icc 0 T) := by
      have h := (flight_frame_time_graph B hy hc i).continuousOn.comp
        (hq'.prodMk (continuousOn_const (c := (0:Space3))))
        (fun t ht => ⟨hKI (hq ht),mem_univ _⟩)
      have zero (u : Amp) : DS.translate 0 u = u := by
        funext k
        simp [DS.translate,cis]
      simpa only [Function.comp_def,neg_zero,zero] using h
    exact angularFourierL2.continuous.comp_continuousOn
      ((scalarDerivativeL2 [a] (by simp) (by simp)).continuous.comp_continuousOn (hq₀.clm_apply hv'))
  have hP (ξ) : ContinuousOn (fun t => P t ξ) (Icc 0 T) :=
    flight_frame_time_packet_path hG hg hd hW m (fun t _ => hm t)
      (fun k => by
        have h := hM.comp_continuousOn (hz.prodMk (continuousOn_const (c := k)))
        exact h) (fun t _ => hN (z t)) ξ
  refine ⟨hP,?_⟩
  intro g hgc A hA hga J
  have cost (t) (ht : t ∈ Icc 0 T) : (∫ k, (1+‖k‖)^10 * ‖f t k‖) ≤ C*X :=
    (integral_mono (hfi t ht) (hW t ht) (major t)).trans (bound t ht)
  obtain ⟨hJ,sum,tail,small⟩ := price f g hf hfi hP hgc hA (mul_nonneg hC hX) hga cost
  refine ⟨hJ,?_,fun ξ => (tail ξ).trans ?_,?_⟩
  · have eq (t) (ht : t ∈ Icc 0 T) :
        g t * (flightFrameTimeAxis a (flightFrameTimeValue B i (y (q t)) (v t)) (z t) : ℂ) =
          (radialAngularFactor:ℂ) * (g t * ∫ k, f t k) := by
      obtain ⟨h₀,h₁⟩ := hy _ (hKI (hq ht))
      rw [flight_frame_time_axis (flight_frame_time_value_smooth B h₀ h₁ (hv t ht).1.1 i)
        (hi t ht) (hW t ht) (he t ht),mul_left_comm]
    change _ = _ * ∫ ξ, ∫ t in (0:ℝ)..T, g t * flightFrameTimePacket (f t) ξ
    rw [sum,Complex.ofReal_div,← mul_assoc,div_mul_cancel₀ _
      (Complex.ofReal_ne_zero.mpr flight_frame_time_balance.1.ne'),← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t ht => eq t (by rwa [uIcc_of_le hT.le] at ht)
  · apply div_le_div_of_nonneg_right _ (by positivity)
    rw [← mul_assoc, mul_right_comm R A]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right hL) hR) hA) hX
  have test (t) (ht : t ∈ Icc 0 T) (ξ) :
      ‖flightFrameTimePacket (f t) ξ‖ ≤ L * Y * (1+‖ξ‖)^p := by
    rw [mul_right_comm]
    exact (lower (q t) (hq ht) (hv t ht).1 (d t) (hg t ht) ξ (f t) (hb t)).trans
      (mul_le_mul_of_nonneg_left (hv t ht).2.2 (by positivity))
  intro ξ
  refine (small (mul_nonneg hL hY) test ξ).trans ?_
  rw [← mul_assoc (R*A),mul_right_comm R A]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left hC) hR) hA) hY) (by positivity)

end QG.Scalar.Fields
