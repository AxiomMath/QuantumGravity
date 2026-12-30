import QG.Scalar.Fields.Flight.Columns.FlightFrameMultiplierRows
import QG.Scalar.Fields.Flight.Columns.FlightFrameComposition
import QG.Scalar.Fields.Flight.Columns.FlightFrameCoefficientMoments

/-! The finite left expansion of a multiplier acting after a physical
coefficient. The norm bound is on the whole Fourier L² space, uniform
in the signed date and seed on the same compact strip. -/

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

def flightFrameOperatorComposition (a : Space3 → ℂ) (f : Function3) (N : ℕ) (s : ℝ) : Op :=
  ∑ j ∈ Finset.range (N+1), ∑ v : Fin j → Axis, (s:ℂ)^j •
    (flightFramePositionOp (fun x => (spatialDerivative f (List.ofFn v) x : ℂ)) ∘L
      flightFrameMomentumOp (fun k => flightFrameMomentumJet a j v (s • k)))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I K : Set E}
  {f : E → Function3} {a : Space3 → ℂ}

private theorem flight_frame_operator_spectrum (hf : FlightFrameCoefficient I f)
    (hI : IsOpen I) (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    {t : E} (ht : t ∈ I) {d : Space3 → ℂ} (hd : Measurable d)
    (he : ∀ x, radialAngularInverse d x = (f t x : ℂ)) {N : ℕ}
    (hi : Integrable (fun q => (1+‖q‖)^(N+1) * ‖d q‖)) (s : ℝ) (u : FourierLp) :
    ⇑(flightFrameOperatorComposition a (f t) N s u) =ᵐ[volume]
      flightFrameComposition a d (⇑u) N s := by
  have hs : ContDiff ℝ ∞ (f t) :=
    contDiffOn_univ.mp (hf.smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x hx => show (t,x) ∈ I ×ˢ univ from ⟨ht,hx⟩))
  unfold flightFrameOperatorComposition flightFrameComposition
  refine flight_frame_op_sum _ fun j hj => flight_frame_op_sum _ fun v _ => ?_
  obtain ⟨hD,hD₁,_,hInv⟩ := flight_frame_word_spectrum hd hi (Finset.mem_range.mp hj).le v
  obtain ⟨hJ,hComp⟩ := flight_frame_momentum_jet ha hc j v
  obtain ⟨_,_,hJet⟩ := flight_frame_scaled_multiplier hJ hComp
  have hWord := FlightFrameAtInfinity.vanishing (hf.word hI (List.ofFn v))
  obtain ⟨_,_,hF⟩ := hWord.multiplier hI isCompact_singleton (singleton_subset_iff.mpr ht)
  obtain ⟨_,hFm,hB,_⟩ := hF t (mem_singleton t)
  have hW := flight_frame_position_action (c := 0) hFm hB hD hD₁
    (fun x => (zero_add _).trans (hInv hs he x)) ((hJet s).2.2.2 u)
  rw [smul_apply,ContinuousLinearMap.comp_apply]
  refine (Lp.coeFn_smul _ _).trans ?_
  filter_upwards [hW] with k hk
  simp only [Pi.smul_apply,smul_eq_mul,hk,flightFrameSpatialProduct,zero_mul,zero_add]

theorem FlightFrameCoefficient.composition (hf : FlightFrameCoefficient I f)
    (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (N : ℕ) :
    ∃ M ≥ (0:ℝ), ∀ t ∈ K, ∀ s : ℝ, 0 ≤ s →
      ‖(flightFrameMomentumOp (fun k => a (s • k)) ∘L
          flightFramePositionOp (fun x => (f t x : ℂ))) -
        flightFrameOperatorComposition a (f t) N s‖ ≤ M*s^(N+1) := by
  obtain ⟨C,hC,h⟩ := flight_frame_composition ha hc N
  obtain ⟨D,hD,hSpec⟩ := hf.moments hI hK hKI (N+1)
  obtain ⟨_,_,hOp⟩ := (FlightFrameAtInfinity.vanishing hf).multiplier hI hK hKI
  obtain ⟨_,_,hA⟩ := flight_frame_scaled_multiplier ha hc
  refine ⟨C*D,mul_nonneg hC hD,?_⟩
  intro t ht s hs
  obtain ⟨d,hd,hd₁,he,hi,hPrice⟩ := hSpec t ht
  obtain ⟨_,hm,hB,_⟩ := hOp t ht
  let P := flightFramePositionOp (fun x => (f t x : ℂ))
  let L := flightFrameMomentumOp (fun k => a (s • k))
  let R := flightFrameOperatorComposition a (f t) N s
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  have hP : ⇑(P u) =ᵐ[volume] radialAngularProductSpectrum d (⇑u) := by
    have hw := flight_frame_position_action (u := u) (c := 0) hm hB hd hd₁
      (fun x => (zero_add _).trans (he x)) EventuallyEq.rfl
    filter_upwards [hw] with k hk
    simpa only [flightFrameSpatialProduct,zero_mul,zero_add] using hk
  have hR := flight_frame_operator_spectrum hf hI ha hc (hKI ht) hd he hi s u
  have hEq : ⇑(L (P u) - R u) =ᵐ[volume] fun k =>
      a (s • k) * radialAngularProductSpectrum d (⇑u) k - flightFrameComposition a d (⇑u) N s k := by
    filter_upwards [Lp.coeFn_sub (L (P u)) (R u),(hA s).2.2.2 (P u),hP,hR]
      with k hSub hL hProd hRes
    change L (P u) k = a (s • k) * P u k at hL
    change R u k = _ at hRes
    rw [hSub,Pi.sub_apply,hL,hProd,hRes]
  change ‖L (P u) - R u‖ ≤ _
  rw [Lp.norm_def,eLpNorm_congr_ae hEq,toReal_eLpNorm]
  refine (h hs hd (Lp.stronglyMeasurable u).measurable (Lp.memLp u) hi).2.trans ?_
  rw [mul_right_comm (C*D)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPrice hC) (norm_nonneg u))
    (pow_nonneg hs _)

end QG.Scalar.Fields
