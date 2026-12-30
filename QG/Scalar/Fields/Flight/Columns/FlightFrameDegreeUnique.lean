import QG.Scalar.Fields.Flight.Columns.FlightFrameDegree
import QG.Scalar.Fields.Flight.Columns.FlightFrameCarrier
import QG.Scalar.Fields.Flight.Columns.FlightFrameCarrierLimit
import QG.Scalar.Fields.Flight.Columns.FlightFramePositionUnique
import QG.Scalar.Fields.Flight.Columns.FlightFrameWindowOp
import QG.Scalar.Fields.Flight.Columns.FlightFrameApproximation

/-! Uniqueness of the homogeneous leading coefficient, by the modulated Schwartz probes in
`sp:III:frame-endcalc`. -/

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

open Boson Boson.TensorTests
open scoped InnerProductSpace

local notation "Symbol" => Space3 → Space3 → ℂ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I K : Set E} {F G : E → Symbol} {a b : Space3 → ℂ}

variable {d e : ℝ}

open scoped Topology SchwartzMap

theorem FlightFrameDegree.unique_zero (h : FlightFrameDegree I d F a)
    (hI : IsOpen I) {m : ℕ} (hm : 0 < m)
    (hA : FlightFrameApproximation K m (fun t => flightFrameWindowOp (F t)) 0)
    {t : E} (ht : t ∈ I) (htK : t ∈ K) :
    ∀ x k, k ≠ 0 → F t x k = 0 := by
  obtain ⟨T,hT,hP⟩ := flight_frame_carrier
  obtain ⟨ι,hι,f,c,b,hf,hb,hsep,_⟩ := h.sep
  let g (i : ι) := fun x => (f i t x : ℂ)
  have hgc (i) : Continuous (g i) ∧ ∃ B : ℝ, ∀ x, ‖g i x‖ ≤ B := by
    obtain ⟨B,_,hB⟩ := (hf i).multiplier hI isCompact_singleton (singleton_subset_iff.mpr ht)
    obtain ⟨hs,_,hp,_⟩ := hB t (mem_singleton _)
    exact ⟨Complex.continuous_ofReal.comp hs.continuous,B,hp⟩
  let χ := fun i => flightFrameWindow * b i
  have hχ (i) : ContDiff ℝ ∞ (χ i) ∧ HasCompactSupport (χ i) :=
    flight_frame_window_smooth (hb i)
  obtain ⟨N,C,hC,hNorm⟩ := hA
  have hTest (p : Space3) (hp : ‖p‖ = 1) (f₀ : 𝓢(Space3, ℂ)) :
      ∑ i, χ i p • flightFramePositionOp (g i) (f₀.toLp 2 volume) = 0 := by
    let u := f₀.toLp 2 volume
    let v := ∑ i, χ i p • flightFramePositionOp (g i) u
    let A := fun l : ℝ => flightFrameWindowOp (F t) l (T (l^2 • p) u)
    have hLimit : Tendsto (fun l : ℝ => ‖A l - T (l^2 • p) v‖) atTop (𝓝 0) := by
      refine (flight_frame_carrier_limit T hT hP (fun i => (hgc i).1.measurable)
        (fun i => (hgc i).2) (fun i => (hχ i).1) (fun i => (hχ i).2) p u).congr ?_
      intro l
      have hW := flight_frame_window_entry hI hf hb ht (H := F t) (hsep t ht) l
      dsimp only [A]
      rw [FlightFrameLeftAction.window (H := F t) (l := l) hW]
    obtain ⟨B,hB,hM⟩ := flight_frame_carrier_moment T hT f₀ N
    have hSmall : Tendsto (fun l => ‖A l‖) atTop (𝓝 0) := by
      have hPow : Tendsto (fun l : ℝ => C*B*(l⁻¹)^m) atTop (𝓝 0) := by
        simpa only [zero_pow hm.ne',mul_zero] using
          ((tendsto_inv_atTop_zero : Tendsto (fun l : ℝ => l⁻¹) atTop (𝓝 0)).pow m).const_mul (C*B)
      refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hPow
      filter_upwards [eventually_ge_atTop (2:ℝ)] with l hl
      have hn := hNorm t htK hl p (by rw [hp]; norm_num) (by rw [hp]; norm_num)
        (hM p l (le_trans (by norm_num) hl))
      simpa only [Pi.zero_apply,zero_apply,sub_zero] using hn
    have hv : ‖v‖ ≤ 0 := by
      refine le_of_tendsto_of_tendsto tendsto_const_nhds
        (show Tendsto (fun l : ℝ => ‖A l - T (l^2 • p) v‖ + ‖A l‖) atTop (𝓝 0) from
          by simpa only [add_zero] using hLimit.add hSmall) (.of_forall fun l => ?_)
      dsimp only
      rw [← (T (l^2 • p)).norm_map v, norm_sub_rev]
      exact norm_le_norm_sub_add _ _
    exact norm_le_zero_iff.mp hv
  intro x k hk
  let p := ‖k‖⁻¹ • k
  have hk₀ := norm_pos_iff.mpr hk
  have hp : ‖p‖ = 1 := by
    dsimp only [p]
    rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hk₀.ne']
  have hW : flightFrameWindow p = 1 :=
    flight_frame_window.2.2.2.2.1 p (by rw [hp]; constructor <;> norm_num)
  have hZero := flight_frame_position_unique (fun i => (hgc i).1) (fun i => (hgc i).2)
    (hTest p hp) x
  have hFx : F t x p = 0 := by
    rw [hsep t ht x p (norm_pos_iff.mp (by rw [hp]; exact zero_lt_one))]
    simpa only [χ,g,Pi.mul_apply,hW,one_mul,mul_comm] using hZero
  have hkp : ‖k‖ • p = k := smul_inv_smul₀ hk₀.ne' k
  exact (congrArg (F t x) hkp.symm).trans ((h.hom t ht x _ hk₀ p
    (norm_pos_iff.mp (by rw [hp]; exact zero_lt_one))).trans (by rw [hFx,smul_zero]))

end QG.Scalar.Fields
