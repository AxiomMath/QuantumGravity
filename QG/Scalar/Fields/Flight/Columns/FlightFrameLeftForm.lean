import QG.Scalar.Fields.Flight.Columns.FlightFrameMapAlgebra
import QG.Scalar.Fields.Flight.Columns.FlightFrameMultiplierRows
import QG.Scalar.Fields.Flight.Columns.FlightFrameCoefficientMoments

/-! A finite left-ordered operator, evaluated at the rescaled momentum
before the spatial multiplication. All indices and all symbols are
fixed before the signed seed, the central momentum and the scale. -/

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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I K : Set E}
  {n m : ℕ}

def FlightFrameLeftForm (I K : Set E) (A : E → ℝ → Op) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (p : ι → E → Function3) (c : ι → ℝ)
      (a : ι → Space3 → ℂ) (b : ι → ℝ → ℂ),
    (∀ i, FlightFrameAtInfinity I (p i) (c i)) ∧
    (∀ i, ContDiff ℝ ∞ (a i)) ∧ (∀ i, HasCompactSupport (a i)) ∧
    (∀ i l, 2 ≤ l → ‖b i l‖ ≤ 1) ∧
    ∀ t ∈ K, ∀ l : ℝ, 2 ≤ l → A t l = ∑ i, b i l •
      (flightFramePositionOp (fun x => (p i t x : ℂ)) ∘L
        flightFrameMomentumOp (fun k => a i ((l^2)⁻¹ • k)))

namespace FlightFrameLeftForm

variable {A B : E → ℝ → Op}

theorem congr (h : FlightFrameLeftForm I K A)
    (he : ∀ t ∈ K, ∀ l, 2 ≤ l → B t l = A t l) : FlightFrameLeftForm I K B := by
  obtain ⟨ι,hι,p,c,a,b,hp,ha,hc,hb,hA⟩ := h
  exact ⟨ι,hι,p,c,a,b,hp,ha,hc,hb,fun t ht l hl => (he t ht l hl).trans (hA t ht l hl)⟩

theorem zero : FlightFrameLeftForm I K (fun _ _ => 0) := by
  refine ⟨Empty,inferInstance,0,0,0,0,?_,?_,?_,?_,?_⟩
  all_goals simp

theorem single {p : E → Function3} {c : ℝ} (hp : FlightFrameAtInfinity I p c)
    {a : Space3 → ℂ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) :
    FlightFrameLeftForm I K (fun t l => flightFramePositionOp (fun x => (p t x : ℂ)) ∘L
      flightFrameMomentumOp (fun k => a ((l^2)⁻¹ • k))) := by
  exact ⟨Unit,inferInstance,fun _ => p,fun _ => c,fun _ => a,fun _ _ => 1,
    fun _ => hp,fun _ => ha,fun _ => hc,fun _ _ _ => norm_one.le,by simp⟩

theorem momentum {a : Space3 → ℂ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) :
    FlightFrameLeftForm I K (fun _ l => flightFrameMomentumOp (fun k => a ((l^2)⁻¹ • k))) := by
  refine (single (FlightFrameAtInfinity.const 1) ha hc).congr fun _ _ _ _ => ?_
  simp only [Complex.ofReal_one,flight_frame_position_const,one_smul,ContinuousLinearMap.id_comp]

theorem scale (h : FlightFrameLeftForm I K A) {d : ℝ → ℂ} (hd : ∀ l, 2 ≤ l → ‖d l‖ ≤ 1) :
    FlightFrameLeftForm I K (fun t l => d l • A t l) := by
  obtain ⟨ι,hι,p,c,a,b,hp,ha,hc,hb,hA⟩ := h
  refine ⟨ι,hι,p,c,a,fun i l => d l * b i l,hp,ha,hc,?_,?_⟩
  · intro i l hl
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hd l hl)).trans (hb i l hl)
  intro t ht l hl
  simp only [hA t ht l hl,Finset.smul_sum,smul_smul]

theorem add (h : FlightFrameLeftForm I K A) (g : FlightFrameLeftForm I K B) :
    FlightFrameLeftForm I K (fun t l => A t l + B t l) := by
  obtain ⟨ι,hι,p,c,a,b,hp,ha,hc,hb,hA⟩ := h
  obtain ⟨κ,hκ,q,d,u,v,hq,hu,hd,hv,hB⟩ := g
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim p q,Sum.elim c d,Sum.elim a u,Sum.elim b v,
    ?_,?_,?_,?_,?_⟩
  · rintro (i|i)
    · exact hp i
    · exact hq i
  · rintro (i|i)
    · exact ha i
    · exact hu i
  · rintro (i|i)
    · exact hc i
    · exact hd i
  · rintro (i|i)
    · exact hb i
    · exact hv i
  intro t ht l hl
  simp only [hA t ht l hl,hB t ht l hl,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]

theorem position (h : FlightFrameLeftForm I K A) (hI : IsOpen I)
    (hK : IsCompact K) (hKI : K ⊆ I) {f : E → Function3}
    (hf : FlightFrameCoefficient I f) :
    FlightFrameLeftForm I K (fun t l =>
      flightFramePositionOp (fun x => (f t x : ℂ)) ∘L A t l) := by
  obtain ⟨ι,hι,p,c,a,b,hp,ha,hc,hb,hA⟩ := h
  have hv := FlightFrameAtInfinity.vanishing hf
  refine ⟨ι,hι,fun i t x => f t x * p i t x,fun i => 0 * c i,a,b,
    fun i => hv.mul (hp i),ha,hc,hb,?_⟩
  intro t ht l hl
  obtain ⟨_,_,hF⟩ := hv.multiplier hI hK hKI
  obtain ⟨_,hm,hB,_⟩ := hF t ht
  apply ContinuousLinearMap.ext
  intro u
  simp only [hA t ht l hl,ContinuousLinearMap.comp_apply,sum_apply,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨_,_,hP⟩ := (hp i).multiplier hI hK hKI
  obtain ⟨_,hpm,hD,_⟩ := hP t ht
  rw [smul_apply,smul_apply,map_smul]
  have hMul := flight_frame_position_mul hm hB hpm hD
  have hEq := DFunLike.congr_fun hMul (flightFrameMomentumOp (fun k => a i ((l^2)⁻¹ • k)) u)
  simp only [Complex.ofReal_mul]
  exact congrArg ((b i l) • ·) hEq

end FlightFrameLeftForm

end QG.Scalar.Fields
