import QG.Scalar.Fields.Flight.Columns.FlightFrameLeadingExpansion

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

local notation "W" => flightFrameWindowOp
local notation "Coefficients" => ℕ → E → Symbol
local notation "Operator" => E → ℝ → Op

variable {A B : E → ℝ → Op} {U V : ℕ → E → Symbol}

open scoped Topology SchwartzMap

theorem FlightFrameExpansion.carrier (h : FlightFrameExpansion I d A U a) (hI : IsOpen I)
    {t : E} (ht : t ∈ I) (T : Space3 → FourierLp →ₗᵢ[ℂ] FourierLp)
    (hT : ∀ q u, ⇑(T q u) =ᵐ[volume] fun k => u (k-q))
    (hP : ∀ {f : Space3 → ℂ}, Measurable f → ∀ {M : ℝ}, (∀ x, ‖f x‖ ≤ M) →
      ∀ q u, T q (flightFramePositionOp f u) = flightFramePositionOp f (T q u))
    (p : Space3) (hp : ‖p‖ = 1) :
    let f := fun x => U 0 t x p
    Continuous f ∧ (∃ M : ℝ, ∀ x, ‖f x‖ ≤ M) ∧
    ∀ u : 𝓢(Space3, ℂ),
      Tendsto (fun l : ℝ => ‖A t l (T (l^2 • p) (u.toLp 2 volume)) -
        T (l^2 • p) (flightFramePositionOp f (u.toLp 2 volume))‖) atTop (𝓝 0) := by
  intro f
  obtain ⟨ι, hι, s, c, b, hs, hb, hsep, _⟩ := h.leading.sep
  let g (i : ι) := fun x => (s i t x : ℂ)
  have hgc (i : ι) : Continuous (g i) ∧ ∃ B : ℝ, ∀ x, ‖g i x‖ ≤ B := by
    obtain ⟨B, _, hB⟩ := (hs i).multiplier hI isCompact_singleton (singleton_subset_iff.mpr ht)
    obtain ⟨hSmooth, _, hBound, _⟩ := hB t (mem_singleton _)
    exact ⟨Complex.continuous_ofReal.comp hSmooth.continuous, B, hBound⟩
  choose M hM using fun i => (hgc i).2
  let χ := fun i => flightFrameWindow * b i
  have hχ (i : ι) : ContDiff ℝ ∞ (χ i) ∧ HasCompactSupport (χ i) :=
    flight_frame_window_smooth (hb i)
  have hp₀ : p ≠ 0 := norm_pos_iff.mp (by rw [hp]; exact zero_lt_one)
  have hWindow : flightFrameWindow p = 1 :=
    flight_frame_window.2.2.2.2.1 p (by rw [hp]; constructor <;> norm_num)
  have hfSum (x : Space3) : f x = ∑ i, χ i p * g i x := by
    change U 0 t x p = _
    rw [hsep t ht x p hp₀]
    simp only [χ, g, Pi.mul_apply, hWindow, one_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hfCont : Continuous f := by
    rw [show f = fun x => ∑ i, χ i p * g i x from funext hfSum]
    exact continuous_finsetSum Finset.univ fun i _ => continuous_const.mul (hgc i).1
  let C₀ := ∑ i, ‖χ i p‖ * M i
  have hfBound (x : Space3) : ‖f x‖ ≤ C₀ := by
    rw [hfSum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM i x) (norm_nonneg _)
  refine ⟨hfCont, ⟨C₀, hfBound⟩, fun u => ?_⟩
  let z := u.toLp 2 volume
  have hCombine : ∑ i, χ i p • flightFramePositionOp (g i) z = flightFramePositionOp f z := by
    let F := Lp.fourierTransformₗᵢ Space3 ℂ
    let r (i : ι) : FourierLp := χ i p • F.symm (flightFramePositionOp (g i) z)
    have hTerm (i : ι) : ∀ᵐ x ∂volume,
        r i x = χ i p * (g i ((2 * Real.pi) • x) * F.symm z x) := by
      filter_upwards [Lp.coeFn_smul (χ i p) (F.symm (flightFramePositionOp (g i) z)),
        (flight_frame_position_op (hgc i).1.measurable (hM i)).2 z] with x hx hx'
      change r i x = _ at hx
      change F.symm (flightFramePositionOp (g i) z) x =
        g i ((2 * Real.pi) • x) * F.symm z x at hx'
      simp only [hx, Pi.smul_apply, smul_eq_mul, hx']
    apply F.symm.injective
    simp only [map_sum, map_smul]
    apply Lp.ext
    change ⇑(∑ i, r i) =ᵐ[volume] ⇑(F.symm (flightFramePositionOp f z))
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ r, ae_all_iff.2 hTerm,
      (flight_frame_position_op hfCont.measurable hfBound).2 z] with x hsum hterm hpos
    change F.symm (flightFramePositionOp f z) x = f ((2 * Real.pi) • x) * F.symm z x at hpos
    rw [hsum, hpos, hfSum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (hterm i).trans (mul_assoc _ _ _).symm
  let V (l : ℝ) := T (l ^ 2 • p) z
  let Y (l : ℝ) := T (l ^ 2 • p) (flightFramePositionOp f z)
  have hLimit : Tendsto (fun l : ℝ => ‖W (U 0 t) l (V l) - Y l‖) atTop (𝓝 0) := by
    refine (flight_frame_carrier_limit T hT hP (fun i => (hgc i).1.measurable)
      (fun i => (hgc i).2) (fun i => (hχ i).1) (fun i => (hχ i).2) p z).congr ?_
    intro l
    have hW := flight_frame_window_entry hI hs hb ht (H := U 0 t) (hsep t ht) l
    dsimp only [V, Y]
    rw [FlightFrameLeftAction.window (H := U 0 t) (l := l) hW, hCombine]
  obtain ⟨N, C, _, hNorm⟩ := h.first isCompact_singleton (singleton_subset_iff.mpr ht)
  obtain ⟨B, _, hMoment⟩ := flight_frame_carrier_moment T hT u N
  have hError : Tendsto (fun l : ℝ => ‖A t l (V l) - W (U 0 t) l (V l)‖) atTop (𝓝 0) := by
    have hDecay : Tendsto (fun l : ℝ => C * B * (l⁻¹) ^ 2) atTop (𝓝 0) := by
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using
        ((tendsto_inv_atTop_zero : Tendsto (fun l : ℝ => l⁻¹) atTop (𝓝 0)).pow 2).const_mul (C * B)
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hDecay
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with l hl
    exact hNorm t (mem_singleton t) hl p (by rw [hp]; norm_num) (by rw [hp]; norm_num)
      (hMoment p l (le_trans (by norm_num) hl))
  change Tendsto (fun l : ℝ => ‖A t l (V l) - Y l‖) atTop (𝓝 0)
  have hSum : Tendsto (fun l : ℝ => ‖A t l (V l) - W (U 0 t) l (V l)‖ +
      ‖W (U 0 t) l (V l) - Y l‖) atTop (𝓝 0) := by
    simpa only [add_zero] using hError.add hLimit
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) (.of_forall fun l => ?_) hSum
  simpa only [dist_eq_norm] using dist_triangle (A t l (V l)) (W (U 0 t) l (V l)) (Y l)

end QG.Scalar.Fields
