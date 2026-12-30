import QG.Scalar.Fields.Flight.Columns.FlightFramePositionUnique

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

open Boson

open scoped InnerProductSpace

theorem flight_frame_momentum_adjoint {f : Space3 → ℂ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ k, ‖f k‖ ≤ M) (u v : FourierLp) :
    ⟪flightFrameMomentumOp f u,v⟫_ℂ =
      ⟪u,flightFrameMomentumOp (fun k => conj (f k)) v⟫_ℂ := by
  have hConj : Measurable (fun k => conj (f k)) := Complex.continuous_conj.measurable.comp hf
  have hConjBound (k : Space3) : ‖conj (f k)‖ ≤ M := by simpa only [Complex.norm_conj] using hM k
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(flight_frame_momentum_op hf hM).2 u, (flight_frame_momentum_op hConj hConjBound).2 v]
    with k hk hk'
  rw [show flightFrameMomentumOp f u k = f k * u k from hk,
    show flightFrameMomentumOp (fun k => conj (f k)) v k = conj (f k) * v k from hk']
  simp only [RCLike.inner_apply', map_mul]
  ring

theorem flight_frame_position_adjoint {f : Space3 → ℂ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) (u v : FourierLp) :
    ⟪flightFramePositionOp f u,v⟫_ℂ =
      ⟪u,flightFramePositionOp (fun x => conj (f x)) v⟫_ℂ := by
  let U := Lp.fourierTransformₗᵢ Space3 ℂ
  let F (x : Space3) := f ((2 * Real.pi) • x)
  have hF : Measurable F := hf.comp (continuous_id.const_smul (2 * Real.pi)).measurable
  change ⟪U (flightFrameMomentumOp F (U.symm u)), v⟫_ℂ =
    ⟪u, U (flightFrameMomentumOp (fun x => conj (F x)) (U.symm v))⟫_ℂ
  rw [← U.symm.inner_map_map (U (flightFrameMomentumOp F (U.symm u))) v,
    ← U.symm.inner_map_map u (U (flightFrameMomentumOp (fun x => conj (F x)) (U.symm v))),
    U.symm_apply_apply, U.symm_apply_apply]
  exact flight_frame_momentum_adjoint hF (fun x => hM ((2 * Real.pi) • x)) (U.symm u) (U.symm v)

open scoped SchwartzMap in
theorem flight_frame_position_dual {f g : Space3 → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hF : ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M) (hG : ∃ M : ℝ, ∀ x, ‖g x‖ ≤ M)
    (h : ∀ u v : 𝓢(Space3, ℂ), ⟪flightFramePositionOp f (u.toLp 2 volume),v.toLp 2 volume⟫_ℂ =
      ⟪u.toLp 2 volume,flightFramePositionOp g (v.toLp 2 volume)⟫_ℂ) :
    ∀ x, conj (f x) = g x := by
  obtain ⟨M, hM⟩ := hF
  let F (x : Space3) := conj (f x)
  have hSame (v : 𝓢(Space3, ℂ)) :
      flightFramePositionOp F (v.toLp 2 volume) = flightFramePositionOp g (v.toLp 2 volume) := by
    let d := flightFramePositionOp F (v.toLp 2 volume) - flightFramePositionOp g (v.toLp 2 volume)
    have hZero (w : FourierLp) : ⟪w, d⟫_ℂ = 0 := by
      apply (SchwartzMap.denseRange_toLpCLM (E := Space3) (F := ℂ) (μ := volume)
        (p := 2) ENNReal.ofNat_ne_top).induction_on (p := fun z => ⟪z, d⟫_ℂ = 0) w
      · exact isClosed_eq (continuous_id.inner continuous_const) continuous_const
      intro s
      change ⟪s.toLp 2 volume,
        flightFramePositionOp F (v.toLp 2 volume) - flightFramePositionOp g (v.toLp 2 volume)⟫_ℂ = 0
      rw [inner_sub_right, sub_eq_zero]
      exact (flight_frame_position_adjoint hf.measurable hM (s.toLp 2 volume)
        (v.toLp 2 volume)).symm.trans (h s v)
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (hZero d))
  let symbols (b : Bool) : Space3 → ℂ := b.rec g F
  let weights (b : Bool) : ℂ := b.rec (-1) 1
  have hContinuous (b : Bool) : Continuous (symbols b) := by
    cases b
    · exact hg
    · exact Complex.continuous_conj.comp hf
  have hBound (b : Bool) : ∃ C : ℝ, ∀ x, ‖symbols b x‖ ≤ C := by
    cases b
    · exact hG
    · refine ⟨M, fun x => ?_⟩
      change ‖conj (f x)‖ ≤ M
      simpa only [Complex.norm_conj] using hM x
  have hSum (v : 𝓢(Space3, ℂ)) :
      ∑ b, weights b • flightFramePositionOp (symbols b) (v.toLp 2 volume) = 0 := by
    simp only [Fintype.sum_bool, symbols, weights, neg_smul, one_smul, hSame v]
    abel
  intro x
  have hx := flight_frame_position_unique hContinuous hBound hSum x
  simp only [Fintype.sum_bool, symbols, weights, one_mul, neg_mul] at hx
  exact sub_eq_zero.mp (by linear_combination hx : conj (f x) - g x = 0)

end QG.Scalar.Fields
