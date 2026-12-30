import QG.Scalar.Measurements.Stations.Pulses.StationMomentShift
import QG.Scalar.Measurements.Stations.Pulses.StationPulseMomentScale
import QG.Scalar.Measurements.Stations.Pulses.StationMomentActions

/-! Bounds after insertions, measured by the number of quadratic factors still available. -/

noncomputable section
open scoped Classical InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Canonical.StationFlags

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {H K : Hilbert} {ι : Type} [Fintype ι]

/-- Every continuation by n ordered shifted quadratics remains in E and
costs at most b times the product of its individual costs. -/
def StationMomentControl (E : Submodule ℂ H.E) (R : AxisIndex ι → Module.End ℂ H.E)
    (W : Matrix (AxisIndex ι) (AxisIndex ι) ℝ) : ℕ → H.E → ℝ → Prop
  | 0, v, b => v ∈ E ∧ ‖v‖ ≤ b
  | n+1, v, b => ∀ (M : Matrix (AxisIndex ι) (AxisIndex ι) ℝ) (μ : ℝ), Mᵀ = M →
      StationMomentControl E R W n (stationMomentShift R M μ v) (b * stationMomentCost W M μ)

namespace StationMomentControl

variable {E : Submodule ℂ H.E} {R : AxisIndex ι → Module.End ℂ H.E}
    {W : Matrix (AxisIndex ι) (AxisIndex ι) ℝ} {n : ℕ} {v z : H.E} {b c : ℝ}

theorem step (h : StationMomentControl E R W (n+1) v b)
    (M : Matrix (AxisIndex ι) (AxisIndex ι) ℝ) (μ : ℝ) (hM : Mᵀ = M) :
    StationMomentControl E R W n (stationMomentShift R M μ v) (b * stationMomentCost W M μ) := by
  rw [StationMomentControl] at h
  exact h M μ hM

theorem lower (h : StationMomentControl E R W (n+1) v b) :
    StationMomentControl E R W n v b := by
  simpa [stationMomentCost, stationMomentShift, stationMomentRaw, stationHilbertSchmidt]
    using h.step 0 (-1) (Matrix.transpose_zero)

theorem base (h : StationMomentControl E R W n v b) : v ∈ E ∧ ‖v‖ ≤ b := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih h.lower

theorem mono (h : StationMomentControl E R W n v b) (hb : b ≤ c) :
    StationMomentControl E R W n v c := by
  induction n generalizing v b c with
  | zero => exact ⟨h.base.1,h.base.2.trans hb⟩
  | succ n ih =>
    rw [StationMomentControl]
    intro M μ hM
    exact ih (h.step M μ hM) (mul_le_mul_of_nonneg_right hb
      (add_nonneg (norm_nonneg _) (abs_nonneg _)))

theorem add (h : StationMomentControl E R W n v b) (k : StationMomentControl E R W n z c) :
    StationMomentControl E R W n (v+z) (b+c) := by
  induction n generalizing v z b c with
  | zero =>
    exact ⟨E.add_mem h.base.1 k.base.1, (norm_add_le _ _).trans (add_le_add h.base.2 k.base.2)⟩
  | succ n ih =>
    rw [StationMomentControl]
    intro M μ hM
    rw [map_add,add_mul]
    exact ih (h.step M μ hM) (k.step M μ hM)

theorem sub (h : StationMomentControl E R W n v b) (k : StationMomentControl E R W n z c) :
    StationMomentControl E R W n (v-z) (b+c) := by
  induction n generalizing v z b c with
  | zero =>
    exact ⟨E.sub_mem h.base.1 k.base.1, (norm_sub_le _ _).trans (add_le_add h.base.2 k.base.2)⟩
  | succ n ih =>
    rw [StationMomentControl]
    intro M μ hM
    rw [map_sub,add_mul]
    exact ih (h.step M μ hM) (k.step M μ hM)

theorem smul (h : StationMomentControl E R W n v b) (a : ℂ) :
    StationMomentControl E R W n (a • v) (‖a‖*b) := by
  induction n generalizing v b with
  | zero =>
    exact ⟨E.smul_mem a h.base.1, (norm_smul a v).trans_le
      (mul_le_mul_of_nonneg_left h.base.2 (norm_nonneg _))⟩
  | succ n ih =>
    rw [StationMomentControl]
    intro M μ hM
    rw [map_smul,mul_assoc]
    exact ih (h.step M μ hM)

end StationMomentControl

/-- A single constant suffices for all three-factor continuations on any
fixed flag, even when the span of the chosen columns is proper. -/
theorem stationMomentControl {a : ℕ} (ha : 14 ≤ a) :
    ∃ C ≥ (1:ℝ), ∀ {ι : Type} [Fintype ι] {H K : Hilbert}
    (V : (ι → ℕ) → Iso K H),
    (∀ m n, m ≠ n → ∀ v z, ⟪V m v,V n z⟫_ℂ = 0) →
    let E := stationMomentCore (fun n => V n)
    ∃ R : AxisIndex ι → Module.End ℂ H.E, StationMomentLadder (fun n => V n) R ∧
      (∀ i v, v ∈ E → R i v ∈ E ∧ ∀ z ∈ E, ⟪R i v,z⟫_ℂ = ⟪v,R i z⟫_ℂ) ∧
      ∀ {σ : Type} [Fintype σ] (q : ι → Option Bit) (b : σ → ι → Option Bit),
      Function.Injective b → (∀ t i, (q i).isSome = (b t i).isSome) →
      ∀ v : σ → K.E, let u := stationMomentBare (fun n => V n) a b v
      StationMomentControl E R (stationMomentWeight a q) 3 u (C * ‖u‖) := by
  obtain ⟨C,hC,h⟩ := stationMomentShift_algebraic ha
  refine ⟨C,hC,?_⟩
  intro ι _ H K V ho E
  obtain ⟨R,hR,hs⟩ := stationMomentActions V ho
  refine ⟨R,hR,hs,?_⟩
  intro σ _ q b hb hq v u
  have hV (m n : ι → ℕ) (z w : K.E) :
      ⟪V m z,V n w⟫_ℂ = if m = n then ⟪z,w⟫_ℂ else 0 := by
    split
    · subst n
      exact (V m).inner_map_map _ _
    · exact ho m n ‹_› z w
  rw [StationMomentControl]
  intro A α hA
  rw [StationMomentControl]
  intro B β hB
  rw [StationMomentControl]
  intro D γ hD
  rw [StationMomentControl]
  let M := ![A,B,D]
  let μ := ![α,β,γ]
  have hM (i : Fin 3) : (M i)ᵀ = M i := by
    fin_cases i
    · exact hA
    · exact hB
    · exact hD
  have hh := h (fun n => V n) hV R hR hs q b hb hq v M hM μ
  refine ⟨hh.1,hh.2.trans_eq ?_⟩
  rw [Fin.prod_univ_three]
  let W := stationMomentWeight a q
  change C * (stationMomentCost W A α * stationMomentCost W B β *
    stationMomentCost W D γ) * ‖u‖ = _
  ring

end QG.Scalar.Measurements.Stations
