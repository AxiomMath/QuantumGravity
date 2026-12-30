import QG.Scalar.Measurements.Stations.Pulses.StationMomentCompression
import QG.Scalar.Measurements.Stations.Pulses.StationMomentControl

/-! Compression of the linear variation on both sharp flag spaces. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Canonical.StationFlags
open scoped InnerProductSpace Classical Matrix

set_option autoImplicit false

/-- Matching the level drop to the difference of the two means kills the
compression, including off-diagonal idle tests. The exchanged test uses
flag orthogonality on the number core. -/
theorem stationMomentFirst {α τ : Type} [Fintype α] [Fintype τ]
    {Z K Y : Hilbert} {a : ℕ} (ha : 14 ≤ a)
    (L : (α → ℕ) → Iso K Z)
    (ho : ∀ m n, m ≠ n → ∀ v z, ⟪L m v,L n z⟫_ℂ = 0)
    (r : AxisIndex α → Module.End ℂ Z.E) (hr : StationMomentLadder (fun n => L n) r)
    (q : α → Option Bit) (b : τ → α → Option Bit)
    (hq : ∀ j i, (q i).isSome = (b j i).isSome)
    (H : Bool → Matrix (AxisIndex α) (AxisIndex α) ℝ)
    (hH : ∀ i, (H i)ᵀ = H i) (μ : Bool → ℝ)
    (V : Unitary Z Y) (F : Unitary Y Y) (v z : τ → K.E) :
    let E := stationMomentCore (fun n => L n)
    let W := stationMomentWeight a q
    let u := stationMomentBare (fun n => L n) a b v
    let w := stationMomentBare (fun n => L n) a b z
    let X := (2:ℂ)⁻¹ • (stationMomentShift r (H false) (μ false) -
      stationMomentShift r (H true) (μ true))
    (H false*W).trace - μ false = (H true*W).trace - μ true →
    (∀ s ∈ E, ∀ t ∈ E, ⟪F (V s),V t⟫_ℂ = 0) →
    ∀ {M : ℝ}, StationMomentControl E r W 3 w M →
      ⟪V u,V (X w)⟫_ℂ = 0 ∧ ⟪F (V u),V (X w)⟫_ℂ = 0 := by
  intro E W u w X hgap hflag M hw
  have hL (m n : α → ℕ) (y t : K.E) :
      ⟪L m y,L n t⟫_ℂ = if m = n then ⟪y,t⟫_ℂ else 0 := by
    split
    · subst n
      exact (L m).inner_map_map _ _
    · exact ho m n ‹_› y t
  have htest (i : Bool) :
      ⟪u,stationMomentShift r (H i) (μ i) w⟫_ℂ =
        (((H i * W).trace - μ i : ℝ) : ℂ) * ⟪u,w⟫_ℂ :=
    stationMomentCompression ha (fun n => L n) hL r hr q b b hq hq v z (H i) (hH i) (μ i)
  constructor
  · rw [V.inner_map_map]
    simp only [X, LinearMap.smul_apply, LinearMap.sub_apply, inner_smul_right,
      inner_sub_right, htest, hgap, sub_self, mul_zero]
  · apply hflag u (stationMomentBare_core _ _ _ _)
    exact E.smul_mem _ (E.sub_mem (hw.step _ _ (hH false)).base.1
      (hw.step _ _ (hH true)).base.1)

end QG.Scalar.Measurements.Stations
