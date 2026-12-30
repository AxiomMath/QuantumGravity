import QG.Scalar.Measurements.Stations.Pulses.StationMomentCount
import QG.Scalar.Measurements.Stations.Pulses.StationMomentTail
import QG.Scalar.Measurements.Stations.Pulses.StationPulseMomentScale

/-! Count projection tails before and after the moving flip. -/

noncomputable section
open scoped Classical InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Canonical.StationFlags

set_option autoImplicit false

/-- Weak quadrature tests on the number columns of one row. -/
def StationCountAxes {H K Y Z : Hilbert} {ι κ τ : Type} [Fintype ι]
    (T : Columns H ((κ → ℕ) × τ)) (J : Split H K Y) (I : Finset κ)
    (E : Submodule ℂ Z.E) (R : AxisIndex ι → Module.End ℂ Z.E)
    (V : Unitary Z Y) (P : Matrix (AxisIndex ι) (AxisIndex ↥I) ℝ) : Prop :=
    ∀ u ∈ E, ∀ (j : ↥I) (s : Bool) (n : κ → ℕ) (y : τ) a b,
      let i := j.val
      let f := fun m => J.pair (T.V (m,y) a) b
      ⟪stationMomentStep s (n i) true • f (changeNumber n i (n i+1)) +
        stationMomentStep s (n i) false • f (changeNumber n i (n i-1)),V u⟫_ℂ =
        ⟪f n,V (stationMomentAxis R (P.col (j,s)) u)⟫_ℂ

/-- Both physical count tails bound the moving compression error. -/
theorem stationPulseCounts {B : ℝ} (hB : 1 ≤ B) :
    ∃ L ≥ B, ∀ {H K Y Z : Hilbert} {ι κ τ : Type} [Fintype ι]
      (T : Columns H ((κ → ℕ) × τ)) (J : Split H K Y) (I : Finset κ)
      (E : Submodule ℂ Z.E) (R : AxisIndex ι → Module.End ℂ Z.E)
      (W : Matrix (AxisIndex ι) (AxisIndex ι) ℝ)
      (V : Unitary Z Y) (D : Unitary Y Y) (O : Op Y)
      (P Q : Matrix (AxisIndex ι) (AxisIndex ↥I) ℝ) (cap : ℕ)
      {d ε : ℝ}, 1 ≤ d → 0 ≤ ε → 1 ≤ d*ε^2 → (I.card:ℝ) ≤ B*d → L*d ≤ (cap:ℝ) →
      ‖W‖ ≤ B → ‖P‖ ≤ B → ‖Q‖ ≤ B → (∀ i v, v ∈ E → R i v ∈ E) →
      StationCountAxes T J I E R V P → StationCountAxes T J I E R (V.trans D) Q →
      let A := J.left.pull (stationColumnProjection T {l | (∑ i ∈ I, l.1 i) ≤ cap})
      (∀ u, ‖O u - D u‖ ≤ ‖A u - u‖ + ‖A (D u) - D u‖) →
      ∀ {n v b}, StationMomentControl E R W n v b → ‖O (V v) - D (V v)‖ ≤ 2*b*(L*ε)^n := by
  let B' := 2*B + B^2
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hBB' : B ≤ B' := by dsimp only [B']; nlinarith [sq_nonneg B]
  obtain ⟨k,hk,hScale⟩ := stationPulseScale (hB.trans hBB')
  let L := B+k+1
  have hBL : B ≤ L := by dsimp only [L]; linarith
  have hkL : k ≤ L := by dsimp only [L]; linarith
  have hGapL : k+1 ≤ L := by dsimp only [L]; linarith
  refine ⟨L,hBL,?_⟩
  intro H K Y Z ι κ τ _ T J I E R W V D O P Q cap d ε hd hε hsize hI
    hcap hW hP hQ hR hBefore hAfter A hcut n v b hv
  have hd₀ : 0 < d := zero_lt_one.trans_le hd
  have hTail (U : Unitary Z Y) (S : Matrix (AxisIndex ι) (AxisIndex ↥I) ℝ)
      (hS : ‖S‖ ≤ B) (hAxes : StationCountAxes T J I E R U S) :
      ‖A (U v) - U v‖ ≤ b*(L*ε)^n := by
    let M := (1/4:ℝ) • (S*Sᵀ)
    let θ := (I.card:ℝ)/2
    obtain ⟨hM,hGraph⟩ := stationMomentCount T J I E R hR U S hAxes
    have hRank : M.rank ≤ 2*I.card := by
      dsimp only [M]
      rw [Matrix.rank_smul_of_mem_nonZeroDivisors _
        (mem_nonZeroDivisors_of_ne_zero (by norm_num : (1/4:ℝ) ≠ 0))]
      have h := (Matrix.rank_mul_le_left S Sᵀ).trans (Matrix.rank_le_card_width S)
      simpa only [AxisIndex, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe, Nat.mul_comm]
        using h
    have hRank' : (M.rank:ℝ) ≤ B'*d := calc
      _ ≤ 2*(I.card:ℝ) := by exact_mod_cast hRank
      _ ≤ 2*(B*d) := mul_le_mul_of_nonneg_left hI (by norm_num)
      _ = (2*B)*d := by ring
      _ ≤ B'*d := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (sq_nonneg B)) hd₀.le
    have hTranspose : ‖Sᵀ‖ = ‖S‖ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose S
    have hNorm : ‖M‖ ≤ B^2/4 := by
      dsimp only [M]
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1/4:ℝ))]
      calc
        _ ≤ (1/4:ℝ)*(‖S‖*‖Sᵀ‖) :=
          mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _) (by norm_num)
        _ ≤ (1/4:ℝ)*(B*B) := by
          rw [hTranspose]
          exact mul_le_mul_of_nonneg_left (mul_le_mul hS hS (norm_nonneg _) hB₀) (by norm_num)
        _ = _ := by ring
    have hNorm' : ‖M‖ ≤ B' :=
      hNorm.trans (by dsimp only [B']; nlinarith [sq_nonneg B])
    obtain ⟨hTrace,hCost⟩ := (hScale W M (σ := 0) (ω := 0) hd le_rfl le_rfl hε hsize
      (by simpa only [zero_mul] using zero_le_one.trans (hB.trans hBB'))
      (hW.trans hBB') hRank').2.2.2 hNorm'
    have hMean : (M*W).trace - θ ≤ k*d := by
      have hθ : 0 ≤ θ := by dsimp only [θ]; positivity
      linarith [(le_abs_self (M*W).trace).trans hTrace]
    have hGap : d ≤ (cap:ℝ) - ((M*W).trace - θ) := by
      have hCap' := (mul_le_mul_of_nonneg_right hGapL hd₀.le).trans hcap
      linarith
    have hCost' : stationMomentCost W M (M*W).trace ≤ d*(L*ε) := calc
      _ ≤ k*d*ε := hCost
      _ ≤ L*d*ε := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkL hd₀.le) hε
      _ = _ := by ring
    exact stationMomentTail T J (fun l => ∑ i ∈ I, l.1 i) cap U M hM θ hGraph
      hd₀ (mul_nonneg (hB₀.trans hBL) hε) hGap hCost' hv
  have h₁ := hTail V P hP hBefore
  have h₂ : ‖A (D (V v)) - D (V v)‖ ≤ b*(L*ε)^n := hTail (V.trans D) Q hQ hAfter
  calc
    _ ≤ ‖A (V v) - V v‖ + ‖A (D (V v)) - D (V v)‖ := hcut (V v)
    _ ≤ b*(L*ε)^n + b*(L*ε)^n := add_le_add h₁ h₂
    _ = _ := by ring

end QG.Scalar.Measurements.Stations
