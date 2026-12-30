import QG.Scalar.Measurements.Survey.Estimation.StationKernelChannelMatrix
import QG.Scalar.BlackHoles.Records.Memory.Stability
import QG.Witness.Amplification

/-! Finite amplified kernel bounds for channels and complete-error comparisons. -/

noncomputable section
open scoped Classical BigOperators InnerProductSpace ComplexConjugate

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Witness QG.Recognition QG.Scalar.Records
open private stationKernelChannelTest stationKernelChannelTest_norm stationKernelChannelVector
  stationKernelChannelVector_norm stationKernelChannelTest_pullEntry
  from QG.Scalar.Measurements.Survey.Estimation.StationKernelChannelMatrix
open NormedSpace (normalize norm_normalize norm_smul_normalize)

set_option autoImplicit false

private theorem stationKernelChannel_opNorm {H : Hilbert} (D : Op H) {r : ℝ}
    (hr : 0 ≤ r) (hD : ∀ w : H.E, ‖⟪w, D w⟫_ℂ‖ ≤ r * ‖w‖^2) : ‖D‖ ≤ 2*r := by
  have hPair (u v : H.E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
      ‖⟪u, D v⟫_ℂ‖ ≤ 2*r := by
    let a := ⟪D (u + v), u + v⟫_ℂ
    let b := ⟪D (u - v), u - v⟫_ℂ
    let c := ⟪D (u + Complex.I • v), u + Complex.I • v⟫_ℂ
    let d := ⟪D (u - Complex.I • v), u - Complex.I • v⟫_ℂ
    have hDiag (w : H.E) : ‖⟪D w, w⟫_ℂ‖ ≤ r * ‖w‖^2 := by rw [norm_inner_symm]; exact hD w
    have hSquare := parallelogram_law_with_norm ℂ u v
    have hSquareI := parallelogram_law_with_norm ℂ u (Complex.I • v)
    simp only [hu, hv, one_pow] at hSquare
    simp only [norm_smul, Complex.norm_I, one_mul, hu, hv, one_pow] at hSquareI
    rw [norm_inner_symm]
    change ‖⟪D.toLinearMap v, u⟫_ℂ‖ ≤ 2*r
    rw [inner_map_polarization D.toLinearMap u v, norm_div, Complex.norm_ofNat]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).2
    change ‖a - b + Complex.I * c - Complex.I * d‖ ≤ 2*r*4
    calc
      _ ≤ ‖a - b + Complex.I * c‖ + ‖Complex.I * d‖ := norm_sub_le _ _
      _ ≤ ‖a - b‖ + ‖Complex.I * c‖ + ‖Complex.I * d‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ‖a‖ + ‖b‖ + ‖Complex.I * c‖ + ‖Complex.I * d‖ :=
        add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
      _ ≤ r * ‖u + v‖^2 + r * ‖u - v‖^2 +
          r * ‖u + Complex.I • v‖^2 + r * ‖u - Complex.I • v‖^2 := by
        simp only [norm_mul, Complex.norm_I, one_mul]
        exact add_le_add (add_le_add (add_le_add (hDiag _) (hDiag _)) (hDiag _)) (hDiag _)
      _ = _ := by
        rw [← mul_add, add_assoc, ← mul_add, hSquare, hSquareI]
        ring
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (mul_nonneg zero_le_two hr)
  intro v hv
  by_cases hz : D v = 0
  · rw [hz, norm_zero]
    exact mul_nonneg zero_le_two hr
  let u := normalize (D v)
  have hu : ‖u‖ = 1 := norm_normalize hz
  have hUnit : ⟪u, u⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hu]
  have he : (‖D v‖ : ℂ) • u = D v := by
    rw [Complex.coe_smul, norm_smul_normalize]
  calc
    ‖D v‖ = ‖⟪u, (‖D v‖ : ℂ) • u⟫_ℂ‖ := by
      rw [inner_smul_right, hUnit, mul_one, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    _ = ‖⟪u, D v⟫_ℂ‖ := by rw [he]
    _ ≤ _ := hPair u v hu hv

private theorem stationKernelChannel_idleError {ι : Type} [Countable ι] {H K : Hilbert}
    (P Q : Channel H K) {δ : ℝ} (h : completeError P Q Set.univ ≤ δ)
    (T : Op (joint K ι)) {C : ℝ} (hC : 0 ≤ C) (hT : ‖T‖ ≤ C) :
    ‖(extendOp ι P.toOperation).pull T - (extendOp ι Q.toOperation).pull T‖ ≤ (2*δ)*C := by
  have hδ := (completeError_nonneg P Q Set.univ).trans h
  by_cases hZero : C = 0
  · have hTZero : T = 0 := norm_le_zero_iff.mp (hT.trans_eq hZero)
    simp [hTZero, hZero]
  let D := (extendOp ι P.toOperation).pull T - (extendOp ι Q.toOperation).pull T
  have hUnit (w : Idle H ι) (hw : ‖w‖ = 1) : ‖(Density.pure w hw).read D‖ ≤ δ * C := by
    let ρ : Density (Idle H ι) := Density.pure w hw
    obtain ⟨τ, hτ⟩ := marginalExists ρ
    obtain ⟨σ, hσ, hReadσ⟩ := extendedState P ρ
    obtain ⟨ν, hν, hReadν⟩ := extendedState Q ρ
    have hσν : predual σ ν ≤ δ := (le_completeError (Set.mem_univ τ) hτ hσ hν).trans h
    have hRead : ‖σ.read T - ν.read T‖ ≤ δ * C := by
      rw [mul_comm]
      exact (predualBound σ ν (hC.lt_of_ne' hZero) hT).trans
        (mul_le_mul_of_nonneg_left hσν hC)
    rw [hReadσ T, hReadν T, pureRead (H := joint H ι), pureRead (H := joint H ι)] at hRead
    change ‖⟪w, (extendOp ι P.toOperation).pull T w⟫_ℂ -
      ⟪w, (extendOp ι Q.toOperation).pull T w⟫_ℂ‖ ≤ δ*C at hRead
    simp only [pureRead (H := joint H ι), D, sub_apply, inner_sub_right]
    exact hRead
  change ‖D‖ ≤ (2*δ)*C
  rw [mul_assoc]
  apply stationKernelChannel_opNorm D (mul_nonneg hδ hC)
  intro w
  by_cases hw : w = 0
  · simp [hw]
  rw [normalizedEntry (H := joint H ι) w hw, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hUnit (normalize w) (norm_normalize hw)) (sq_nonneg _)

private theorem stationKernelChannel_pair {H : Hilbert} (D : Op H) {C : ℝ}
    (hD : ‖D‖ ≤ C) (u v : H.E) : ‖⟪u, D v⟫_ℂ‖ ≤ C * ‖u‖ * ‖v‖ := by
  calc
    _ ≤ ‖u‖ * ‖D v‖ := norm_inner_le_norm (𝕜 := ℂ) u (D v)
    _ ≤ ‖u‖ * (‖D‖ * ‖v‖) := mul_le_mul_of_nonneg_left (D.le_opNorm v) (norm_nonneg u)
    _ = ‖D‖ * ‖u‖ * ‖v‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hD (norm_nonneg u)) (norm_nonneg v)

variable {α β : Type} [Fintype α] [Fintype β] {K : Hilbert}

/-- Pulling a finite matrix through a channel preserves the amplified norm bound. -/
theorem stationKernelChannel (Φ : Channel (Register α) K) (b : β → K.E)
    (hb : Orthonormal ℂ b) :
    StationKernelBound (fun a d y z => ⟪ket a, Φ.pull (outer (b y) (b z)) (ket d)⟫_ℂ) 1 := @(by
  intro ι _ X C hC hX u v
  let T := stationKernelChannelTest b X
  let D := (extendOp ι Φ.toOperation).pull T
  have hT : ‖T‖ ≤ C := stationKernelChannelTest_norm b hb X hC hX
  have hD : ‖D‖ ≤ C := (pullNorm (extendOp ι Φ.toOperation) T).trans hT
  have hBound := stationKernelChannel_pair D hD (stationKernelChannelVector u) (stationKernelChannelVector v)
  change ‖⟪stationKernelChannelVector u,
    (extendOp ι Φ.toOperation).pull (stationKernelChannelTest b X) (stationKernelChannelVector v)⟫_ℂ‖
      ≤ _ at hBound
  rw [stationKernelChannelTest_pullEntry Φ.toOperation b X u v] at hBound
  simpa only [stationKernelChannelVector_norm, one_mul] using hBound)

/-- Complete error controls the difference of the two amplified kernels. -/
theorem stationKernelError (Φ Ψ : Channel (Register α) K) {δ : ℝ} (h : ErrorLE Φ.pull Ψ.pull δ)
    (b : β → K.E) (hb : Orthonormal ℂ b) :
    StationKernelBound (fun a d y z => ⟪ket a, Φ.pull (outer (b y) (b z)) (ket d)⟫_ℂ -
      ⟪ket a, Ψ.pull (outer (b y) (b z)) (ket d)⟫_ℂ) (2*δ) := @(by
  intro ι _ X C hC hX u v
  obtain ⟨P, Q, hPQ, hδ⟩ := h
  let T := stationKernelChannelTest b X
  let D := (extendOp ι P.toOperation).pull T - (extendOp ι Q.toOperation).pull T
  have hT : ‖T‖ ≤ C := stationKernelChannelTest_norm b hb X hC hX
  have hD : ‖D‖ ≤ (2*δ)*C := stationKernelChannel_idleError P Q hδ T hC hT
  have hBound := stationKernelChannel_pair D hD (stationKernelChannelVector u) (stationKernelChannelVector v)
  have hΦ (A : Op K) : Φ.pull A = P.pull A := (hPQ A).1
  have hΨ (A : Op K) : Ψ.pull A = Q.pull A := (hPQ A).2
  change ‖⟪stationKernelChannelVector u,
    ((extendOp ι P.toOperation).pull (stationKernelChannelTest b X) -
      (extendOp ι Q.toOperation).pull (stationKernelChannelTest b X)) (stationKernelChannelVector v)⟫_ℂ‖
      ≤ _ at hBound
  rw [sub_apply, inner_sub_right, stationKernelChannelTest_pullEntry P.toOperation b X u v,
    stationKernelChannelTest_pullEntry Q.toOperation b X u v] at hBound
  simpa only [← Finset.sum_sub_distrib, ← sub_mul, ← mul_sub, stationKernelChannelVector_norm, hΦ, hΨ]
    using hBound)

end QG.Scalar.Measurements.Stations
