import QG.Scalar.Measurements.Stations.Writing.StationWriterResolvent

/-! Stability of the writer output under errors in the two column equations. -/

noncomputable section

open QG.ScalarModel
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {H K : Hilbert}

theorem stationWriterInv_stability (A : Between H K) (x o : H.E) (y : K.E) :
    ‖(2 : ℝ) • A (stationWriterInv A o) - (2 : ℝ) • y‖ ≤
      2 * (‖A x - y‖ + ‖x + A.adjoint y - o‖) := by
  let x' := stationWriterInv A o
  let u := x' - x
  let v := A x' - y
  have hresolved : x' + A.adjoint (A x') = o :=
    congrArg (fun M : Op H => M o) (mul_stationWriterInv A)
  have hfirst : v - A u = A x - y := by
    change A x' - y - A (x' - x) = A x - y
    rw [map_sub]
    abel
  have hsecond : u + A.adjoint v = -(x + A.adjoint y - o) := by
    change x' - x + A.adjoint (A x' - y) = _
    rw [map_sub]
    calc
      _ = (x' + A.adjoint (A x')) - x - A.adjoint y := by abel
      _ = _ := by rw [hresolved]; abel
  have hcross : (⟪v, A u⟫_ℂ).re = (⟪u, A.adjoint v⟫_ℂ).re :=
    (inner_re_symm (𝕜 := ℂ) v (A u)).trans (congrArg Complex.re (A.adjoint_inner_right u v)).symm
  have hsq : ‖v‖ ^ 2 ≤ ‖A x - y‖ ^ 2 + ‖x + A.adjoint y - o‖ ^ 2 := by
    have h₁ := norm_sub_sq (𝕜 := ℂ) v (A u)
    have h₂ := norm_add_sq (𝕜 := ℂ) u (A.adjoint v)
    change ‖v - A u‖ ^ 2 = ‖v‖ ^ 2 - 2 * (⟪v, A u⟫_ℂ).re + ‖A u‖ ^ 2 at h₁
    change ‖u + A.adjoint v‖ ^ 2 =
      ‖u‖ ^ 2 + 2 * (⟪u, A.adjoint v⟫_ℂ).re + ‖A.adjoint v‖ ^ 2 at h₂
    rw [hfirst, hcross] at h₁
    rw [hsecond, norm_neg] at h₂
    linarith [sq_nonneg ‖u‖, sq_nonneg ‖A u‖, sq_nonneg ‖A.adjoint v‖]
  have hv : ‖v‖ ≤ ‖A x - y‖ + ‖x + A.adjoint y - o‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    nlinarith [mul_nonneg (norm_nonneg (A x - y)) (norm_nonneg (x + A.adjoint y - o))]
  change ‖(2 : ℝ) • A x' - (2 : ℝ) • y‖ ≤ _
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  exact mul_le_mul_of_nonneg_left hv (by norm_num)

theorem stationWriterInv_exists_approx_at (A : Between H K) (x o : H.E) (y : K.E)
    (S : StarSubalgebra ℂ (Op H)) (hA : A.adjoint.comp A ∈ S) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R ∈ S, ‖A.comp R‖ ≤ 1 ∧
      ‖A (R o) - (2 : ℝ) • y‖ < δ + 2 * (‖A x - y‖ + ‖x + A.adjoint y - o‖) := by
  have ho : 0 < 1 + ‖o‖ := by positivity
  obtain ⟨R, hR, hnorm, happ⟩ :=
    stationWriterInv_exists_approx A S hA (div_pos hδ ho)
  let D : Between H K := A.comp R - (2 : ℝ) • A.comp (stationWriterInv A)
  have herr : ‖A (R o) - (2 : ℝ) • A (stationWriterInv A o)‖ < δ := by
    change ‖D o‖ < δ
    change ‖D‖ < δ / (1 + ‖o‖) at happ
    calc
      _ ≤ ‖D‖ * ‖o‖ := D.le_opNorm o
      _ ≤ ‖D‖ * (1 + ‖o‖) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ < δ := (lt_div_iff₀ ho).mp happ
  refine ⟨R, hR, hnorm, ?_⟩
  exact (norm_sub_le_norm_sub_add_norm_sub _ ((2 : ℝ) • A (stationWriterInv A o)) _).trans_lt
    (add_lt_add_of_lt_of_le herr (stationWriterInv_stability A x o y))

end QG.Scalar.Measurements.Stations
