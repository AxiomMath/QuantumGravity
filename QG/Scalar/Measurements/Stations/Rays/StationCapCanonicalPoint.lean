import QG.Scalar.Measurements.Stations.Cells.StationColumnResidual
import QG.Scalar.Measurements.NullFaces.Flux.FaceEquatorialMasterGreen

/-! Comparison of the wave density with the density using the canonical momentum. -/

noncomputable section

open Matrix QG.Scalar.Laboratory
open scoped Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private column_mulVec_sq from QG.Scalar.Measurements.Stations.Cells.StationColumnResidual

theorem stationCapCanonicalPoint {N M : ℝ} (hN : 1 ≤ N) (hM : 1 ≤ M) :
    ∃ K ≥ (1:ℝ), ∀ {ι : Type} [Fintype ι] {a x k : ℝ},
    1 ≤ a → 0 < x → x ≤ N → N⁻¹ ≤ k → k ≤ N →
    ∀ (A : Matrix ι ι ℝ) (Y Yt Yx : ι → ℝ), ‖A‖ ≤ M →
    let W := 1 + a*k/x^2
    let P := facePolarMomentum A Y Yt
    let E := ∑ i, ((Yt i)^2 + (Yx i)^2 + W * (Y i)^2)
    let F := ∑ i, ((P i)^2 + ((Yx i)^2 + a*(Y i / x)^2))
    E ≤ K * F ∧ F ≤ K * E := by
  let K := max 2 (2*M^2*N^2 + (N^2+N))
  have hK₂ : 2 ≤ K := le_max_left _ _
  have hKmass : 2*M^2*N^2 + (N^2+N) ≤ K := le_max_right _ _
  refine ⟨(K : ℝ), (by norm_num : (1:ℝ) ≤ 2).trans hK₂, ?_⟩
  intro ι _ a x k ha hx hxN hkLow hkHigh A Y Yt Yx hA W P E F
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hk : 0 ≤ k := (inv_nonneg.mpr hNpos.le).trans hkLow
  let Q := a / x^2
  have hQ₀ : 0 ≤ Q := div_nonneg (zero_le_one.trans ha) (sq_nonneg _)
  have hQ : 1 ≤ N^2 * Q := calc
    1 ≤ a * N^2 / x^2 := (le_div_iff₀ (sq_pos_of_pos hx)).2 (by
      rw [one_mul]
      exact (pow_le_pow_left₀ hx.le hxN 2).trans (le_mul_of_one_le_left (sq_nonneg _) ha))
    _ = N^2 * Q := by dsimp only [Q]; ring
  have hW : W = 1 + k*Q := by dsimp only [W, Q]; ring
  have hW₁ : 1 ≤ W := by
    rw [hW]
    exact le_add_of_nonneg_right (mul_nonneg hk hQ₀)
  have hW₀ := zero_le_one.trans hW₁
  have hUpper : W ≤ (N^2+N)*Q := by
    rw [hW, add_mul]
    exact add_le_add hQ (mul_le_mul_of_nonneg_right hkHigh hQ₀)
  have hNk : 1 ≤ N*k := by
    simpa only [mul_inv_cancel₀ hNpos.ne'] using mul_le_mul_of_nonneg_left hkLow hNpos.le
  have hLower : Q ≤ (N^2+N)*W := calc
    Q ≤ (N*k)*Q := le_mul_of_one_le_left hQ₀ hNk
    _ = N*(k*Q) := mul_assoc _ _ _
    _ ≤ N*W := mul_le_mul_of_nonneg_left (by rw [hW]; exact le_add_of_nonneg_left zero_le_one)
      hNpos.le
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) hW₀
  let T := ∑ i, (Yt i)^2
  let R := ∑ i, (Yx i)^2
  let S := ∑ i, (Y i)^2
  let U := ∑ i, (P i)^2
  let Z := ∑ i, ((A *ᵥ Y) i)^2
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hR : 0 ≤ R := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hT : 0 ≤ T := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hU : 0 ≤ U := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hE : E = T + R + W*S := by
    simp only [E, T, R, S, Finset.sum_add_distrib, Finset.mul_sum]
  have hF : F = U + R + Q*S := by
    have hMass (i : ι) : a*(Y i / x)^2 = Q*(Y i)^2 := by
      rw [div_pow]
      dsimp only [Q]
      ring
    simp only [F, U, R, S, hMass, Finset.sum_add_distrib, Finset.mul_sum, add_assoc]
  have hConnection {w : ℝ} (hw : 1 ≤ N^2*w) : Z ≤ M^2*N^2*(w*S) := calc
    Z ≤ ‖A‖^2*S := column_mulVec_sq A Y
    _ ≤ M^2*S := mul_le_mul_of_nonneg_right
      ((sq_le_sq₀ (norm_nonneg _) (zero_le_one.trans hM)).mpr hA) hS
    _ ≤ M^2*((N^2*w)*S) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hS hw) (sq_nonneg _)
    _ = _ := by ring
  have hTimeBound : T ≤ 2*(U+Z) := by
    simp only [T, U, Z, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      simp only [P, facePolarMomentum, Pi.sub_apply]
      nlinarith only [sq_nonneg (Yt i - 2*(A *ᵥ Y) i)]
  have hMomentumBound : U ≤ 2*(T+Z) := by
    simp only [U, T, Z, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      simp only [P, facePolarMomentum, Pi.sub_apply]
      nlinarith only [sq_nonneg (Yt i + (A *ᵥ Y) i)]
  have hCompare {D D' V V' : ℝ} (hD : D ≤ 2*(D'+Z))
      (hZ : Z ≤ M^2*N^2*V') (hV : V ≤ (N^2+N)*V')
      (hD' : 0 ≤ D') (hV' : 0 ≤ V') : D + R + V ≤ K*(D'+R+V') := calc
    _ ≤ 2*D' + R + (2*M^2*N^2 + (N^2+N))*V' := by nlinarith only [hD, hZ, hV]
    _ ≤ _ := by
      rw [mul_add, mul_add]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hK₂ hD')
        (le_mul_of_one_le_left hR ((by norm_num : (1:ℝ) ≤ 2).trans hK₂)))
        (mul_le_mul_of_nonneg_right hKmass hV')
  rw [hE, hF]
  exact ⟨hCompare hTimeBound (hConnection hQ)
      (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hUpper hS) hU (mul_nonneg hQ₀ hS),
    hCompare hMomentumBound (hConnection (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hN) hW₁))
      (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hLower hS) hT (mul_nonneg hW₀ hS)⟩

end QG.Scalar.Measurements.Stations
