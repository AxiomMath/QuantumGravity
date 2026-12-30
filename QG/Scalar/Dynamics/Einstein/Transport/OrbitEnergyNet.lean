import QG.Scalar.Dynamics.Einstein.Transport.OrbitEntryLabels
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitShearZero
import QG.Scalar.Dynamics.Einstein.Rotations.RotationDirections

/-! Total boundedness transfers from physical amplitudes to energy amplitudes. -/

noncomputable section

open Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Radiation
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_order normAmp_sub_le_add)
open QG.Scalar.Laboratory (newton_energy_label)
open private orbit_moment_bounds from QG.Scalar.Dynamics.Einstein.Transport.OrbitEntryLabels
open private orbit_energy_sq_le from QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitShearZero
open private amplitude_dist from QG.Scalar.Dynamics.Einstein.Rotations.RotationDirections

set_option autoImplicit false

/-- The uniform first label moment of a unit broad entry provides a common
modulus for its energy conversion in the Lebesgue amplitude norm. -/
theorem orbit_energy_net {c : Constants} {L : ℕ → ℝ} {x : ℕ → Amp}
    (hx : BroadEntry c L (fun _ => 1) x)
    (h : TotallyBounded (range fun n => ampLp (x n))) :
    TotallyBounded (range fun n => ampLp (toEnergy c (x n))) := by
  have hInput := orbit_bounded_input hx
  obtain ⟨D, hD, hMoment⟩ := orbit_moment_bounds hInput 1
  have hEnergy (n : ℕ) : Amplitude (toEnergy c (x n)) :=
    (amplitude_norm_of_order (newton_energy_label c 0 (hInput.valid n) (hInput.weighted n 1)).1).1
  let C := c.hbar * (D + D)
  have hC : 0 ≤ C := mul_nonneg c.quantum.le (add_nonneg hD hD)
  have hSquare (n m : ℕ) :
      dist (ampLp (toEnergy c (x n))) (ampLp (toEnergy c (x m))) ^ 2 ≤
        dist (ampLp (x n)) (ampLp (x m)) * C := by
    have hSub : toEnergy c (x n - x m) = toEnergy c (x n) - toEnergy c (x m) := by
      funext k
      simp only [toEnergy, weightedAmp, Pi.sub_apply, smul_sub]
    have hWeight : weightAmp (labelWeight 1) (x n - x m) =
        weightAmp (labelWeight 1) (x n) - weightAmp (labelWeight 1) (x m) := by
      funext k
      simp only [weightAmp, Pi.sub_apply, smul_sub]
    have hWeighted : Amplitude (weightAmp (labelWeight 1) (x n - x m)) := by
      rw [hWeight]
      exact amplitude_sub (hInput.weighted n 1) (hInput.weighted m 1)
    have hDifference : normAmp (weightAmp (labelWeight 1) (x n - x m)) ≤ D + D := by
      rw [hWeight]
      exact (normAmp_sub_le_add (hInput.weighted n 1) (hInput.weighted m 1)).trans
        (add_le_add (hMoment n) (hMoment m))
    rw [amplitude_dist (hEnergy n) (hEnergy m), amplitude_dist (hInput.valid n) (hInput.valid m),
      ← hSub]
    exact (orbit_energy_sq_le (amplitude_sub (hInput.valid n) (hInput.valid m)) hWeighted).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDifference c.quantum.le)
        (Real.sqrt_nonneg _))
  refine Metric.totallyBounded_iff.mpr fun ε hε => ?_
  let δ := ε ^ 2 / (C + 1)
  have hDenom : 0 < C + 1 := add_pos_of_nonneg_of_pos hC zero_lt_one
  obtain ⟨J, hSubset, hFinite, hCover⟩ :=
    Metric.finite_approx_of_totallyBounded h δ (div_pos (pow_pos hε 2) hDenom)
  let : Finite J := hFinite
  choose j hj using fun z : J => hSubset z.property
  change ∀ z : J, ampLp (x (j z)) = z.val at hj
  let a (z : J) := ampLp (toEnergy c (x (j z)))
  refine ⟨range a, finite_range a, ?_⟩
  rintro _ ⟨n, rfl⟩
  obtain ⟨p, hp, hBall⟩ := mem_iUnion₂.mp (hCover (mem_range_self n))
  let z : J := ⟨p, hp⟩
  refine mem_iUnion₂.mpr ⟨a z, mem_range_self z, Metric.mem_ball.mpr ?_⟩
  have hNear : dist (ampLp (x n)) (ampLp (x (j z))) < δ := by
    rw [hj z]
    exact Metric.mem_ball.mp hBall
  apply (sq_lt_sq₀ dist_nonneg hε.le).mp
  calc
    _ ≤ dist (ampLp (x n)) (ampLp (x (j z))) * C := hSquare n (j z)
    _ ≤ dist (ampLp (x n)) (ampLp (x (j z))) * (C + 1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) dist_nonneg
    _ < δ * (C + 1) := mul_lt_mul_of_pos_right hNear hDenom
    _ = ε ^ 2 := div_mul_cancel₀ _ hDenom.ne'

end QG.Scalar.Dynamics.Einstein
