import QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestColumnShape
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryCoeff
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedCoeff

/-! The scalar-first crossing shape chart carries the exact zero-spectator Wick measure. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical.LogMass

open private restShape_fibre_preserving from QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestColumnShape

/-- The incident two-body angle and outgoing unit-rest occupation shape
supply the pair of shells in the zero-spectator Wick term. -/
def fixedTotalMixedRestShapeChart (n : ℕ) (z : Angle × RestShapes n) : SpectatorShells 0 n 0 :=
  (boostedRestPair (1,0) z.1, z.2.val)

theorem measurePreserving_fixedTotalMixedRestShapeChart (n : ℕ) :
    MeasurePreserving (fixedTotalMixedRestShapeChart n) (phaseTwo.prod (restShapeVolume n))
      (fixedTotalSpectatorMeasure 0 n 0 (1,0)) := by
  have hm : Measurable (Function.uncurry boostedRestPair) := measurable_boostedRestPair
  have hp : MeasurePreserving (boostedRestPair (1,0)) phaseTwo (occupationFibreMeasure 0 (1,0)) := by
    refine ⟨hm.of_uncurry_left, ?_⟩
    simp [occupationFibreMeasure, unitOccupationTotal_future]
  exact hp.prod (restShape_fibre_preserving n)

/-- The exact transformed ordinary coefficient, including both transport
matrices, is continuous in the total almost everywhere on the crossing chart. -/
theorem ae_continuousAt_fixedTotalMixedOrdinaryShapeCoeff (A : CollisionData) (c : Constants)
    (n : ℕ) (i l : Spins 2) (j r : Spins (2+n)) :
    ∀ᵐ z ∂(phaseTwo.prod (restShapeVolume n)), ∀ P ∈ futureCone,
      ContinuousAt (fun Q => fixedTotalOrdinaryCoeff A c univ 0 n 0 i j
        (fun k => Fin.elim0 k) l r Q (fixedTotalMixedRestShapeChart n z)) P :=
  (measurePreserving_fixedTotalMixedRestShapeChart n).quasiMeasurePreserving.ae
    (ae_continuousAt_fixedTotalOrdinaryCoeff A c univ 0 n 0 i j (fun k => Fin.elim0 k) l r)

/-- The exact transformed added-mark slot has the same chart and the
same almost-everywhere continuity, including its two transport matrices. -/
theorem ae_continuousAt_fixedTotalMixedAddedShapeCoeff (A : CollisionData) (c : Constants)
    (a : Fin 3) (i l : Spins 2) (j r : Spins 3) :
    ∀ᵐ z ∂(phaseTwo.prod (restShapeVolume 1)), ∀ P ∈ futureCone,
      ContinuousAt (fun Q => fixedTotalMarkedCoeff (fun pq => addedMarkSlot A c pq.1 pq.2 a i j)
        0 i j (fun k => Fin.elim0 k) l r Q (fixedTotalMixedRestShapeChart 1 z)) P :=
  (measurePreserving_fixedTotalMixedRestShapeChart 1).quasiMeasurePreserving.ae
    (ae_continuousAt_fixedTotalAddedMarkCoeff A c a 0 i j (fun k => Fin.elim0 k) l r)

set_option maxHeartbeats 800000 in
/-- The full spin-transported ordinary zero-spectator coefficient retains
the same mass power as the scalar-first entry. Each spin coefficient is a
contraction on the nonzero legs of the exact rest shape measure. -/
theorem exists_fixedTotalMixedOrdinaryShapeCoeff_bound (n : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ (A : CollisionData) (c : Constants)
      (i l : Spins 2) (j r : Spins (2+n)),
      ∀ᵐ z ∂(phaseTwo.prod (restShapeVolume n)), ∀ P ∈ futureCone,
        let x := c.vertex * invariantMass P
        ‖fixedTotalOrdinaryCoeff A c univ 0 n 0 i j (fun k => Fin.elim0 k) l r P
          (fixedTotalMixedRestShapeChart n z)‖ ≤
          K * x^(n+2) * (max 1 (1 + Real.log (1/x)))^((n+2)*(n+4)) := by
  obtain ⟨K, hK, hBound⟩ := exists_norm_ordinaryBlock_bound 2 (2+n) (by decide) (by omega)
  refine ⟨K, hK, fun A c i l j r => ?_⟩
  refine (measurePreserving_fixedTotalMixedRestShapeChart n).quasiMeasurePreserving.ae (show
    ∀ᵐ z ∂fixedTotalSpectatorMeasure 0 n 0 (1,0), ∀ P ∈ futureCone,
      let x := c.vertex * invariantMass P
      ‖fixedTotalOrdinaryCoeff A c univ 0 n 0 i j (fun k => Fin.elim0 k) l r P z‖ ≤
        K * x^(n+2) * (max 1 (1 + Real.log (1/x)))^((n+2)*(n+4)) from ?_)
  filter_upwards [ae_fixedTotalSpectatorMeasure_total 0 n 0 (1,0),
    (fixedTotalSpectatorMeasure_fst_quasi 0 n 0 (1,0)).ae
      (ae_occupationFibreMeasure_legs_ne_zero 0 (1,0)),
    (fixedTotalSpectatorMeasure_snd_quasi 0 n 0 (1,0)).ae
      (ae_occupationFibreMeasure_legs_ne_zero n (1,0))] with z hTotal hIn hOut
  intro P hP x
  let m := invariantMass P
  have hm : 0 < m := invariantMass_pos_of_future P hP
  have hx : 0 ≤ x := mul_nonneg (vertex_pos c).le hm.le
  let p := shellAt z.1 m P
  let q := shellAt z.2 m P
  have hp : total p = P := total_shellAt z.1 hTotal.1 P hP
  have hq : total q = P := total_shellAt z.2 hTotal.2 P hP
  by_cases hn : 5 ≤ 2+(2+n)
  · have hB := hBound A c p q i j (hp.trans hq.symm)
    dsimp only at hB
    rw [hp, show 2+(2+n)-2 = n+2 by omega, show 2+(2+n) = n+4 by omega] at hB
    unfold fixedTotalOrdinaryCoeff
    simp only [zero_add, higherOrdinaryBlock, hn, mem_univ, and_self, ite_true, norm_mul,
      Complex.norm_conj, Complex.norm_real]
    have hmNorm : ‖invariantMass P ^ n‖ = m ^ n := Real.norm_of_nonneg (pow_nonneg hm.le n)
    rw [hmNorm]
    change m^n * ‖fixedTotalSpinCoeff P z.2 r _‖ * ‖ordinaryBlock A c p q i j‖ *
      ‖fixedTotalSpinCoeff P z.1 l _‖ ≤ _
    calc
      _ ≤ (m^n * 1 * ‖ordinaryBlock A c p q i j‖) * 1 := by
        gcongr
        · exact norm_fixedTotalSpinCoeff_le_one hP hOut _ _
        · exact norm_fixedTotalSpinCoeff_le_one hP hIn _ _
      _ ≤ m^n * (K * c.vertex^(n+2) * m^2 *
          (max 1 (1 + Real.log (1/x)))^((n+2)*(n+4))) := by
        rw [mul_one, mul_one]
        exact mul_le_mul_of_nonneg_left hB (pow_nonneg hm.le _)
      _ = _ := by dsimp only [x, m]; rw [mul_pow, pow_add (invariantMass P)]; ring
  · have hz : fixedTotalOrdinaryCoeff A c univ 0 n 0 i j (fun k => Fin.elim0 k) l r P z = 0 := by
      simp [fixedTotalOrdinaryCoeff, higherOrdinaryBlock, hn]
    rw [hz, norm_zero]
    exact mul_nonneg (mul_nonneg hK (pow_nonneg hx _))
      (pow_nonneg ((zero_le_one : (0 : ℝ) ≤ 1).trans (le_max_left _ _)) _)

end QG.Scalar.Scattering
