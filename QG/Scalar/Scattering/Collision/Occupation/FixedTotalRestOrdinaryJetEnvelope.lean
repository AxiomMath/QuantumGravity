import QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryLogJet
import QG.Scalar.Scattering.Collision.Generators.OrdinaryScaleAnchor
import QG.Scalar.Scattering.Collision.Generators.OrdinaryDerivativeEnvelope

/-! A compensated ordinary derivative budget in the physical rest chart. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

open private spectatorActiveEnergy_le activeEnergyProduct_lab_le
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryCoeff

/-- A bound for the compensated active kernel at the base mass gives the
rest-chart bound for its exact logarithmic jet on the original
shared-spectator measure. No counting factor in the unchanged legs
enters this pointwise estimate. -/
theorem ae_fixedTotalRestOrdinaryJet_bound (A : CollisionData) (c : Constants)
    (S : Set ℕ) (a b n order : ℕ) (i : Spins (2+a)) (j : Spins (2+b)) (k : Spins n)
    (l : Spins (2+(a+n))) (r : Spins (2+(b+n))) (anchor : ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hR : A.R (2+a+(2+b)) ≤ Real.exp (-2))
    (hpoint : ∀ (p : Shell (2+a)) (q : Shell (2+b)),
      total p = total q → (total p).1 ≤ Real.exp anchor →
      ∀ t ∈ Icc (-1 : ℝ) 1,
        ‖energyNormalizedOrdinaryDerivative A c (2+a+(2+b)) order t p q i j‖ *
          invariantMass (total p)^(a+b) ≤ B) :
    ∀ᵐ z ∂fixedTotalSpectatorMeasure a b n (1,0), ∀ x : ℝ,
      logMassOfLogCollision c x - anchor ∈ Icc (-1 : ℝ) 1 →
      ‖iteratedDeriv order (fun x => fixedTotalOrdinaryCoeff A c S a b n i j k l r
        (Real.exp (logMassOfLogCollision c x),0) z) x‖ ≤
        fixedTotalOrdinaryEnvelope a b
          (B * Real.sqrt ((Real.exp anchor)^(2+a)) * Real.sqrt ((Real.exp anchor)^(2+b)))
          (spectatorActiveShell a n z.1, spectatorActiveShell b n z.2) := by
  filter_upwards [ae_fixedTotalSpectatorMeasure_active_future a b n (1,0),
    ae_fixedTotalSpectatorMeasure_active_total a b n (1,0),
    ae_fixedTotalSpectatorMeasure_total a b n (1,0),
    (fixedTotalSpectatorMeasure_fst_quasi a b n (1,0)).ae
      (ae_occupationFibreMeasure_legs_ne_zero (a+n) (1,0)),
    (fixedTotalSpectatorMeasure_snd_quasi a b n (1,0)).ae
      (ae_occupationFibreMeasure_legs_ne_zero (b+n) (1,0))] with z hzF hzEqual hzT hzl hzr
  intro x hx
  rw [iteratedDeriv_fixedTotalOrdinaryCoeff_logCollision]
  let p := spectatorActiveShell a n z.1
  let q := spectatorActiveShell b n z.2
  let m := Real.exp anchor
  let e := logMassOfLogCollision c x-anchor
  have hm : 0 < m := Real.exp_pos _
  let u : Shell (2+a) := m • p
  let v : Shell (2+b) := m • q
  let d := 2+a+(2+b)
  have ht : total u = total v := by
    dsimp only [u, v]
    rw [total_smul _ hm.le, total_smul _ hm.le, show total p = total q from hzEqual]
  have hu : (total u).1 ≤ m := by
    have hp := spectatorActiveEnergy_le a n z.1
    rw [hzT.1] at hp
    exact (show (total u).1 = m*(total p).1 by dsimp only [u]; rw [total_smul _ hm.le]; rfl).trans_le
      ((mul_le_mul_of_nonneg_left hp hm.le).trans_eq (mul_one _))
  have hv : (total v).1 ≤ m := ht ▸ hu
  have hEm : 0 < invariantMass (total p)^(a+b) :=
    pow_pos (invariantMass_pos_of_future _ hzF) _
  have hjet := hpoint u v ht hu e hx
  rw [show invariantMass (total u) = m * invariantMass (total p) by
    dsimp only [u]
    rw [total_smul _ hm.le,invariantMass_smul _ hm.le], mul_pow] at hjet
  let K := ‖energyNormalizedOrdinaryDerivative A c d order e u v i j‖
  have hK : m^(a+b) * K ≤ B / invariantMass (total p)^(a+b) := by
    apply (le_div_iff₀ hEm).mpr
    simpa only [K, mul_left_comm, mul_assoc, mul_comm] using hjet
  have hhalf : (1/2 : ℝ)^order ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hexp : Real.exp (((d : ℝ)-4)*anchor) = m^(a+b) := by
    dsimp only [m]
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp only [d]
    push_cast
    ring
  change ‖(if 5 ≤ d ∧ d ∈ S then _ else 0 : ℂ)‖ ≤ _
  split_ifs
  · rw [ordinaryScaleDerivative_eq_relative A c d order _ _ (by omega) (by omega) _ anchor,
      hexp]
    change ‖((1/2 : ℝ)^order) • (_ * (((m^(a+b) : ℝ) : ℂ) *
      ordinaryScaleDerivative c A d order e (2+a) (2+b) u v i j) * _)‖ ≤ _
    rw [ordinaryScaleDerivative_eq_normalized_mul A c (by omega) (by omega) d order u v i j ht hR hx]
    simp only [norm_smul,norm_mul,Real.norm_eq_abs,Complex.norm_conj,Complex.norm_real,
      abs_of_nonneg (by positivity : 0 ≤ (1/2 : ℝ)^order),abs_of_nonneg (pow_nonneg hm.le _),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ ≤ 1 * (1 * (m^(a+b) * (K * (Real.sqrt (m^(2+a)) * Real.sqrt (m^(2+b))))) * 1) := by
        gcongr
        · exact norm_fixedTotalSpinCoeff_le_one unitOccupationTotal_future hzr _ _
        · exact activeEnergyProduct_lab_le u hu
        · exact activeEnergyProduct_lab_le v hv
        · exact norm_fixedTotalSpinCoeff_le_one unitOccupationTotal_future hzl _ _
      _ = (m^(a+b)*K) * (Real.sqrt (m^(2+a)) * Real.sqrt (m^(2+b))) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hK (by positivity)).trans_eq (by
        unfold fixedTotalOrdinaryEnvelope
        ring)
  · rw [norm_zero]
    exact div_nonneg (by positivity) hEm.le

end QG.Scalar.Scattering
