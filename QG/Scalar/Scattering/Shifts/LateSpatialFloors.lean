import QG.Scalar.Scattering.Shifts.HardShiftChartInverse
import QG.Scalar.Scattering.Shifts.HardShiftTransport
import QG.Scalar.Scattering.Shifts.HardShiftReverseSpinBound

/-! Lower bounds for the masses, rest momenta and null-screen
denominators of the two-boost hard-shift chart. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private reverseMass_ge_gap from QG.Scalar.Scattering.Shifts.HardShiftReverseSpinBound
open private invariantMass_reverse from QG.Scalar.Scattering.PhaseSpace.PairBoostScreen

private theorem lateSpatial_mass_le_time {P : Four} (hP : P ∈ futureCone) :
    invariantMass P ≤ P.1 := by
  apply (sq_le_sq₀ (invariantMass_pos_of_future P hP).le ((norm_nonneg _).trans (show ‖P.2‖ < P.1 from hP).le)).mp
  rw [invariantMass_sq_of_future P hP]
  exact sub_le_self _ (sq_nonneg _)

private theorem lateSpatial_boost_null_lower {P : Four} (hP : P ∈ futureCone) (u : Space3) :
    (P.1 - ‖P.2‖) * ‖u‖ ≤ invariantMass P * (boostTo P (nullVec u)).1 := by
  change _ ≤ invariantMass P * ((P.1 * ‖u‖ + ⟪P.2,u⟫_ℝ) / invariantMass P)
  rw [mul_div_cancel₀ _ (invariantMass_pos_of_future P hP).ne']
  linarith only [(abs_le.mp (abs_real_inner_le_norm P.2 u)).1]

private theorem lateSpatial_rest_null_lower {P : Four} (hP : P ∈ futureCone) (u : Space3) :
    (P.1 - ‖P.2‖) * ‖u‖ ≤ invariantMass P * ‖(rest P (nullVec u)).2‖ := by
  have hPr : (P.1, -P.2) ∈ futureCone := by
    change ‖-P.2‖ < P.1
    rw [norm_neg]
    exact hP
  have h := lateSpatial_boost_null_lower hPr u
  rw [boostTo_null_energy (P.1, -P.2) hPr, invariantMass_reverse] at h
  simpa only [norm_neg, rest] using h

private theorem lateSpatial_pair_boost {P : Four} (hP : P ∈ futureCone)
    (n : Angle) (j : Fin 2) :
    boostTo P (restLeg P n.val j) = nullVec (boostedRestPair P n j) := by
  rw [hardShiftRestLeg_eq_nullVec P hP]
  exact Prod.ext (boostTo_null_energy P hP _) rfl

private theorem lateSpatial_restLeg_norm {P : Four} (hP : P ∈ futureCone)
    (n : Angle) (j : Fin 2) :
    ‖(restLeg P n.val j).2‖ = invariantMass P / 2 :=
  (congrArg Prod.fst (hardShiftRestLeg_eq_nullVec P hP n j)).symm

theorem late_spatial_floors {D ρ : ℝ} (hρ : 0 < ρ) {k : Shell 3} {p : Shell 2}
    (hD : energy k ≤ D)
    (hP : 4*ρ ≤ (total k).1 - ‖(total k).2‖)
    (hS : ρ ≤ (total p).1 - ‖(total p).2‖)
    (hQ : 2*ρ ≤ (total k-nullVec (k 2)).1 - ‖(total k-nullVec (k 2)).2‖)
    (hk : ∀ j, ρ ≤ ‖k j‖) :
    let P := total k
    let S := total p
    let Q := recoil k
    let a := unitDirection (rest S (nullVec (p 0))).2
    ρ ≤ invariantMass P ∧ ρ ≤ invariantMass S ∧ ρ ≤ invariantMass Q ∧ ρ ≤ Q.1 ∧
      ρ/2 ≤ ‖(rest S (nullVec (p 0))).2‖ ∧
      ρ/2 ≤ ‖(rest Q (rest P (nullVec (k 0)))).2‖ ∧
      ρ^2/D ≤ ‖(rest P (nullVec (k 2))).2‖ ∧
      ∀ j : Fin 2, ρ/2 ≤ ‖(nominal k j).2‖ ∧
        ρ/2 ≤ (rest S (boostTo S (restLeg S a j))).1 ∧
        ρ^2/D ≤ (boostTo Q (restLeg Q (direction k) j)).1 ∧
        ρ ≤ (boostTo P (boostTo Q (restLeg Q (direction k) j))).1 := by
  let P := total k
  let S := total p
  let Q₀ := P - nullVec (k 2)
  let Q := recoil k
  let a := unitDirection (rest S (nullVec (p 0))).2
  change 4*ρ ≤ P.1 - ‖P.2‖ at hP
  change ρ ≤ S.1 - ‖S.2‖ at hS
  change 2*ρ ≤ Q₀.1 - ‖Q₀.2‖ at hQ
  have hPc : P ∈ futureCone := by change ‖P.2‖ < P.1; linarith
  have hSc : S ∈ futureCone := by change ‖S.2‖ < S.1; linarith
  have hQ₀c : Q₀ ∈ futureCone := by change ‖Q₀.2‖ < Q₀.1; linarith
  have hPrc : (P.1, -P.2) ∈ futureCone := by
    change ‖-P.2‖ < P.1
    rw [norm_neg]
    exact hPc
  have hQc : Q ∈ futureCone := lorentz_mem_futureCone (pairBoost (P.1, -P.2) hPrc) hQ₀c
  have hmP : ρ ≤ invariantMass P := (by linarith : ρ ≤ P.1 - ‖P.2‖).trans
    (reverseMass_ge_gap hPc)
  have hmS : ρ ≤ invariantMass S := hS.trans (reverseMass_ge_gap hSc)
  have hmQ : ρ ≤ invariantMass Q := by
    change ρ ≤ invariantMass ((pairBoost (P.1, -P.2) hPrc).L Q₀)
    rw [lorentz_invariantMass]
    exact (by linarith : ρ ≤ Q₀.1 - ‖Q₀.2‖).trans (reverseMass_ge_gap hQ₀c)
  have hmD : invariantMass P ≤ D := (lateSpatial_mass_le_time hPc).trans hD
  have hD₀ : 0 < D := hρ.trans_le (hmP.trans hmD)
  have hRest (j : Fin 3) : ρ^2/D ≤ ‖(rest P (nullVec (k j))).2‖ := by
    apply (div_le_iff₀ hD₀).mpr
    calc
      ρ^2 ≤ (P.1 - ‖P.2‖) * ‖k j‖ := by
        rw [pow_two]
        exact mul_le_mul (by linarith) (hk j) hρ.le (by linarith)
      _ ≤ invariantMass P * ‖(rest P (nullVec (k j))).2‖ := lateSpatial_rest_null_lower hPc _
      _ ≤ ‖(rest P (nullVec (k j))).2‖ * D := by
        exact (mul_le_mul_of_nonneg_right hmD (norm_nonneg _)).trans_eq (mul_comm D _)
  obtain ⟨α, hα⟩ := pair_has_restAngle p hSc
  have hRestS : rest S (nullVec (p 0)) = restLeg S α.val 0 := by
    rw [congrFun hα 0, ← lateSpatial_pair_boost hSc, rest_boostTo S hSc]
  obtain ⟨n, hn⟩ := exists_hardShiftTriple_eq hPc hQ₀c
  have hdir : direction k = n.val := by
    rw [← hn]
    exact hardShiftTriple_direction hPc hQ₀c n
  have hLeg (j : Fin 2) :
      boostTo P (boostTo Q (restLeg Q n.val j)) = nullVec (k j.castSucc) := by
    have hj := congrFun hn j.castSucc
    rw [hardShiftTriple, Fin.snoc_castSucc] at hj
    change (boostTo P (nullVec (boostedRestPair Q n j))).2 = k j.castSucc at hj
    rw [lateSpatial_pair_boost hQc]
    calc
      _ = nullVec (boostTo P (nullVec (boostedRestPair Q n j))).2 :=
        Prod.ext (boostTo_null_energy P hPc _) rfl
      _ = _ := congrArg nullVec hj
  have hRestP (j : Fin 2) : boostTo Q (restLeg Q n.val j) = rest P (nullVec (k j.castSucc)) := by
    rw [← hLeg j, rest_boostTo P hPc]
  have hRestPQ : rest Q (rest P (nullVec (k 0))) = restLeg Q n.val 0 := by
    change rest Q (rest P (nullVec (k (Fin.castSucc (0 : Fin 2))))) = _
    rw [← hRestP 0, rest_boostTo Q hQc]
  change ρ ≤ invariantMass P ∧ ρ ≤ invariantMass S ∧ ρ ≤ invariantMass Q ∧ ρ ≤ Q.1 ∧
    ρ/2 ≤ ‖(rest S (nullVec (p 0))).2‖ ∧
    ρ/2 ≤ ‖(rest Q (rest P (nullVec (k 0)))).2‖ ∧ ρ^2/D ≤ ‖(rest P (nullVec (k 2))).2‖ ∧
    ∀ j : Fin 2, ρ/2 ≤ ‖(nominal k j).2‖ ∧ ρ/2 ≤ (rest S (boostTo S (restLeg S a j))).1 ∧
      ρ^2/D ≤ (boostTo Q (restLeg Q (direction k) j)).1 ∧
      ρ ≤ (boostTo P (boostTo Q (restLeg Q (direction k) j))).1
  refine ⟨hmP, hmS, hmQ, hmQ.trans (lateSpatial_mass_le_time hQc), ?_, ?_, hRest 2, ?_⟩
  · rw [hRestS, lateSpatial_restLeg_norm hSc]
    linarith
  · rw [hRestPQ, lateSpatial_restLeg_norm hQc]
    linarith
  · intro j
    refine ⟨?_, ?_, ?_, ?_⟩
    · change ρ/2 ≤ ‖(boostTo P (restLeg P (direction k) j)).2‖
      rw [hdir, hardShiftRestLeg_eq_nullVec P hPc n j, ← boostTo_null_energy P hPc]
      have h := lateSpatial_boost_null_lower hPc (opposite (invariantMass P) n.val j)
      change (P.1 - ‖P.2‖) * ‖(restLeg P n.val j).2‖ ≤ _ at h
      rw [lateSpatial_restLeg_norm hPc] at h
      apply le_of_mul_le_mul_left _ (invariantMass_pos_of_future P hPc)
      calc
        invariantMass P * (ρ/2) ≤ (P.1 - ‖P.2‖) * (invariantMass P / 2) := by
          nlinarith only [mul_nonneg (invariantMass_pos_of_future P hPc).le
            (show 0 ≤ P.1 - ‖P.2‖ - ρ by linarith)]
        _ ≤ _ := h
    · rw [rest_boostTo S hSc]
      change ρ / 2 ≤ invariantMass S / 2
      linarith
    · rw [hdir, hRestP j]
      have he := boostTo_null_energy (P.1, -P.2) hPrc (k j.castSucc)
      change (rest P (nullVec (k j.castSucc))).1 = ‖(rest P (nullVec (k j.castSucc))).2‖ at he
      rw [he]
      exact hRest j.castSucc
    · rw [hdir, hLeg j]
      exact hk j.castSucc

end QG.Scalar.Scattering
