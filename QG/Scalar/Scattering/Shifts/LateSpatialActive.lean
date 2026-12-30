import QG.Scalar.Scattering.Shifts.LateSpatialEval
import QG.Scalar.Scattering.Shifts.HardShiftChartInverse

/-! Nonzero Cartesian entries on the common spatial-total plane lie in
both physical charts and have a nonzero reverse coefficient. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Canonical.HardShift

open private hardShiftShifted_jitter from QG.Scalar.Scattering.Shifts.HardShiftReverseRow
open private hardShift_cone_of_future from QG.Scalar.Scattering.Shifts.HardShiftSpinAction

private theorem lateSpatialActive_leg_ne_zero (c : Constants) {n : ℕ} {p : Shell n}
    (hp : jac c p ≠ 0) (j : Fin n) : p j ≠ 0 := by
  intro hj
  apply hp
  unfold jac
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

private theorem lateSpatialActive_soft_zero {k : Shell 3}
    (h : invariantMass (total k) = 0) (i : Fin 2) (a : Component) :
    soft k i a = 0 := by
  have hn : nominal k i = 0 := by
    have ho : opposite (invariantMass (total k)) (direction k) i = 0 := by
      rw [h]
      fin_cases i <;> simp [opposite]
    have hr : restLeg (total k) (direction k) i = 0 := by
      change (invariantMass (total k) / 2, opposite (invariantMass (total k)) (direction k) i) =
        (0,0)
      rw [ho, h, zero_div]
    rw [nominal, hr]
    simp [boostTo, h]
  rcases a with ⟨u,v⟩ | a
  · simp [soft, Tsoft, hn]
  · rfl

private theorem lateSpatialActive_lt {x e η : ℝ}
    (hη : 0 < η) (h : lateSpatialRamp ((x-e)/η) ≠ 0) : e < x := by
  by_contra! hle
  exact h (by
    unfold lateSpatialRamp
    rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hη.le),
      min_eq_left zero_le_one])

set_option maxHeartbeats 750000 in
/-- Nonzero Cartesian entries satisfy both strict ramp cuts and can be
realized by an active point of the reverse hard-shift row. -/
theorem late_spatial_active {c : Constants} {B ε η : ℝ}
    (hB : 0 < B) (hb : B ≤ c.mass/2) (hε : 0 < ε) (hη : 0 < η)
    {i : Fin 2} {a : Spins 3} {s : Spins 2} {k : Shell 3} {p : Shell 2}
    (he : (total p).2 = (total k).2) (h : lateSpatialFormula c B ε η i a s k p ≠ 0) :
    ε < energy k ∧ η < lateSpatialCone k ∧ massShell k ∧
      hardShiftMask c B (arguments k) ≠ 0 ∧
      ∃ (v : Space3) (o : HardShiftOutgoingFibre) (z : Sample),
        (v,z) ∈ fieldShiftIn.domain ∧ (v,o) ∈ fieldShiftOut.domain ∧
        fieldShiftOut.point (v,o) = k ∧ fieldShiftIn.point (v,z) = p ∧
        hardShiftReverseCoeff c B c.mass v i a s o z ≠ 0 := by
  have hjac : jac c k * jac c p ≠ 0 := by
    intro hj
    exact h (by rw [lateSpatialFormula, hj, div_zero])
  obtain ⟨hjk,hjp⟩ := mul_ne_zero_iff.mp hjac
  have hramp : lateSpatialMask ε η k ≠ 0 := by
    intro hr
    exact h (by simp only [lateSpatialFormula, hr, zero_mul, zero_div])
  change lateSpatialRamp ((energy k - ε)/η) * lateSpatialRamp ((lateSpatialCone k - η)/η) ≠ 0 at hramp
  obtain ⟨hre,hrc⟩ := mul_ne_zero_iff.mp hramp
  have henergy := lateSpatialActive_lt hη hre
  have hcone := lateSpatialActive_lt hη hrc
  have hmask : hardShiftMask c B (arguments k) ≠ 0 := by
    intro hm
    exact h (by simp only [lateSpatialFormula, hm, mul_zero, zero_div, zero_mul])
  have hsoft : soft k i (a 2) ≠ 0 := by
    intro hs
    exact h (by simp only [lateSpatialFormula, hs, mul_zero, zero_mul, zero_div])
  have hmass : 0 < invariantMass (total k) :=
    lt_of_le_of_ne (Real.sqrt_nonneg _) (fun hmass => hsoft (lateSpatialActive_soft_zero hmass.symm i (a 2)))
  have hk : massShell k := ⟨lateSpatialActive_leg_ne_zero c hjk, hmass⟩
  have hP : total k ∈ futureCone := hardShift_cone_of_future ⟨hε.trans henergy, hmass⟩
  have hQ := hardShiftMask_complement_cone c hB hb hk hmask
  obtain ⟨α, hα⟩ := exists_hardShiftTriple_eq hP hQ
  have hJ : |lateSpatialJitter c i k p| < 1/2 := by
    by_contra! hlarge
    have hj := hardShift_jitter_eq_zero hlarge
    exact h (by simp only [lateSpatialFormula, lateSpatialDensity, hj, zero_div, zero_mul, mul_zero])
  have hshift : shifted c k i (lateSpatialJitter c i k p) = total p := by
    change shifted c k i (hardShiftToJitter c k i ((total p).1,α)).1 = total p
    rw [hardShiftShifted_jitter c k (hk.1 2)]
    exact Prod.ext rfl he.symm
  have hp : total p ∈ futureCone := by
    rw [← hshift]
    exact hardShift_cone_of_future ((hardShiftMask_geometry c hB hb k hk hmask).2.2 i _ hJ)
  obtain ⟨β, hβ⟩ := pair_has_restAngle p hp
  let v := (total k).2
  let o : HardShiftOutgoingFibre := (energy k,k 2,α)
  let z : Sample := ((total p).1,β)
  have hkt : (energy k,v) = total k := Prod.eta _
  have hpt : ((total p).1,v) = total p := Prod.ext rfl he.symm
  have hz : (v,z) ∈ fieldShiftIn.domain := by
    change ‖(total k).2‖ < (total p).1
    rw [← he]
    exact hp
  have ho : (v,o) ∈ fieldShiftOut.domain := by
    change (energy k,v) ∈ futureCone ∧ (energy k,v) - nullVec (k 2) ∈ futureCone
    rw [hkt]
    exact ⟨hP,hQ⟩
  have hok : fieldShiftOut.point (v,o) = k := by
    change hardShiftTriple (energy k,v) (k 2) α = k
    rw [hkt]
    exact hα
  have hzp : fieldShiftIn.point (v,z) = p := by
    change boostedRestPair ((total p).1,v) β = p
    rw [hpt]
    exact hβ.symm
  refine ⟨henergy,hcone,hk,hmask,v,o,z,hz,ho,hok,hzp,?_⟩
  let b : Shell 0 × Space3 := (0,v)
  have heval := late_spatial_eval (ε := ε) hB hb hη 0 i a s b o z hz ho
  change lateSpatialKernel c B ε η 0 i a s (b,o,z) =
    (jac c (fieldShiftOut.point (v,o)) : ℂ) * (jac c (fieldShiftIn.point (v,z)) : ℂ) *
      (lateSpatialFormula c B ε η i a s (fieldShiftOut.point (v,o)) (fieldShiftIn.point (v,z)) : ℂ) at heval
  rw [hok,hzp] at heval
  intro hcoeff
  apply mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hjk) (Complex.ofReal_ne_zero.mpr hjp))
    (Complex.ofReal_ne_zero.mpr h)
  rw [← heval]
  simp [lateSpatialKernel, fieldShiftKernel, b, hcoeff]

end QG.Scalar.Scattering
