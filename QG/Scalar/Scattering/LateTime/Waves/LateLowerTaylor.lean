import QG.Scalar.Scattering.Shifts.LateShiftPolynomial
import QG.Scalar.Scattering.LateTime.Waves.LateInsertTaylor

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel Canonical
open private lowerClock_free_zero from QG.Scalar.Scattering.LowerClock.LowerClockColumnFree

/-- The shift polynomial is an admissible input to the insertion
polynomial on its enlarged energy and count window. -/
theorem late_lower_taylor {c : Constants} {x : Realized c} {p : Packets x}
    {A : CollisionData} {ϑ : LogMass.Cutoff} {d : ActiveBands.Data} {B : ℝ}
    (L : LowerClock.Data p A ϑ d B) (hp : LowerClockPrescription L)
    (core : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (hgain : LowerGainOrdinaryRows p A) (hprice : LateOrdinaryRows p A) (N k : ℕ) :
    let J := hardShiftGatedSkew (x := x) L.shifts.small.1 hp.half
    ∃ C ≥ (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∀ {B' : ℝ}, (Real.exp 1)^k * ((2 : ℝ)^(2*k) * (c.hbar*r)) < B' →
      ∀ G : LowerClockGatedOperator p A ϑ d B', ∀ u : x.H.E,
        boundedEnergy x (c.hbar*r) u → finiteCount x N u →
        ‖L.insert.run 1 (L.shift.run 1 u) -
          lateTaylor G (N+2*k) k 0 (lateShiftPolynomial J k u)‖ ≤ C*r^k*‖u‖ := by
  intro J
  obtain ⟨C, hC, hShift⟩ := late_shift_polynomial L hp N k
  obtain ⟨A₀, hA₀, hInsert⟩ := late_insert_taylor L hp core g hgain hprice (N+2*k) k
  let Q := (2 : ℝ)^(2*k)*c.hbar
  let K := A₀*Q^k*(1+C)
  have hQ : 0 < Q := by dsimp only [Q]; positivity [c.quantum]
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨C+K, add_nonneg hC hK, ?_⟩
  filter_upwards [hShift, eventually_nhdsGT_zero_mul_left hQ hInsert,
    Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with r hShift hInsert hr
  intro B' hGate G u he hn
  have hScale : Q*r = (2 : ℝ)^(2*k)*(c.hbar*r) := by unfold Q; ring
  rw [hScale] at hInsert
  let v := lateShiftPolynomial J k u
  obtain ⟨hE, hN, hErr⟩ := hShift u he hn
  have hSize : ‖v‖ ≤ (1+C)*‖u‖ := by
    calc
      _ ≤ ‖v - L.shift.run 1 u‖ + ‖L.shift.run 1 u‖ := norm_le_norm_sub_add _ _
      _ = ‖L.shift.run 1 u - v‖ + ‖u‖ := by rw [norm_sub_rev, (L.shift.run 1).norm_map]
      _ ≤ C*‖u‖ + ‖u‖ := add_le_add (hErr.trans (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right hC (pow_le_one₀ hr.1.le hr.2)) (norm_nonneg _))) le_rfl
      _ = _ := by ring
  have hInsertErr : ‖L.insert.run 1 v - lateTaylor G (N+2*k) k 0 v‖ ≤ K*r^k*‖u‖ := by
    have h := hInsert hGate G v hE hN 0
    simp only [lateInsert, delayFreeConjugate_apply, neg_zero, lowerClock_free_zero,
      one_apply_eq_self] at h
    calc
      _ ≤ A₀ * ((2 : ℝ)^(2*k)*(c.hbar*r))^k * ‖v‖ := h
      _ ≤ A₀ * ((2 : ℝ)^(2*k)*(c.hbar*r))^k * ((1+C)*‖u‖) :=
        mul_le_mul_of_nonneg_left hSize (by positivity [c.quantum, hr.1])
      _ = _ := by rw [← hScale, mul_pow]; unfold K; ring
  refine (norm_sub_le_norm_sub_add_norm_sub _ (L.insert.run 1 v) _).trans ?_
  rw [← map_sub, (L.insert.run 1).norm_map]
  calc
    _ ≤ C*r^k*‖u‖ + K*r^k*‖u‖ := add_le_add hErr hInsertErr
    _ = _ := by ring

end QG.Scalar.Scattering
