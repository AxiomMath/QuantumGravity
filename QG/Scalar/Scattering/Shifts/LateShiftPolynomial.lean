import QG.Scalar.Scattering.DatedPackets.DatedLowerLinear
import QG.Scalar.Scattering.Shifts.LateFlowTaylor
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialShiftInstalled

/-! Taylor approximation of the actual hard shift before free inversion. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel Canonical
open private datedLower_shift_finiteCount from QG.Scalar.Scattering.DatedPackets.DatedLowerLinear
open private lowerClock_free_zero from QG.Scalar.Scattering.LowerClock.LowerClockColumnFree
open private skewExponential_deriv_zero from QG.Scalar.Scattering.Shifts.HardShiftGatedFlow

/-- The first `2*k` Taylor terms of the hard-shift generator. -/
def lateShiftPolynomial {c : Constants} {x : Realized c}
    (J : Op x.H) (k : ℕ) (u : x.H.E) : x.H.E :=
  ∑ j ∈ Finset.range (2*k), ((j.factorial : ℝ)⁻¹) •
    (orderedEndProduct id (fun _ : Fin j => J) u)

/-- The undated shift has a finite Taylor approximation with explicit
energy and occupation cutoffs for the subsequent insertion. -/
theorem late_shift_polynomial {c : Constants} {x : Realized c} {p : Packets x}
    {A : CollisionData} {ϑ : LogMass.Cutoff} {d : ActiveBands.Data} {B : ℝ}
    (L : LowerClock.Data p A ϑ d B) (hp : LowerClockPrescription L) (N k : ℕ) :
    let J := hardShiftGatedSkew (x := x) L.shifts.small.1 hp.half
    ∃ C ≥ (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ u : x.H.E,
      boundedEnergy x (c.hbar*r) u → finiteCount x N u →
      let v := lateShiftPolynomial J k u
      boundedEnergy x ((2 : ℝ)^(2*k) * (c.hbar*r)) v ∧ finiteCount x (N+2*k) v ∧
        ‖L.shift.run 1 u - v‖ ≤ C*r^k*‖u‖ := by
  intro J
  have hB := L.shifts.small.1
  obtain ⟨S, hS, hStep⟩ := fastShift_taylor x hB hp.half
    (ρ := 1/2) (by norm_num) (by norm_num)
  let Q := (2 : ℝ)^(2*k) * c.hbar
  let P := S * Real.sqrt Q
  have hQ : 0 < Q := by dsimp only [Q]; positivity [c.quantum]
  have hP : 0 ≤ P := mul_nonneg hS.le (Real.sqrt_nonneg _)
  have hWindow : 0 < c.mass / (4*Q) := div_pos (planck_pos c) (by positivity)
  refine ⟨P^(2*k), pow_nonneg hP _, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hWindow] with r hr
  intro u hu hn
  let e (j : ℕ) := (2 : ℝ)^j * (c.hbar*r)
  let v (j : ℕ) : x.H.E := orderedEndProduct id (fun _ : Fin j => J) u
  have hZero : v 0 = u := by simp [v, orderedEndProduct]
  have hSucc (j : ℕ) : v (j+1) = J (v j) := rfl
  have hPos (j : ℕ) : 0 < e j := by dsimp only [e]; positivity [hr.1, c.quantum]
  have hCap : e (2*k) = Q*r := by unfold e Q; ring
  have hMass : 4*e (2*k) ≤ c.mass := by
    rw [hCap, ← mul_assoc, mul_comm (4*Q)]
    exact (le_div_iff₀ (by positivity : 0 < 4*Q)).mp hr.2.le
  have hMono {i j : ℕ} (hij : i ≤ j) : e i ≤ e j :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hij)
      (mul_nonneg c.quantum.le hr.1.le)
  have hConj (T : Op x.H) : delayFreeConjugate x T 0 = T := by
    simp only [delayFreeConjugate, neg_zero, lowerClock_free_zero, one_mul, mul_one]
  have hChain (j : ℕ) (hj : j ≤ 2*k) :
      boundedEnergy x (e j) (v j) ∧ finiteCount x (N+j) (v j) ∧
        ‖v j‖ ≤ (P*Real.sqrt r)^j*‖u‖ := by
    induction j with
    | zero => simpa only [hZero, e, pow_zero, one_mul, Nat.add_zero, le_refl, and_true] using
        And.intro hu hn
    | succ j ih =>
      have hj' : j ≤ 2*k := (Nat.le_succ j).trans hj
      obtain ⟨hE, hN, hNorm⟩ := ih hj'
      have hAt := hStep (hPos j)
        ((mul_le_mul_of_nonneg_left (hMono hj') (by norm_num)).trans hMass) hE 0
      simp only [hConj, show (1 - 1/2 : ℝ) = 1/2 by norm_num, ← Real.sqrt_eq_rpow] at hAt
      have heSucc : 2*e j = e (j+1) := by dsimp only [e]; rw [pow_succ', mul_assoc]
      refine ⟨?_, ?_, ?_⟩
      · simpa only [heSucc, hSucc, J] using hAt.1
      · simpa only [hConj, hSucc, J, Nat.add_assoc] using
          datedLower_shift_finiteCount hB hp.half hN 0
      · have hFactor : S * Real.sqrt (e j) ≤ P * Real.sqrt r := calc
          _ ≤ S * Real.sqrt (e (2*k)) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hMono hj')) hS.le
          _ = _ := by rw [hCap, Real.sqrt_mul hQ.le, ← mul_assoc]
        calc
          _ ≤ S * Real.sqrt (e j) * ‖v j‖ := by simpa only [hSucc, J] using hAt.2.1
          _ ≤ P * Real.sqrt r * ((P*Real.sqrt r)^j*‖u‖) :=
            mul_le_mul hFactor hNorm (norm_nonneg _) (by positivity)
          _ = _ := by rw [pow_succ']; ring
  have hFixed (T : Op x.H) (hT : ∀ j < 2*k, T (v j) = v j) :
      T (lateShiftPolynomial J k u) = lateShiftPolynomial J k u := by
    simp only [lateShiftPolynomial, ← Complex.coe_smul, map_sum, map_smul]
    exact Finset.sum_congr rfl fun j hj => congrArg (_ • ·) (hT j (Finset.mem_range.mp hj))
  refine ⟨hFixed _ (fun j hj =>
    boundedEnergy_mono (hMono hj.le) (hChain j hj.le).1),
    hFixed _ (fun j hj => finiteCount_mono (Nat.add_le_add_left hj.le N) (hChain j hj.le).2.1), ?_⟩
  have hRun := Fields.rareReturn_hardShift_flow_eq_of_data L hB hp.half hp.shifts
  have hDeriv (j : ℕ) : HasDerivAt (fun s => L.shift.run s (v j)) (v (j+1)) 0 := by
    rw [hRun, hSucc]
    simpa only [hardShiftGatedFlow_apply] using skewExponential_deriv_zero J (v j)
  have hRemainder := late_flow_taylor L.shift v (2*k) (show (0 : ℝ) ≤ 0 by rfl)
    (fun j _ => ⟨v (j+1), hDeriv j, by rw [sub_self, norm_zero]⟩)
  simp only [hZero, mul_zero, add_zero] at hRemainder
  refine hRemainder.trans ((hChain (2*k) le_rfl).2.2.trans_eq ?_)
  rw [mul_pow, show Real.sqrt r ^ (2*k) = r^k by rw [pow_mul, Real.sq_sqrt hr.1.le]]

end QG.Scalar.Scattering
