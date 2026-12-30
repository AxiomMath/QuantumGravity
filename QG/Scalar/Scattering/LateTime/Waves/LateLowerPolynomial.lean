import QG.Scalar.Scattering.LateTime.Waves.LateLowerTaylor
import QG.Scalar.Scattering.Trees.Expansion.DatedPathEnd

/-! A single bounded operator, independent of the date, for the
two successive finite polynomials in the physical lower product. -/

noncomputable section
open Filter Set ContinuousLinearMap
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass
open private lowerClock_free_zero from QG.Scalar.Scattering.LowerClock.LowerClockColumnFree

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {ϑ : Cutoff} {d : ActiveBands.Data} {B b : ℝ} {L : LowerClock.Data p A ϑ d B}

def latePolynomial (x : Realized c) (k : ℕ) (T : ℕ → Op x.H) : Op x.H :=
  ∑ j ∈ Finset.range k, ((j.factorial : ℂ)⁻¹) •
    orderedEndProduct id (fun i : Fin j => T i.val)

def lateLowerPolynomial (hp : LowerClockPrescription L)
    (G : LowerClockGatedOperator p A ϑ d b) (N k : ℕ) : Op x.H :=
  latePolynomial x k (fun i => lateCompression G (N+2*k+(i+1)*(k+2))) *
    latePolynomial x (2*k) (fun _ => hardShiftGatedSkew L.shifts.small.1 hp.half)

theorem late_lower_polynomial_apply (hp : LowerClockPrescription L)
    (G : LowerClockGatedOperator p A ϑ d b) (N k : ℕ) (u : x.H.E) :
    lateLowerPolynomial hp G N k u = lateTaylor G (N+2*k) k 0
      (lateShiftPolynomial (hardShiftGatedSkew L.shifts.small.1 hp.half) k u) := by
  simp only [lateLowerPolynomial,latePolynomial,mul_apply_eq_comp,lateTaylor,lateProduct,
    lateShiftPolynomial,delayFreeConjugate,neg_zero,lowerClock_free_zero,one_mul,mul_one,
    sum_apply,smul_apply,← Complex.coe_smul,Complex.ofReal_inv,Complex.ofReal_natCast]

/-- A fixed positive gate suffices for arbitrarily small incident
scales. At each date only the final free inversion remains. -/
theorem late_lower_polynomial (hp : LowerClockPrescription L)
    (core : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (hgain : LowerGainOrdinaryRows p A) (hprice : LateOrdinaryRows p A) (N k : ℕ)
    (hb : 0 < b) (G : LowerClockGatedOperator p A ϑ d b) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ u : x.H.E,
      boundedEnergy x (c.hbar*r) u → finiteCount x N u → ∀ t : ℝ,
      ‖datedLower L t (x.F.free (-t) u) -
        x.F.free (-t) (lateLowerPolynomial hp G N k u)‖ ≤ C*r^k*‖u‖ := by
  obtain ⟨C,hC,h⟩ := late_lower_taylor L hp core g hgain hprice N k
  let q := (Real.exp 1)^k * (2:ℝ)^(2*k) * c.hbar
  have hq : 0 < q := by unfold q; positivity [c.quantum]
  refine ⟨C,hC,?_⟩
  filter_upwards [h,Ioo_mem_nhdsGT (div_pos hb hq)] with r hr hrb u hu hn t
  have ha : (Real.exp 1)^k * ((2:ℝ)^(2*k) * (c.hbar*r)) < b := by
    rw [← mul_assoc,← mul_assoc]
    exact (mul_comm q r).trans_lt ((lt_div_iff₀ hq).mp hrb.2)
  rw [datedLower,mul_apply_eq_comp,delayFreeConjugate_apply,delayFreeConjugate_apply,
      delay_free_cancel,delay_free_cancel,← map_sub,free_norm,late_lower_polynomial_apply]
  exact hr ha G u hu hn

end QG.Scalar.Scattering
