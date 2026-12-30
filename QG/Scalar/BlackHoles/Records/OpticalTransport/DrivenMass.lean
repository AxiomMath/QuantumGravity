import QG.Scalar.BlackHoles.Records.OpticalTransport.DebitRamp
import QG.Scalar.BlackHoles.Records.Histories.GuidePositive
import QG.Scalar.BlackHoles.Records.Histories.Mesh
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! The retained mass and power of the same bare record and preselected guide window. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical Topology
namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH
open ScalarModel.BH.Driven (Mesh Smooth loadTime Lw retTime portTime τ₀ massLevel gap loan)
open Canonical.BH.Driven

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {R : ℝ} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε δ C : ℝ} {Q : Plan M A i h d ε C δ} {r : Q.Settings}

def materialDebit (d : Mesh) (U : Canonical.BH.GeometryRead B i R)
    (P : Canonical.BH.Late.Profile F) : Debit (d := d) U where
  ψ := P.material.debitFall
  φ := P.material.debitReturn
  ramps := P.material.debit
  initial := by
    rw [U.balance]
    unfold oldMass debit₀ rounding
    ring

theorem plan_rounding (Q : Plan M A i h d ε C δ) :
    |rounding B d i R| ≤ d.δ / (2 * R) := by
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  apply massLevel_nearest d hR
  by_contra! hn
  have hg : 0 < gap d R := div_pos d.positive.2.1 hR
  have hs : Q.start = 0 := by
    rw [Q.load.rounded,startLevel,Driven.nearest,Nat.ceil_eq_zero]
    linarith [div_neg_of_neg_of_pos hn hg]
  have ha := Q.admissionLoan
  rw [hs,massLevel,Nat.cast_zero,zero_mul] at ha
  exact (Real.rpow_pos_of_pos hR _).not_ge ha.le

variable (V : Run Q r) (a : Smooth Q.route)
variable {U : Canonical.BH.GeometryRead B i R} (k : Debit (d := d) U)

theorem fraction_hasDerivAt (l : Q.timing.Port) (u : ℝ) :
    HasDerivAt (fraction (Q := Q) a l) (K (Q := Q) a l (u-retTime Q.timing l)) u := by
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  have he : fraction (Q := Q) a l = fun v =>
      (∫ s in Set.Iic (v-retTime Q.timing l), windowedGuide a l s) / (∫ s, windowedGuide a l s) := by
    funext v
    unfold fraction Canonical.BH.Driven.K windowedGuide
    rw [integral_div]
  rw [he]
  exact windowedGuide_hasDerivAt_cumulative a l hR u

theorem storedMass_hasDerivAt (u : ℝ) :
    HasDerivAt (storedMass V a) (-latePower V a u) u := by
  have hsum := HasDerivAt.fun_sum (u := Finset.univ)
    (fun l _ => (fraction_hasDerivAt a l u).const_mul (barePay V l))
  exact hsum.const_sub (massLevel d R Q.start)

private theorem before_guides (l : Q.timing.Port) : loadTime R - retTime Q.timing l < -Lw d R := by
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  have hw : 0 < Lw d R := Real.rpow_pos_of_pos hR _
  have hv : 0 < d.v := by linarith [d.positive.2.2.2.2.1.1]
  have hτ : 0 < τ₀ d := div_pos (by positivity) (mul_pos hv d.positive.2.1)
  have hd : loadTime R < Q.timing.date l := by
    unfold Driven.Schedule.date
    have hf : 0 ≤ (l.val+1:ℝ)*τ₀ d*R/Q.timing.slots := by positivity
    linarith
  unfold retTime portTime
  linarith

theorem kernel_before_load (l : Q.timing.Port) {v : ℝ}
    (hv : v ≤ loadTime R - retTime Q.timing l) : K (Q := Q) a l v = 0 := by
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  have hz : windowedGuide a l v = 0 := by
    by_contra hne
    exact (hv.trans_lt (before_guides l)).not_ge
      (windowedGuide_tsupport a l hR (subset_closure hne)).1
  change windowedGuide a l v / (∫ s, windowedGuide a l s) = 0
  rw [hz,zero_div]

theorem initial_storedMass :
    storedMass V a (loadTime R) = oldMass (B := B) (i := i) (d := d) (R := R) := by
  have hf (l : Q.timing.Port) : fraction (Q := Q) a l (loadTime R) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    exact fun v hv => kernel_before_load a l hv
  simp only [storedMass, hf, mul_zero, Finset.sum_const_zero, sub_zero, Q.load.rounded]
  rfl

theorem initial_latePower : latePower V a (loadTime R) = 0 := by
  unfold latePower powerAt
  exact Finset.sum_eq_zero fun l _ => by rw [kernel_before_load a l le_rfl,mul_zero]

def poweredMass (u : ℝ) := storedMass V a u - debit d k (u-loadTime R)
def poweredPower (u : ℝ) := latePower V a u + deriv (debit d k) (u-loadTime R)

theorem poweredMass_hasDerivAt (u : ℝ) :
    HasDerivAt (poweredMass V a k) (-poweredPower V a k u) u := by
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  have ht : HasDerivAt (fun v => v - loadTime R) 1 u := (hasDerivAt_id u).sub_const _
  have hc := ((differentiable_debit k hR _).hasDerivAt.comp u ht)
  rw [mul_one] at hc
  rw [poweredPower,neg_add,← sub_eq_add_neg]
  exact (storedMass_hasDerivAt V a u).sub hc

/-- The measured late power and both debit ramps supply a continuous
derivative of the actual powered stored mass, including the join. -/
theorem poweredMass_contDiff : ContDiff ℝ 1 (poweredMass V a k) := by
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  have hguide (l : Q.timing.Port) : Continuous (K (Q := Q) a l) :=
    (windowedGuide_continuous a l hR).div_const _
  have hPow : Continuous (latePower V a) := by
    unfold latePower powerAt
    exact continuous_finsetSum _ fun l _ =>
      continuous_const.mul ((hguide l).comp (continuous_id.sub continuous_const))
  have hψ : Continuous k.ψ := by
    have h : Continuous (fun s => 1 - (1 - k.ψ s)) :=
      continuous_const.sub ((k.ramps.1.2.1 0).continuous)
    simpa only [sub_sub_cancel] using h
  have hφ := (k.ramps.2.1 0).continuous
  have hDebit : Continuous (deriv (debit d k)) := by
    have hh : deriv (debit d k) = fun s =>
        -deriv U.ret (loadTime R) * k.ψ (s / Lw d R) -
          (Canonical.BH.Driven.debit₀ B d i R + (-deriv U.ret (loadTime R)) * Lw d R *
            (∫ v in Set.Ioi (0 : ℝ), k.ψ v)) * (k.φ (s / R ^ 2) / R ^ 2) :=
      funext fun s => (debit_hasDerivAt k hR s).deriv
    rw [hh]
    exact (continuous_const.mul (hψ.comp (continuous_id.div_const _))).sub
      (continuous_const.mul ((hφ.comp (continuous_id.div_const _)).div_const _))
  refine contDiff_one_iff_deriv.mpr ⟨fun u => (poweredMass_hasDerivAt V a k u).differentiableAt, ?_⟩
  have hderiv : deriv (poweredMass V a k) = fun u => -poweredPower V a k u :=
    funext fun u => (poweredMass_hasDerivAt V a k u).deriv
  rw [hderiv]
  exact (hPow.add (hDebit.comp (continuous_id.sub continuous_const))).neg

theorem poweredMass_join :
    poweredMass V a k (loadTime R) = U.ret (loadTime R) ∧
    HasDerivWithinAt (poweredMass V a k) (deriv U.ret (loadTime R))
      (Set.Ici (loadTime R)) (loadTime R) := by
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  constructor
  · rw [poweredMass,initial_storedMass,sub_self,debit_zero,k.initial]
  · have hh := poweredMass_hasDerivAt V a k (loadTime R)
    rw [poweredPower,initial_latePower,zero_add,sub_self,debit_initial_derivative k hR,neg_neg] at hh
    exact hh.hasDerivWithinAt

def poweredData (P : Canonical.BH.Late.Profile F) : Canonical.BH.Late.Data F where
  toProfile := P
  M := poweredMass V a k
  power := poweredPower V a k
  lines := (List.finRange Q.timing.slots).map (line V a)
  on u := P.material.poweredOn R (poweredMass V a k u)

end QG.Scalar.Records
