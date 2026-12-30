import QG.Scalar.Scattering.Clustering.FastShiftPair
import QG.Scalar.Scattering.SoftLimits.Packets.FastTimedNorm
import QG.Scalar.Scattering.Shifts.HardShiftPairLimits
import QG.Scalar.Scattering.Shifts.HardShiftGatedSupport
import QG.Scalar.Scattering.Delay.DelayGeneratorSandwich

/-! The free-conjugated gated raising entry on ordered packet labels. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Canonical Canonical.HardShift Recognition

open private lowerClock_cut_adjoint from QG.Scalar.Scattering.LowerClock.LowerClockSlotEntry
open private delay_free_adjoint delay_number_free_commute from QG.Scalar.Scattering.Delay.DelayQuarticFree
open private invariant_symmetrize_cartesian from QG.Scalar.Scattering.Clustering.NoSpectators
open private hardShiftInvariant_free hardShiftFreeMultiply_congr
  from QG.Scalar.Scattering.Shifts.HardShiftPairLimits
open private hardShift_invariant_congr hardShift_cartesian_congr
  from QG.Scalar.Scattering.Shifts.HardShiftDomain
open private fastTimed_cartesian_symmetrize from QG.Scalar.Scattering.SoftLimits.Packets.FastTimedNorm
open private fockSectorCoordinates from QG.Scalar.Scattering.Radial.FockRadialAssembly

private theorem softRaising_inject_invariant {c : Constants} {x : Realized c}
    (p : Packets x) {n : ℕ} {u : Sector n} (hu : Ordered (cartesian c u)) :
    invariant c (x.F.wave n (p.inject n u)) =ᵐ[volume] symmetrize u := by
  refine (hardShift_invariant_congr c (p.same n u hu)).trans ?_
  filter_upwards [ae_shell_leg_ne_zero n] with k hk
  exact invariant_symmetrize_cartesian u k hk

private theorem softRaising_free_symmetrize (c : Constants) {n : ℕ} (t : ℝ) (w : Sector n) :
    hardShiftFreeMultiply c t (symmetrize w) = symmetrize (hardShiftFreeMultiply c t w) := by
  funext k j
  simp only [hardShiftFreeMultiply, symmetrize, total_perm, ← Finset.mul_sum, mul_div_assoc]

private theorem softRaising_free_cartesian (c : Constants) {n : ℕ} (t : ℝ)
    (w : Sector n) (k : Shell n) :
    cartesian c (hardShiftFreeMultiply c t w) k =
      forward c.hbar t (freeTotal c.hbar k).1 • cartesian c w k := by
  funext j
  simp only [cartesian, hardShiftFreeMultiply, freeTotal_eq_total, Pi.smul_apply, smul_eq_mul,
    mul_div_assoc]

private theorem softRaising_pair_wave {c : Constants} {x : Realized c} (p : Packets x)
    {B : ℝ} (hB : 0 < B) (hb : B ≤ c.mass / 2) (t : ℝ) {u : Sector 2}
    (hu : Ordered (cartesian c u)) :
    x.F.wave 3 (x.F.free (-t) (hardShiftPairOperator p hB hb (x.F.free t (p.inject 2 u))))
      =ᵐ[volume] (Real.sqrt 3 : ℂ) •
        cartesian c (symmetrize (hardShiftFreeMarked c B c.mass t (symmetrize u))) := by
  let U := x.F.free t (p.inject 2 u)
  let T := hardShiftPairOperator p hB hb
  let d := hardShiftData c hB hb
  let f := marked d (hardShiftFreeMultiply c t (symmetrize u))
  have hRep := (hardShiftInvariant_free 2 t (p.inject 2 u)).trans
    (hardShiftFreeMultiply_congr (softRaising_inject_invariant p hu) t)
  have hPair : x.F.wave 3 (T U) =ᵐ[volume] (Real.sqrt 3 : ℂ) • cartesian c (symmetrize f) := by
    refine (hardShiftPairOperator_wave p hB hb U).trans
      ((hardShift_cartesian_congr c (raise_congr d hRep)).trans ?_)
    rw [hardShift_cartesian_raise, ← fastTimed_cartesian_symmetrize]
  rw [hardShiftFreeMarked_eq_conjugate c hB hb]
  filter_upwards [fock_energy_bounded_wave x.F (forwardBB c.hbar (-t)) 3 (T U), hPair]
    with k hFree hW
  change x.F.wave 3 (x.F.free (-t) (T U)) k =
    forward c.hbar (-t) (freeTotal c.hbar k).1 • x.F.wave 3 (T U) k at hFree
  change x.F.wave 3 (x.F.free (-t) (T U)) k =
    (Real.sqrt 3 : ℂ) • cartesian c (symmetrize (hardShiftFreeMultiply c (-t) f)) k
  rw [hFree, hW, Pi.smul_apply, smul_comm, ← softRaising_free_cartesian,
    softRaising_free_symmetrize]

/-- The physical gated raising entry pairs the symmetrized outgoing section
with the original three-body test at every signed date. -/
theorem softRaising_entry {c : Constants} {x : Realized c} (p : Packets x)
    {B : ℝ} (hB : 0 < B) (hb : B ≤ c.mass / 2) (t : ℝ) {u : Sector 2} {v : Sector 3}
    (hu : Ordered (cartesian c u)) (hv : Ordered (cartesian c v))
    (hU : LowerClock.cut x B 3 (p.inject 2 u) = p.inject 2 u)
    (hV : LowerClock.cut x B 3 (p.inject 3 v) = p.inject 3 v) :
    ⟪p.inject 3 v, delayFreeConjugate x (hardShiftGatedRaising hB hb) t (p.inject 2 u)⟫_ℂ =
      (Real.sqrt 3 : ℂ) * sectorInner (cartesian c v)
        (cartesian c (symmetrize (hardShiftFreeMarked c B c.mass t (symmetrize u)))) := by
  let T := hardShiftPairOperator p hB hb
  let W := x.F.free (-t) (T (x.F.free t (p.inject 2 u)))
  have hCount : finiteCount x 2 (x.F.free t (p.inject 2 u)) := by
    have hInject := inject_finiteCount p hu
    unfold finiteCount at hInject ⊢
    rw [delay_number_free_commute _ measurableSet_Iic, hInject]
  have hUngated :
      ⟪p.inject 3 v, delayFreeConjugate x (hardShiftGatedRaising hB hb) t (p.inject 2 u)⟫_ℂ =
        ⟪p.inject 3 v, W⟫_ℂ := by
    dsimp only [W, T]
    simp only [delayFreeConjugate_apply, fastShift_pair_eq p hB hb hCount,
      ← delay_free_adjoint t, adjoint_inner_right]
    rw [← (LowerClock.cut x B 3).adjoint_inner_left, lowerClock_cut_adjoint,
      lowerClock_cut_free, hV, lowerClock_cut_free, hU]
  have hInner : ⟪p.inject 3 v, W⟫_ℂ = sectorInner (cartesian c v) (x.F.wave 3 W) := by
    rw [← inner_conj_symm (p.inject 3 v) W,
      Fields.sector_only_pairing (fockSectorCoordinates x.F)
        (fun m hm => p.others 3 v hv m hm.symm)]
    change conj (sectorInner (x.F.wave 3 W) (x.F.wave 3 (p.inject 3 v))) = _
    rw [Boson.sectorInner_congr EventuallyEq.rfl (p.same 3 v hv),
      sectorInner_symmetrize_right (x.F.valid 3 W) hv.1, sectorInner, sectorInner, ← integral_conj]
    simp only [map_sum, map_mul, starRingEnd_self_apply, mul_comm]
  rw [hUngated, hInner, Boson.sectorInner_congr EventuallyEq.rfl (softRaising_pair_wave p hB hb t hu),
    sectorInner_const_smul_right]

end QG.Scalar.Scattering
