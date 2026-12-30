import QG.Scalar.Scattering.Shifts.HardShiftGatedSupport
import QG.Scalar.Scattering.Shifts.HardShiftPairLimits

/-! Exact cancellation of the free spectator phases in the gated
raising pairing. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical Canonical.HardShift

open private append_swap_volume_preserving from QG.Scalar.Scattering.Radial.RadialSpectator
open private hardShift_cartesian_congr from QG.Scalar.Scattering.Shifts.HardShiftDomain
open private symmetrize_ae_congr from QG.Scalar.Scattering.PairComparison.PairLossSupport
open private hardShiftFreeMultiply_congr from QG.Scalar.Scattering.Shifts.HardShiftPairLimits

variable {c : Constants} {x : Realized c} {B : ℝ}

private theorem forward_energy_add (hbar t a b : ℝ) :
    forward hbar t (a+b) = forward hbar t a * forward hbar t b := by
  unfold forward
  rw [← Complex.exp_add]
  push_cast
  ring_nf

private theorem forward_conj_neg (hbar t e : ℝ) :
    conj (forward hbar t e) = forward hbar (-t) e := by
  unfold forward
  rw [← Complex.exp_conj]
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring_nf

private theorem forward_conj_mul (hbar t e : ℝ) :
    conj (forward hbar t e) * forward hbar t e = 1 := by
  rw [forward_conj_neg]
  unfold forward
  rw [← Complex.exp_add]
  rw [← Complex.exp_zero]
  congr 1
  push_cast
  ring

private theorem hardShift_spectator_free {r n : ℕ} (v : x.H.E) (a : Spins n) (t : ℝ) :
    ∀ᵐ k : Shell n ∂volume, spectator (r := r) x (x.F.free t v) k a =ᵐ[volume]
      forward c.hbar t (freeTotal c.hbar k).1 •
        hardShiftFreeMultiply c t (spectator (r := r) x v k a) := by
  have hscale : Measure.QuasiMeasurePreserving
      (fun z : Shell n × Shell r => (z.1,c.hbar⁻¹ • z.2))
      ((volume : Measure (Shell n)).prod volume) ((volume : Measure (Shell n)).prod volume) :=
    MeasureTheory.QuasiMeasurePreserving.prodMap (MeasurePreserving.id _).quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul _ (inv_ne_zero c.quantum.ne'))
  have hq := (append_swap_volume_preserving r n).quasiMeasurePreserving.comp hscale
  apply Measure.ae_ae_of_ae_prod
    (p := fun z : Shell n × Shell r =>
      spectator (r := r) x (x.F.free t v) z.1 a z.2 =
        (forward c.hbar t (freeTotal c.hbar z.1).1 •
          hardShiftFreeMultiply c t (spectator (r := r) x v z.1 a)) z.2)
  filter_upwards [hq.ae (fock_energy_bounded_wave x.F (forwardBB c.hbar t) (r+n) v)]
    with z hz
  change x.F.wave (r+n) (x.F.free t v) (Fin.append (c.hbar⁻¹ • z.2) z.1) =
      forward c.hbar t (freeTotal c.hbar (Fin.append (c.hbar⁻¹ • z.2) z.1)).1 •
        x.F.wave (r+n) v (Fin.append (c.hbar⁻¹ • z.2) z.1) at hz
  have happend : c.hbar • Fin.append (c.hbar⁻¹ • z.2) z.1 =
      Fin.append z.2 (c.hbar • z.1) := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [Pi.smul_apply, Fin.append_left, smul_smul, mul_inv_cancel₀ c.quantum.ne', one_smul]
    · simp only [Pi.smul_apply, Fin.append_right]
  funext i
  simp only [spectator, invariant, hz, hardShiftFreeMultiply, Pi.smul_apply, smul_eq_mul,
    freeTotal_eq_total c, happend, total_append, Prod.fst_add, forward_energy_add]
  ring

private theorem sectorInner_free_marked (hB : 0 < B) (hsmall : B ≤ c.mass/2)
    (t : ℝ) (U : Sector 2) (V : Sector 3) :
    sectorInner (cartesian c (hardShiftFreeMultiply c t V))
      (cartesian c (marked (hardShiftData c hB hsmall) (hardShiftFreeMultiply c t U))) =
      sectorInner (cartesian c V) (cartesian c (hardShiftFreeMarked c B c.mass t U)) := by
  simp only [hardShiftFreeMarked_eq_conjugate c hB hsmall, sectorInner]
  congr 1
  funext k
  apply Finset.sum_congr rfl
  intro i _
  simp only [cartesian, hardShiftFreeMultiply, mul_div_assoc, map_mul, forward_conj_neg]
  ring

private theorem lowerClock_shiftPair_free (hB : 0 < B) (hsmall : B ≤ c.mass/2)
    (n : ℕ) (u v : x.H.E) (a : Spins n) (t : ℝ) (S : Shell n → Sector 2)
    (hS : ∀ᵐ k : Shell n ∂volume, spectator (r := 2) x u k a =ᵐ[volume] S k)
    (hm : ∀ᵐ k : Shell n ∂volume, ∀ i : Spins 3,
      MemLp (fun p => cartesian c (marked (hardShiftData c hB hsmall)
        (hardShiftFreeMultiply c t (S k))) p i) 2 volume) :
    ∀ᵐ k : Shell n ∂volume,
      LowerClock.shiftPair (hardShiftData c hB hsmall)
        (spectator x (x.F.free t u) k a) (spectator x (x.F.free t v) k a) =
      (Real.sqrt 3 : ℂ) * sectorInner (cartesian c (spectator x v k a))
        (cartesian c (hardShiftFreeMarked c B c.mass t (S k))) := by
  let d := hardShiftData c hB hsmall
  filter_upwards [hardShift_spectator_free (r := 2) u a t,
    hardShift_spectator_free (r := 3) v a t,
    spectator_cartesian_symmetric 3 n (x.F.free t v) a,hS,hm] with k hu hv hs hUk hM
  let q := forward c.hbar t (freeTotal c.hbar k).1
  let U := hardShiftFreeMultiply c t (S k)
  let V := hardShiftFreeMultiply c t (spectator (r := 3) x v k a)
  have hU : spectator (r := 2) x (x.F.free t u) k a =ᵐ[sectorMeasure 2] q • U := by
    have ha : sectorMeasure 2 ≪ (volume : Measure (Shell 2)) := withDensity_absolutelyContinuous _ _
    exact EventuallyEq.trans (ha.ae_le hu) ((hardShiftFreeMultiply_congr hUk t).const_smul q)
  have hg : cartesian c (marked d (spectator x (x.F.free t u) k a)) =ᵐ[volume]
      q • cartesian c (marked d U) := by
    rw [← show cartesian c (q • marked d U) = q • cartesian c (marked d U) from by
      funext p i
      simp only [cartesian, Pi.smul_apply, smul_eq_mul, mul_div_assoc]]
    exact hardShift_cartesian_congr c (EventuallyEq.trans (marked_congr d hU)
      (Eventually.of_forall (congrFun (hardShiftMarked_smul c d U q))))
  have hh : cartesian c (spectator (r := 3) x (x.F.free t v) k a) =ᵐ[volume] q • cartesian c V := by
    have hv' := hardShift_cartesian_congr c hv
    filter_upwards [hv'] with p hp
    rw [hp]
    funext i
    simp only [q, V, cartesian, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
  have hL (i : Spins 3) : MemLp (fun p => (q • cartesian c (marked d U)) p i) 2 volume :=
    (hM i).const_smul q
  change sectorInner _ (cartesian c (raise d _)) = _
  rw [hardShift_cartesian_raise, sectorInner_const_smul_right,
    Boson.sectorInner_congr EventuallyEq.rfl (symmetrize_ae_congr hg),
    sectorInner_symmetrize_right hs hL, Boson.sectorInner_congr hh EventuallyEq.rfl]
  congr 1
  rw [← sectorInner_free_marked hB hsmall t]
  unfold sectorInner
  congr 1
  funext p
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  calc
    _ = (conj q * q) * (conj (cartesian c V p i) * cartesian c (marked d U) p i) := by ring
    _ = _ := by rw [forward_conj_mul, one_mul]

end QG.Scalar.Scattering
