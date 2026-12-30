import QG.Scalar.Scattering.Shifts.HardShiftSectionAction
import QG.Scalar.Scattering.PairComparison.PairLossSupport
import QG.Scalar.Scattering.LowerClock.LiftCoreForm
import QG.Canonical.LowerClock

/-! The canonical Fock hard-shift entries descend to the Cartesian
sector classes and have the complex linearities of the raising block. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical Canonical.HardShift

open private hardShift_cartesian_congr from QG.Scalar.Scattering.Shifts.HardShiftDomain
open private symmetrize_ae_congr from QG.Scalar.Scattering.PairComparison.PairLossSupport
open private spectator_congr_wave spectator_add spectator_smul from QG.Scalar.Scattering.LowerClock.LiftCoreForm

variable {c : Constants} {x : Realized c} {B : ℝ}

private theorem sectorMeasure_ac_volume (r : ℕ) :
    sectorMeasure r ≪ (volume : Measure (Shell r)) :=
  withDensity_absolutelyContinuous _ _

private theorem sectorInner_add_right_of_memLp {n : ℕ} {u v w : Sector n}
    (hu : ∀ i, MemLp (fun z => u z i) 2 volume)
    (hv : ∀ i, MemLp (fun z => v z i) 2 volume)
    (hw : ∀ i, MemLp (fun z => w z i) 2 volume) :
    sectorInner u (v+w) = sectorInner u v + sectorInner u w := by
  have h (f : Sector n) (hf : ∀ i, MemLp (fun z => f z i) 2 volume) :
      Integrable (fun z => ∑ i, conj (u z i) * f z i) :=
    integrable_finsetSum _ fun i _ => (hu i).star.integrable_mul (hf i)
  simp only [sectorInner, Pi.add_apply, mul_add, Finset.sum_add_distrib, integral_add (h v hv) (h w hw)]

private theorem sectorInner_add_left_of_memLp {n : ℕ} {u v w : Sector n}
    (hu : ∀ i, MemLp (fun z => u z i) 2 volume)
    (hv : ∀ i, MemLp (fun z => v z i) 2 volume)
    (hw : ∀ i, MemLp (fun z => w z i) 2 volume) :
    sectorInner (u+v) w = sectorInner u w + sectorInner v w := by
  have h (f : Sector n) (hf : ∀ i, MemLp (fun z => f z i) 2 volume) :
      Integrable (fun z => ∑ i, conj (f z i) * w z i) :=
    integrable_finsetSum _ fun i _ => (hf i).star.integrable_mul (hw i)
  simp only [sectorInner, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib,
    integral_add (h u hu) (h v hv)]

theorem lowerClock_shiftPair_congr (d : Data c B) {u u' : Sector 2} {v v' : Sector 3}
    (hu : u =ᵐ[volume] u') (hv : v =ᵐ[volume] v') :
    LowerClock.shiftPair d u v = LowerClock.shiftPair d u' v' :=
  Boson.sectorInner_congr (hardShift_cartesian_congr c hv)
    (hardShift_cartesian_congr c (raise_congr d ((sectorMeasure_ac_volume 2).ae_le hu)))

private theorem cartesian_add_sector {n : ℕ} (v w : Sector n) :
    cartesian c (v + w) = cartesian c v + cartesian c w := by
  ext p i
  simp [cartesian, add_div]

private theorem cartesian_smul_sector {n : ℕ} (a : ℂ) (w : Sector n) :
    cartesian c (a • w) = a • cartesian c w := by
  ext p i
  simp [cartesian, mul_div_assoc]

theorem lowerClock_shiftPair_add_left (hB : 0 < B) (hsmall : B ≤ c.mass/2)
    {u w : Sector 2} {v : Sector 3}
    (hu : Domain (hardShiftData c hB hsmall) u) (hw : Domain (hardShiftData c hB hsmall) w)
    (hv : SymmetricSector (cartesian c v)) :
    LowerClock.shiftPair (hardShiftData c hB hsmall) (u+w) v =
      LowerClock.shiftPair (hardShiftData c hB hsmall) u v +
      LowerClock.shiftPair (hardShiftData c hB hsmall) w v := by
  let d := hardShiftData c hB hsmall
  have hs : cartesian c (raise d (u+w)) =ᵐ[volume]
      cartesian c (raise d u) + cartesian c (raise d w) := by
    simp only [hardShift_cartesian_raise]
    have h := (symmetrize_ae_congr (hardShift_cartesian_congr c
      (hardShiftMarked_add_ae c hB hsmall hu hw))).const_smul (Real.sqrt 3 : ℂ)
    have he {n : ℕ} (f g : Sector n) : symmetrize (cartesian c (f+g)) =
        symmetrize (cartesian c f) + symmetrize (cartesian c g) := by
      ext k i
      simp [symmetrize, cartesian, add_div, Finset.sum_add_distrib]
    rw [he, smul_add] at h
    exact h
  unfold LowerClock.shiftPair
  rw [Boson.sectorInner_congr EventuallyEq.rfl hs]
  exact sectorInner_add_right_of_memLp hv.1 hu.2.2.1 hw.2.2.1

theorem lowerClock_shiftPair_add_right (d : Data c B) {u : Sector 2} {v w : Sector 3}
    (hu : Domain d u) (hv : SymmetricSector (cartesian c v)) (hw : SymmetricSector (cartesian c w)) :
    LowerClock.shiftPair d u (v+w) = LowerClock.shiftPair d u v + LowerClock.shiftPair d u w := by
  unfold LowerClock.shiftPair
  rw [cartesian_add_sector]
  exact sectorInner_add_left_of_memLp hv.1 hw.1 hu.2.2.1

theorem lowerClock_shiftPair_smul_left (d : Data c B) (u : Sector 2) (v : Sector 3) (a : ℂ) :
    LowerClock.shiftPair d (a • u) v = a * LowerClock.shiftPair d u v := by
  have he : cartesian c (raise d (a • u)) = a • cartesian c (raise d u) := by
    simp only [hardShift_cartesian_raise, hardShiftMarked_smul, cartesian_smul_sector]
    ext k i
    simp only [symmetrize, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]
    ring
  simp only [LowerClock.shiftPair, he, sectorInner, Pi.smul_apply, smul_eq_mul,
    mul_left_comm _ a, ← Finset.mul_sum, integral_const_mul]

theorem lowerClock_shiftPair_smul_right (d : Data c B) (u : Sector 2) (v : Sector 3) (a : ℂ) :
    LowerClock.shiftPair d u (a • v) = conj a * LowerClock.shiftPair d u v := by
  simp only [LowerClock.shiftPair, cartesian_smul_sector, sectorInner, Pi.smul_apply, smul_eq_mul,
    map_mul, mul_assoc, ← Finset.mul_sum, integral_const_mul]

private theorem spectator_ae_of_wave_eq {r n : ℕ} {u v : x.H.E}
    (h : x.F.wave (r+n) u =ᵐ[volume] x.F.wave (r+n) v) (a : Spins n) :
    ∀ᵐ k : Shell n ∂volume, spectator (r := r) x u k a =ᵐ[volume] spectator x v k a :=
  spectator_congr_wave (fun x _ => x) (fun _ _ _ => rfl) u v v h a

theorem lowerClock_shiftLift_congr (d : Data c B) (n : ℕ) {u u' v v' : x.H.E}
    (hu : x.F.wave (2+n) u =ᵐ[volume] x.F.wave (2+n) u')
    (hv : x.F.wave (3+n) v =ᵐ[volume] x.F.wave (3+n) v') :
    RadialForms.lifted x (LowerClock.shiftPair d) n u v =
      RadialForms.lifted x (LowerClock.shiftPair d) n u' v' := by
  unfold RadialForms.lifted
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply integral_congr_ae
  filter_upwards [spectator_ae_of_wave_eq hu a, spectator_ae_of_wave_eq hv a]
    with k hk hl
  exact lowerClock_shiftPair_congr d hk hl

end QG.Scalar.Scattering
