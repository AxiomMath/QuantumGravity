import QG.Scalar.Scattering.Radial.OccupationRadialCarrier
import QG.Scalar.Scattering.Radial.RadialTimedActiveEntry
import QG.Scalar.Scattering.PairComparison.PairLossSupport
import QG.Scalar.Scattering.Gram
import QG.Scalar.Scattering.Collision.Occupation.Triple

/-! The fixed-width strong radial limit on a physical sector at both time ends. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel hiding transform
open Canonical.LogMass Recognition

open private symmetrize_ae_eq from QG.Scalar.Scattering.PairComparison.PairLossSupport
open private ae_invariant_congr from QG.Scalar.Scattering.Radial.OccupationRestWaveLp
open private ordered_of_ae_eq from QG.Scalar.Scattering.Radial.OccupationRadialValid

private theorem fastRadial_free_cancel {c : Constants} {x : Realized c} (t : ℝ) (v : x.H.E) :
    x.F.free t (x.F.free (-t) v) = v := by
  simp only [Fock.free, forwardWave]
  rw [boundedMul x.F.energy (waveBB _) (waveBB _), ← waveAdd,
    show -t / c.hbar + -(-t) / c.hbar = 0 by ring, waveZero, boundedOne]

private theorem fastRadial_lab_phase (c : Constants) (t e : ℝ) :
    forward c.hbar (c.hbar * t) e = cis (-(t * e)) := by
  unfold forward cis
  rw [mul_assoc, mul_comm c.hbar, mul_div_cancel_right₀ _ c.quantum.ne', Complex.ofReal_neg]
  rw [mul_neg, neg_mul]

private theorem fastRadial_lab_wave {c : Constants} {x : Realized c} {n : ℕ}
    {v : x.H.E} {u : Sector n} (hv : x.F.wave n v =ᵐ[volume] cartesian c u) (t : ℝ) :
    x.F.wave n (x.F.free (c.hbar * t) v) =ᵐ[volume] cartesian c (labTimedSector t u) := by
  filter_upwards [fock_energy_bounded_wave x.F (forwardBB c.hbar (c.hbar * t)) n v, hv]
    with k hk hu
  change x.F.wave n (x.F.free (c.hbar * t) v) k =
    forward c.hbar (c.hbar * t) (freeTotal c.hbar k).1 • x.F.wave n v k at hk
  rw [hk, hu, fastRadial_lab_phase c, freeTotal_eq_total c]
  funext i
  simp only [cartesian, labTimedSector, Pi.smul_apply, smul_eq_mul, mul_div_assoc]

/-- The residual in a single symmetric Cartesian occupation tends to zero
with the physical laboratory clock and the sign of the selected end. -/
theorem timedActiveRadialResidual_fixed {c : Constants} {x : Realized c}
    (p : Packets x) (ϑ : Cutoff) {w : ℝ} (hw : WidthValid (some w)) {n : ℕ} (hn : 2 ≤ n)
    {u : Sector n} (hu : SymmetricSector (cartesian c u)) (out : Bool) :
    Tendsto (fun t => normSector (cartesian c
      (timedActiveRadialResidual ϑ (some w) t (if out then Complex.I else -Complex.I) u)))
      (times out) (𝓝 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  let v := p.inject (2 + m) u
  let z : ℂ := if out then Complex.I else -Complex.I
  let s (t : ℝ) := c.hbar * t
  let T := occupationRadialCarrier x ϑ (fun _ => some w) (fun _ => hw)
  let U (t : ℝ) := x.F.free (s t) v
  let d (t : ℝ) := x.F.free (-(s t)) (T.op (U t)) - z • v
  have hOrd : Ordered (cartesian c u) := ⟨hu.1, hu.2.2⟩
  have hInitial : x.F.wave (2 + m) v =ᵐ[volume] cartesian c u :=
    (p.same (2 + m) u hOrd).trans (symmetrize_ae_eq hu)
  have hProj : fockHighCountProjection x.F v = v := by
    apply wave_extensionality x.F
    intro j
    by_cases hj : 2 ≤ j
    · exact fockHighCountProjection_wave_high x.F hj v
    · exact (fockHighCountProjection_wave_low x.F (Nat.lt_of_not_ge hj) v).trans
        ((p.others (2 + m) u hOrd j (by omega)).symm)
  have hScale : Tendsto s (times out) (times out) := by
    cases out
    · exact (tendsto_const_mul_atBot_of_pos c.quantum).mpr tendsto_id
    · exact (tendsto_const_mul_atTop_of_pos c.quantum).mpr tendsto_id
  have hLim := (occupationRadialCarrier_tendsto x ϑ (fun _ => some w) (fun _ => hw) out v).comp hScale
  change Tendsto (fun t => x.F.free (-(s t)) (T.op (U t))) (times out)
    (𝓝 (z • fockHighCountProjection x.F v)) at hLim
  rw [hProj] at hLim
  have hNormLim : Tendsto (fun t => ‖d t‖) (times out) (𝓝 0) := by
    simpa only [d, dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hLim
  refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun t => ?_) hNormLim
  have hTimed : x.F.wave (2 + m) (U t) =ᵐ[volume] cartesian c (labTimedSector t u) :=
    fastRadial_lab_wave hInitial t
  have hTimedOrdered : Ordered (cartesian c (labTimedSector t u)) :=
    ordered_of_ae_eq ⟨(x.F.valid _ _).1, (x.F.valid _ _).2.2⟩ hTimed
  have hOutput : x.F.wave (2 + m) (T.op (U t)) =ᵐ[volume]
      cartesian c (transform ϑ (some w) (labTimedSector t u)) := by
    refine (T.wave _ _).trans (occupationRadialTransform_congr c ϑ hw
      (ordered_cartesian_invariant_fock_wave c x.F m (U t)) hTimedOrdered ?_)
    exact (ae_invariant_congr c m hTimed).trans (ae_invariant_cartesian c m _)
  have hRestore : x.F.free (s t) (d t) = T.op (U t) - z • U t := by
    dsimp only [d, U]
    rw [map_sub, map_smul, fastRadial_free_cancel]
  have hCart : cartesian c (timedActiveRadialResidual ϑ (some w) t z u) =
      cartesian c (transform ϑ (some w) (labTimedSector t u)) -
        z • cartesian c (labTimedSector t u) := by
    funext k i
    simp only [timedActiveRadialResidual, cartesian, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, sub_div, mul_div_assoc]
  have hResidual : x.F.wave (2 + m) (x.F.free (s t) (d t)) =ᵐ[volume]
      cartesian c (timedActiveRadialResidual ϑ (some w) t z u) := by
    rw [hRestore, hCart]
    let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
    exact (fock_wave_sub x.F _ _ _).trans
      (hOutput.sub ((S.wave_smul (2 + m) z (U t)).trans (hTimed.const_smul z)))
  change normSector (cartesian c (timedActiveRadialResidual ϑ (some w) t z u)) ≤ ‖d t‖
  rw [normSector, ← Boson.sectorInner_congr hResidual hResidual, ← free_norm (s t) (d t)]
  exact (Real.sqrt_le_sqrt (sectorInner_le_norm x (2 + m) _)).trans_eq
    (Real.sqrt_sq (norm_nonneg _))

end QG.Scalar.Scattering
