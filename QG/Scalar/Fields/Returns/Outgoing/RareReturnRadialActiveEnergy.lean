import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialCarrierEnergy
import QG.Scalar.Scattering.LowerClock.LowerClockCartesianConjugate

/-! Lab-energy support of the actual active column with untouched spectators. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure
open scoped Classical

namespace QG.Scalar.Fields
open ScalarModel Scattering Canonical.LogMass

open private RestBase SpectatorRest spectatorRestVolume restBaseVolume restAssoc restAssoc_preserving
  spectatorRestWave memLp_spectatorRestWave from QG.Scalar.Scattering.Radial.RadialSpectator
open private lowerClock_restInputLp lowerClock_restActiveMomentum lowerClock_restFullMomentum
  lowerClock_restFullMomentum_quasi from QG.Scalar.Scattering.LowerClock.LowerClockRestInput
open private LowerClockCartesian lowerClock_cartesianMeasure lowerClock_restCoordinates
  lowerClock_restCoordinates_quasi from QG.Scalar.Scattering.LowerClock.LowerClockCartesianReturn
open private lowerClock_restOp_return lowerClock_cartesian_massShell
  from QG.Scalar.Scattering.LowerClock.LowerClockCartesianConjugate
open private lowerClock_freeTotal_append from QG.Scalar.Scattering.LowerClock.LowerClockConjugatePhase

set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c}

/-- The exact active radial column has the same energy separation on
the original Cartesian packets, with unchanged spectator energy. -/
theorem rareReturn_activeRadial_energySeparation (ϑ : Cutoff) {w : ℝ} (hw : WidthValid (some w))
    (m n : ℕ) (a : Spins n) (incoming outgoing : ℝ → Prop)
    (hsep : ∀ a b : ℝ, a ≤ Real.exp 1 * b → b ≤ Real.exp 1 * a →
      outgoing a → incoming b)
    {u : x.H.E} (hu : ∀ᵐ k ∂volume, incoming (freeTotal c.hbar k).1 →
      x.F.wave (2+m+n) u k = 0) :
    ∀ᵐ z : Shell n × Shell (2+m) ∂(volume : Measure (Shell n)).prod volume,
      outgoing (freeTotal c.hbar (Fin.append z.2 z.1)).1 →
        transform ϑ (some w) (spectator x u z.1 a) (c.hbar • z.2) = 0 := by
  let μ := (volume : Measure (Shell n)).prod (restBaseVolume m)
  let P (k : Shell n × RestBase m) := k.2.1
  let S (k : Shell n × RestBase m) := (freeTotal c.hbar k.1).1
  let f := lowerClock_restInputLp ϑ m n u a
  let T := radialProductOperator μ (radialFourierOperator ϑ w)
  have hrest : ∀ᵐ z ∂spectatorRestVolume m n, total z.1.2.2 = (1, 0) :=
    (restAssoc_preserving m n).quasiMeasurePreserving.ae
      (quasiMeasurePreserving_snd.ae (ae_occupationLogMassProduct_restTotal m))
  have hf (i : Spins (2+m)) :
      ∀ᵐ z : SpectatorRest m n ∂spectatorRestVolume m n,
        incoming (radialEnergy ϑ (P z.1) (S z.1) z.2) → f i z = 0 := by
    have ha := (lowerClock_restFullMomentum_quasi c ϑ m n).ae hu
    have hb := (memLp_spectatorRestWave ϑ m n u a i).coeFn_toLp
    filter_upwards [hrest, ha, hb] with z hzrest hz hfz he
    let q := lowerClock_restActiveMomentum ϑ m n z
    have hp : total q = momentumAt ϑ z.1.2.1 z.2 :=
      total_shellAt_momentumAt ϑ z.1.2.2 hzrest z.1.2.1 z.2
    have hE : (freeTotal c.hbar (lowerClock_restFullMomentum c ϑ m n z)).1 =
        radialEnergy ϑ (P z.1) (S z.1) z.2 := by
      change (freeTotal c.hbar (Fin.append (c.hbar⁻¹ • q) z.1.1)).1 = _
      rw [lowerClock_freeTotal_append, hp, Prod.fst_add]
      exact add_comm _ _
    change incoming (freeTotal c.hbar (lowerClock_restFullMomentum c ϑ m n z)).1 →
      x.F.wave (2+m+n) u (lowerClock_restFullMomentum c ϑ m n z) = 0 at hz
    rw [hE] at hz
    have hzero : spectator x u z.1.1 a q = 0 := by
      funext j
      change (jac c q : ℂ) * x.F.wave (2+m+n) u
        (lowerClock_restFullMomentum c ϑ m n z) (Fin.append j a) = 0
      rw [hz he, Pi.zero_apply, mul_zero]
    change f i z = spectatorRestWave ϑ m n u a z i at hfz
    rw [hfz]
    change restWave ϑ z.1.2.1 z.1.2.2 (spectator x u z.1.1 a) z.2 i = 0
    unfold restWave transport
    change _ * (∑ j, _ * spectator x u z.1.1 a q j) = 0
    rw [hzero]
    simp
  have hs (k : Shell n × RestBase m) : 0 ≤ S k :=
    (norm_nonneg _).trans (Boson.freeTotal_mem_cone c.quantum.le k.1)
  have ht : ∀ᵐ z ∂spectatorRestVolume m n,
      ∀ i, outgoing (radialEnergy ϑ (P z.1) (S z.1) z.2) → T (f i) z = 0 :=
    ae_all_iff.mpr fun i => rareReturn_radialProduct_energySeparation ϑ hw P S hs
      incoming outgoing hsep (f i) (hf i)
  filter_upwards [(lowerClock_restCoordinates_quasi c ϑ m n).ae ht,
    lowerClock_restOp_return ϑ hw m n u a, lowerClock_cartesian_massShell c m n]
    with z hz ho hp he
  let q := c.hbar • z.2
  have hq : momentumAt ϑ (total q).2 (logCoordinate ϑ (total q)) = total q :=
    momentumAt_logCoordinate ϑ (total q) (future_total_of_massShell hp)
  have hE' : (freeTotal c.hbar (Fin.append z.2 z.1)).1 = (total q + freeTotal c.hbar z.1).1 := by
    rw [← lowerClock_freeTotal_append c q z.1]
    simp only [q, inv_smul_smul₀ c.quantum.ne']
  have hE : ∀ i, T (f i) (lowerClock_restCoordinates c ϑ m n z) = 0 := by
    intro i
    apply hz i
    change outgoing ((freeTotal c.hbar z.1).1 +
      (momentumAt ϑ (total q).2 (logCoordinate ϑ (total q))).1)
    rw [hq, add_comm, ← Prod.fst_add, ← hE']
    exact he
  rw [← ho, show (fun i => T (f i) (lowerClock_restCoordinates c ϑ m n z)) = 0 from funext hE]
  funext i
  simp [radialReconstruct, transport]

end QG.Scalar.Fields
