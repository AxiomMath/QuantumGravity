import QG.Scalar.Scattering.Radial.RadialPhysicalSobolev
import QG.Scalar.Scattering.SoftLimits.Packets.FastTrialCut
import QG.Scalar.Scattering.Clustering.NoSpectators
import QG.Scalar.Scattering.Radial.OccupationRestWaveLp

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

open private append_empty from QG.Scalar.Scattering.Clustering.NoSpectators
open private symmetrize_rescalePacket from QG.Scalar.Scattering.SoftLimits.Packets.BracketScale
open private fastTimed_cartesian_symmetrize from QG.Scalar.Scattering.SoftLimits.Packets.FastTimedNorm
open private ae_invariant_congr ae_occupationRestWave_congr
  from QG.Scalar.Scattering.Radial.OccupationRestWaveLp

/-- The zero-spectator radial section of the uncut trial is represented by
the rest wave of its dilated Bose-symmetrized packet. -/
theorem late_trial_section {c : Constants} {x : Realized c} (p : Packets x)
    (ϑ : Cutoff) {m : ℕ} {a : ℝ} (ha : 0 < a) {u : Sector (2+m)}
    (hu : Ordered (cartesian c u)) (s : Spins 0) (i : Spins (2+m)) :
    ∀ᵐ z ∂activeSpectatorRestMeasure m 0,
      ⇑(radialSection (activeSpectatorRestHalfDensity ϑ m 0 (p.trial a u) s i) z) =ᵐ[volume]
        fun y => restWave ϑ z.2.1 z.2.2 (rescalePacket a (symmetrize u)) y i := by
  let v := rescalePacket a (symmetrize u)
  let f := x.F.wave (2+m) (p.trial a u)
  have hCommute : symmetrize (rescalePacket a u) = v :=
    funext fun k => funext (symmetrize_rescalePacket a u k)
  have hWave : f =ᵐ[volume] cartesian c v := by
    rw [← hCommute, fastTimed_cartesian_symmetrize]
    exact p.same (2+m) _ (ordered_rescale c a ha u hu)
  have hInvariant : invariant c f =ᵐ[occupationPacketMeasure m] v :=
    (ae_invariant_congr c m hWave).trans (ae_invariant_cartesian c m v)
  have hRest :
      ∀ᵐ z ∂activeSpectatorRestMeasure m 0, ∀ᵐ y ∂volume,
        restWave ϑ z.2.1 z.2.2 (invariant c f) y i = restWave ϑ z.2.1 z.2.2 v y i := by
    let : IsFiniteMeasure (occupationRestMeasure m) := finite_occupationRestMeasure m
    let : SFinite ((volume : Measure Space3).prod (occupationRestMeasure m)) :=
      Measure.prod.instSFinite
    unfold activeSpectatorRestMeasure
    exact Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ae_eq_curry_of_prod
      ((ae_occupationRestWave_congr ϑ m hInvariant).mono fun _ h => congrFun h i))
  let U := activeSpectatorRestHalfDensity ϑ m 0 (p.trial a u) s i
  have hRaw := Measure.ae_ae_eq_curry_of_prod
    (activeSpectatorRestHalfDensity_ae ϑ m 0 (p.trial a u) s i)
  filter_upwards [ae_radialSection_coe (Lp.memLp U), hRaw, hRest] with z hz hRaw hRest
  simp only [spectator, append_empty] at hRaw
  exact hz.trans (hRaw.trans hRest)

end QG.Scalar.Scattering
