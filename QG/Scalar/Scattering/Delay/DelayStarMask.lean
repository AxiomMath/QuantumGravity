import QG.Scalar.Scattering.Delay.DelayMaskedQuartic
import QG.Scalar.Scattering.Delay.ActiveRadialPairing

/-! Active masks in the Cartesian and principal-value domains of the original star pulse. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Classical

namespace QG.Scalar.Scattering

open ScalarModel Canonical.RadialDelay Canonical.LogMass

variable {c : Constants} {x : Realized c}

private def activeCartesianSet (c : Constants) (W : Windows) (n : ℕ) : Set (Shell 2) :=
  {p | Q₂ c W n (c.hbar • p)}

private theorem activeCartesianSet_measurable (c : Constants) (W : Windows) (n : ℕ) :
    MeasurableSet (activeCartesianSet c W n) :=
  (measurableSet_delayActivePair c W n).preimage (measurable_const_smul c.hbar)

/-- The active mask commutes with the invariant-to-Cartesian normalization. -/
theorem delayRestrictPair_cartesian (c : Constants) (W : Windows) (n : ℕ) (u : Sector 2) :
    cartesian c (restrictPair c W n u) =
      (activeCartesianSet c W n).indicator (cartesian c u) := by
  funext k i
  by_cases h : Q₂ c W n (c.hbar • k) <;>
    simp [cartesian, restrictPair, activeCartesianSet, Set.indicator, h]

private theorem delayRestrictPair_ordered (c : Constants) (W : Windows) (n : ℕ)
    {u : Sector 2} (hu : Ordered (cartesian c u)) :
    Ordered (cartesian c (restrictPair c W n u)) := by
  rw [delayRestrictPair_cartesian]
  refine ⟨fun i => ?_, ?_⟩
  · have h : (fun k => ((activeCartesianSet c W n).indicator (cartesian c u)) k i) =
        (activeCartesianSet c W n).indicator (fun k => cartesian c u k i) := by
      funext k
      by_cases hk : k ∈ activeCartesianSet c W n <;> simp [Set.indicator, hk]
    rw [h]
    exact (hu.1 i).indicator (activeCartesianSet_measurable c W n).nullMeasurableSet
  · filter_upwards [hu.2] with k hk i j
    by_cases hs : k ∈ activeCartesianSet c W n
    · simpa [Set.indicator, hs] using hk i j
    · simpa [Set.indicator, hs, Pi.zero_def] using Boson.screen_zero (k j)

/-- At almost every physical spectator, the actual active masked packet is
in the exact ordered and principal-value domains of the star transform. -/
theorem delayMaskedSpectator_star_domain (W : Windows) (ϑ : Cutoff) (n : ℕ)
    (v : x.H.E) (a : Spins n) :
    ∀ᵐ k : Shell n ∂volume,
      let u := restrictPair c W (2+n) (spectator x v k a)
      Ordered (cartesian c u) ∧ HasPrincipalValue c ϑ none u := by
  filter_upwards [spectator_cartesian_ordered (x := x) 2 n v a] with k hk
  dsimp only
  let u : Sector (2+0) := restrictPair c W (2+n) (spectator (r := 2) x v k a)
  change Ordered (cartesian c u) ∧ HasPrincipalValue c ϑ none u
  have hu : Ordered (cartesian c u) :=
    delayRestrictPair_ordered c W (2+n) (u := spectator (r := 2) x v k a) hk
  refine ⟨hu, ?_⟩
  exact (occupationRadialProduct_principal c ϑ (width := none) trivial (n := 0) u
    (memLp_occupationRestWave_of_ordered c ϑ 0 (u := u) hu)).1

open private SpectatorRest spectatorRestVolume spectatorRestWave memLp_spectatorRestWave
  from QG.Scalar.Scattering.Radial.RadialSpectator

/-- The active mask in spectator, spatial total, rest angle and log-mass
coordinates. All spectator coordinates keep Cartesian Lebesgue measure. -/
private def activeRestSet (c : Constants) (ϑ : Cutoff) (W : Windows) (n : ℕ) :
    Set (SpectatorRest 0 n) :=
  {z | Q₂ c W (2+n) (shellAt z.1.2.2 (massAt ϑ z.2) (momentumAt ϑ z.1.2.1 z.2))}

private theorem activeRestSet_measurable (c : Constants) (ϑ : Cutoff) (W : Windows) (n : ℕ) :
    MeasurableSet (activeRestSet c ϑ W n) := by
  apply (measurableSet_delayActivePair c W (2+n)).preimage
  change Measurable (fun z : SpectatorRest 0 n =>
    occupationLogMassShell ϑ (n := 0) (z.1.2, z.2))
  exact (measurable_occupationLogMassShell ϑ 0).comp
    (measurable_fst.snd.prodMk measurable_snd)

/-- Exact masked active input in the product chart, with Cartesian spectators. -/
def delayMaskedSpectatorRestWave (ϑ : Cutoff) (W : Windows) (n : ℕ) (v : x.H.E)
    (a : Spins n) (z : SpectatorRest 0 n) (i : Spins 2) : ℂ :=
  restWave ϑ z.1.2.1 z.1.2.2
    (restrictPair c W (2+n) (spectator x v z.1.1 a)) z.2 i

private theorem delayMaskedSpectatorRestWave_indicator (ϑ : Cutoff) (W : Windows) (n : ℕ)
    (v : x.H.E) (a : Spins n) (i : Spins 2) :
    (fun z => delayMaskedSpectatorRestWave ϑ W n v a z i) =
      (activeRestSet c ϑ W n).indicator (fun z => spectatorRestWave ϑ 0 n v a z i) := by
  funext z
  change _ = (if Q₂ c W (2+n)
    (shellAt z.1.2.2 (massAt ϑ z.2) (momentumAt ϑ z.1.2.1 z.2)) then
      spectatorRestWave ϑ 0 n v a z i else 0)
  by_cases hz : Q₂ c W (2+n)
    (shellAt z.1.2.2 (massAt ϑ z.2) (momentumAt ϑ z.1.2.1 z.2))
  · have he : restrictPair c W (2+n) (spectator x v z.1.1 a)
        (shellAt z.1.2.2 (massAt ϑ z.2) (momentumAt ϑ z.1.2.1 z.2)) =
      spectator x v z.1.1 a (shellAt z.1.2.2 (massAt ϑ z.2) (momentumAt ϑ z.1.2.1 z.2)) := by
      funext j
      simp only [restrictPair, hz, ite_true]
    simp only [hz, ite_true, delayMaskedSpectatorRestWave, spectatorRestWave, restWave, he]
  · simp [hz, delayMaskedSpectatorRestWave, restWave, restrictPair, transport]

/-- Every masked active spin input is square integrable in the exact joint
rest chart, with its physical half density and all Cartesian spectators. -/
theorem delayMaskedSpectatorRestWave_memLp (ϑ : Cutoff) (W : Windows) (n : ℕ)
    (v : x.H.E) (a : Spins n) (i : Spins 2) :
    MemLp (fun z => delayMaskedSpectatorRestWave ϑ W n v a z i) 2 (spectatorRestVolume 0 n) := by
  rw [delayMaskedSpectatorRestWave_indicator]
  exact (memLp_spectatorRestWave ϑ 0 n v a i).indicator
    (activeRestSet_measurable c ϑ W n).nullMeasurableSet

end QG.Scalar.Scattering
