import QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit
import QG.Boson.FreeFlight
import QG.Scalar.Fields.Transfers.MovingOrderedWaitGraph
import QG.Scalar.Scattering.Radial.OccupationRadialPhase

/-! The all-occupation physical soft–hard split for the collision,
with exact free flight in each factor. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Witness
open QG.Scalar.Records (swapLegs)
open private outsideHilbert frequencySplit_exists bandJoin bandJoin_valid maskedCoherent
  maskedCoherent_total maskedCoherent_val from QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit
open private sharpOffBand_projection_expVec amplitude_offBand
  from QG.Scalar.Fields.Returns.Sharp.SharpReturnBandProjection
open private fockCoordinates from QG.Scalar.Scattering.Radial.OccupationRadialPhase

variable {H : Hilbert} {h₀ : ℝ} (F : Fock H h₀)

/-- The strict soft side of the original collision cut. Its complement
contains the hard endpoint. -/
def movingOrderedWait_softBand (h r : ℝ) : Set Space3 :=
  {k | h * ‖k‖ < r ^ (-(1/3) : ℝ)}

theorem movingOrderedWait_softBand_measurable (h r : ℝ) :
    MeasurableSet (movingOrderedWait_softBand h r) :=
  measurableSet_lt (measurable_norm.const_mul h) measurable_const

abbrev movingOrderedWaitHardSpace (h r : ℝ) : Hilbert :=
  outsideHilbert (fockCoordinates F) (movingOrderedWait_softBand h r)

abbrev movingOrderedWaitSoftSpace (h r : ℝ) : Hilbert :=
  outsideHilbert (fockCoordinates F) (movingOrderedWait_softBand h r)ᶜ

/-- The physical collision split on the original Hilbert space, using
all occupations on both sides. -/
def movingOrderedWait_frequencySplit (h r : ℝ) :
    Split (movingOrderedWaitHardSpace F h r) (movingOrderedWaitSoftSpace F h r) H :=
  (frequencySplit_exists (fockCoordinates F) (movingOrderedWait_softBand_measurable h r)).choose

private theorem fockCoordinates_expVec {f : Amp} (hf : Amplitude f) :
    (fockCoordinates F).expVec f = F.expVec f := by
  apply (fockCoordinates F).ext
  intro n
  exact ((fockCoordinates F).exponential hf n).trans (F.exponential f hf n).symm

private theorem fockCoordinates_free (t : ℝ) (v : H.E) :
    ((fockCoordinates F).fock h₀).free t v = F.free t v := by
  apply (fockCoordinates F).ext
  intro n
  exact Filter.EventuallyEq.trans
    (fock_energy_bounded_wave ((fockCoordinates F).fock h₀) (forwardBB h₀ t) n v)
    (Filter.EventuallyEq.symm (fock_energy_bounded_wave F (forwardBB h₀ t) n v))

private theorem movingOrderedWait_original_free_coherent (hh₀ : 0 < h₀) (t : ℝ)
    {f : Amp} (hf : Amplitude f) :
    F.free t ((fockCoordinates F).expVec f) = (fockCoordinates F).expVec (freeFlight t f) := by
  rw [← fockCoordinates_free F]
  exact (fockCoordinates F).onFreeFlight hh₀ t hf

private theorem movingOrderedWait_flight_mask (t : ℝ) (V : Set Space3) (f : Amp) :
    freeFlight t (V.indicator f) = V.indicator (freeFlight t f) := by
  funext k i
  by_cases hk : k ∈ V <;> simp [freeFlight, hk]

private theorem movingOrderedWait_flight_join (t : ℝ) (V : Set Space3) (f g : Amp) :
    freeFlight t (bandJoin V f g) = bandJoin V (freeFlight t f) (freeFlight t g) := by
  funext k a
  by_cases hk : k ∈ V <;> simp [bandJoin, freeFlight, hk]

/-- The two native factors add their corresponding masked amplitudes
on coherent vectors of the original Fock space. -/
theorem movingOrderedWait_frequencySplit_coherent (h r : ℝ) (f g : ValidAmp) :
    (movingOrderedWait_frequencySplit F h r).pair
      (maskedCoherent (fockCoordinates F) (movingOrderedWait_softBand h r) f)
      (maskedCoherent (fockCoordinates F) (movingOrderedWait_softBand h r)ᶜ g) =
    F.expVec ((movingOrderedWait_softBand h r)ᶜ.indicator (f : Amp) +
      (movingOrderedWait_softBand h r).indicator (g : Amp)) := by
  let E := movingOrderedWait_softBand h r
  have hE := movingOrderedWait_softBand_measurable h r
  exact ((frequencySplit_exists (fockCoordinates F) hE).choose_spec f g).trans
    (fockCoordinates_expVec F (bandJoin_valid hE f g))

private theorem movingOrderedWait_bandProjection_free (hh₀ : 0 < h₀) (t : ℝ)
    {V : Set Space3} (hV : MeasurableSet V) :
    Commute (sharpOffBand (fockCoordinates F) V).starProjection (F.free t : Op H) := by
  let S := fockCoordinates F
  let Q := (sharpOffBand S V).starProjection
  let U : Op H := F.free t
  change Q.comp U = U.comp Q
  apply onTotal S.total
  rintro ⟨f,hf⟩
  change (sharpOffBand (fockCoordinates F) V).starProjection
    (F.free t ((fockCoordinates F).expVec f)) =
    F.free t ((sharpOffBand (fockCoordinates F) V).starProjection ((fockCoordinates F).expVec f))
  rw [movingOrderedWait_original_free_coherent F hh₀ t hf,
    sharpOffBand_projection_expVec _ hV hf,
    sharpOffBand_projection_expVec _ hV (freeFlight_valid t hf),
    movingOrderedWait_original_free_coherent F hh₀ t (amplitude_offBand hV hf),
    movingOrderedWait_flight_mask]


/-- The original free group restricted to a physical momentum factor.
The restricted maps keep all spectator states in that factor. -/
def movingOrderedWait_bandFree (hh₀ : 0 < h₀) (t : ℝ) {V : Set Space3}
    (hV : MeasurableSet V) : Op (outsideHilbert (fockCoordinates F) V) := by
  let Q := (sharpOffBand (fockCoordinates F) V).starProjection
  let U : Op H := F.free t
  refine (U.comp (sharpOffBand (fockCoordinates F) V).subtypeL).codRestrict _ fun v => ?_
  apply (sharpOffBand (fockCoordinates F) V).starProjection_eq_self_iff.mp
  change Q (U v) = U v
  calc
    _ = U (Q v) := DFunLike.congr_fun (movingOrderedWait_bandProjection_free F hh₀ t hV).eq (v : H.E)
    _ = U v := by rw [(sharpOffBand (fockCoordinates F) V).starProjection_eq_self_iff.mpr v.property]

private theorem movingOrderedWait_bandFree_coherent (hh₀ : 0 < h₀) (t : ℝ)
    {V : Set Space3} (hV : MeasurableSet V) (f : ValidAmp) :
    movingOrderedWait_bandFree F hh₀ t hV (maskedCoherent (fockCoordinates F) V f) =
      maskedCoherent (fockCoordinates F) V ⟨freeFlight t f,freeFlight_valid t f.property⟩ := by
  apply Subtype.ext
  change F.free t ((maskedCoherent (fockCoordinates F) V f : H.E)) = _
  rw [maskedCoherent_val _ hV, maskedCoherent_val _ hV,
    movingOrderedWait_original_free_coherent F hh₀ t (amplitude_offBand hV f.property),
    movingOrderedWait_flight_mask]

/-- Free flight factors on the exact physical soft–hard split. In
particular replacing the hard part of a factorized column leaves
the free evolution on its whole soft factor unchanged. -/
theorem movingOrderedWait_frequencySplit_free (hh₀ : 0 < h₀) (h r t : ℝ)
    (u : (movingOrderedWaitHardSpace F h r).E) (v : (movingOrderedWaitSoftSpace F h r).E) :
    F.free t ((movingOrderedWait_frequencySplit F h r).pair u v) =
      (movingOrderedWait_frequencySplit F h r).pair
        (movingOrderedWait_bandFree F hh₀ t (movingOrderedWait_softBand_measurable h r) u)
        (movingOrderedWait_bandFree F hh₀ t (movingOrderedWait_softBand_measurable h r).compl v) := by
  let S := fockCoordinates F
  let V := movingOrderedWait_softBand h r
  let hV := movingOrderedWait_softBand_measurable h r
  let J := movingOrderedWait_frequencySplit F h r
  let U : Op H := F.free t
  let Ah := movingOrderedWait_bandFree F hh₀ t hV
  let As := movingOrderedWait_bandFree F hh₀ t hV.compl
  let a := maskedCoherent S V
  let b := maskedCoherent S Vᶜ
  have hcoh (f g : ValidAmp) :
      U (J.pair (a f) (b g)) = J.pair (Ah (a f)) (As (b g)) := by
    have hJ := (frequencySplit_exists S hV).choose_spec
    rw [show J.pair (a f) (b g) = S.expVec (bandJoin V f g) from hJ f g]
    change F.free t (S.expVec (bandJoin V f g)) = _
    change F.free t ((fockCoordinates F).expVec (bandJoin V f g)) =
      J.pair (movingOrderedWait_bandFree F hh₀ t hV (maskedCoherent (fockCoordinates F) V f))
        (movingOrderedWait_bandFree F hh₀ t hV.compl (maskedCoherent (fockCoordinates F) Vᶜ g))
    rw [movingOrderedWait_original_free_coherent F hh₀ t (bandJoin_valid hV f g),
      movingOrderedWait_flight_join, movingOrderedWait_bandFree_coherent,
      movingOrderedWait_bandFree_coherent]
    exact (hJ ⟨freeFlight t f,freeFlight_valid t f.property⟩
      ⟨freeFlight t g,freeFlight_valid t g.property⟩).symm
  have ha (g : ValidAmp) :
      U.comp (pairWith J (b g)) = (pairWith J (As (b g))).comp Ah := by
    apply onTotal (maskedCoherent_total S V)
    exact fun f => hcoh f g
  have hb :
      U.comp (pairWith (swapLegs J) u) = (pairWith (swapLegs J) (Ah u)).comp As := by
    apply onTotal (maskedCoherent_total S Vᶜ)
    exact fun g => DFunLike.congr_fun (ha g) u
  exact DFunLike.congr_fun hb v

/-- The two Fock factors carry strongly continuous free groups at the
same positive Stone parameter as the original energy operator. -/
def movingOrderedWait_bandStoneGroup (hh₀ : 0 < h₀) {V : Set Space3}
    (hV : MeasurableSet V) : BoundedInteraction.Group (outsideHilbert (fockCoordinates F) V) := by
  let K := outsideHilbert (fockCoordinates F) V
  let G := movingOrderedFreeGroup F.energy
  have hfree (t : ℝ) (v : K.E) :
      (movingOrderedWait_bandFree F hh₀ (-t*h₀) hV v : H.E) = G.U t v :=
    (movingOrderedFreeGroup_physical hh₀ F t v).symm
  let L (t : ℝ) : K.E →ₗᵢ[ℂ] K.E :=
    { toLinearMap := (movingOrderedWait_bandFree F hh₀ (-t*h₀) hV).toLinearMap
      norm_map' := fun v => by
        change ‖(movingOrderedWait_bandFree F hh₀ (-t*h₀) hV v : H.E)‖ = ‖(v : H.E)‖
        rw [hfree, LinearIsometryEquiv.norm_map] }
  have hs (t : ℝ) : Function.Surjective (L t) := by
    intro v
    refine ⟨L (-t) v, Subtype.ext ?_⟩
    change (movingOrderedWait_bandFree F hh₀ (-t*h₀) hV (L (-t) v) : H.E) = (v : H.E)
    rw [hfree, show (L (-t) v : H.E) = G.U (-t) v from hfree (-t) v,
      G.add, add_neg_cancel, G.zero]
  let U (t : ℝ) := LinearIsometryEquiv.ofSurjective (L t) (hs t)
  have hU (t : ℝ) (v : K.E) : (U t v : H.E) = G.U t v := hfree t v
  refine ⟨U, ?_, ?_⟩
  · intro s t v
    apply Subtype.ext
    rw [hU, hU, hU, G.add]
  · intro v
    have hcont : Continuous (fun t => (U t v : H.E)) := by
      simpa only [hU] using G.continuous (v : H.E)
    exact hcont.subtype_mk _

/-- The actual strict band and its complementary hard factor have
Stone spectra in the original Planck units. -/
theorem movingOrderedWait_bandStone (hh₀ : 0 < h₀) {V : Set Space3} (hV : MeasurableSet V) :
    ∃ E : Spectrum (outsideHilbert (fockCoordinates F) V),
      Stone E (movingOrderedWait_bandStoneGroup F hh₀ hV).U :=
  let G := movingOrderedWait_bandStoneGroup F hh₀ hV
  stone_exists G.U G.add G.continuous

end QG.Scalar.Fields
