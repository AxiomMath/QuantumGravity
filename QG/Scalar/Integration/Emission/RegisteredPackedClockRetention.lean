import QG.Scalar.Integration.Emission.RegisteredStationaryReads
import QG.Scalar.BlackHoles.Evaporation.Clock.ClockPackedVectorRetention

/-! Retention on the guarded Hilbert-valued recoil sections of the
registered stationary placement. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.Null
open ScalarModel.BH.IdleLaw (reserve)
open QG.Canonical.BH.IdleLaw
open QG.Canonical.PartnerEntry (scalarFourier)
open QG.Canonical.PartnerFrame (Signs)
open QG.Scalar.Microscopic (PackedRadialKeys packedRadialKeys)
open QG.Scalar.Microscopic.PackedRadialBins (Margin reserve_pos)
open QG.Scalar.Microscopic.PhysicalStationaryOpening (Family)
open QG.Scalar.Evaporation.ClockPolygonPlaces
  (guardedRecoil keySection moment signedCoefficients keySection_signed_unmix)
open QG.Scalar.Evaporation.ClockPackedVectorRetention (projected vector_loss)
open QG.Scalar.Evaporation
open private late from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryOpening
open private guardedRecoil_memLp from QG.Scalar.BlackHoles.Evaporation.Clock.ClockPolygonPlaces

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F} (A : Family B)

/-- The part of the frequency band on which the installed packing taper is one. -/
def packedClockPlateau (s : ScalarModel.BH.IdleLaw.Setting) : Set ℝ :=
  Icc (4 / 5 * reserve s) (6 / 5 * reserve s)

/-- The retained time interval at the live key's dyadic scale. -/
def packedClockStageWindow (s : ScalarModel.BH.IdleLaw.Setting) : Set ℝ :=
  Icc (-r s.1 ^ 4) (r s.1 ^ 4)

/-- Physical data for the same guarded section on which the inverse takes
its moments. The phase translates the positive-sign transform by `shift`. -/
structure PackedClockTailInput (s : ScalarModel.BH.IdleLaw.Setting)
    (sectionAt profile : ℝ → x.H.E) (shift budget : ℝ) : Prop where
  support : ∀ᵐ η ∂volume, η ∉ packedClockPlateau s → sectionAt η = 0
  modulation : sectionAt =ᵐ[volume] fun η => cis (-shift * η) • profile η
  tail_memLp : MemLp (fun t => TerminalSpectatorTail.transform profile (t - shift)) 2
    (volume.restrict (packedClockStageWindow s)ᶜ)
  tail_budget : (∫ t in (packedClockStageWindow s)ᶜ, ‖TerminalSpectatorTail.transform profile (t - shift)‖ ^ 2) ≤ budget

private theorem installedPackingMargin (A : Family B) (key : Live B) : Margin key.val :=
  let live := late A.charts A.floor key
  let l : QG.Scalar.Microscopic.PhysicalShapeDemand.LiveKey B key.val.1 := ⟨key, rfl⟩
  (A.charts.dyad key.val.1 live.property).margin l

private def installedRadialKeys (A : Family B) (key : Live B) : PackedRadialKeys key.val :=
  packedRadialKeys key.val (reserve_pos (installedPackingMargin A key))

/-- The resident bin sum recovers the installed section for arbitrary
spectator coefficients. -/
theorem registeredPackedClock_bins (key : Live B) (a : Fin (A.table.atKey key).packed.n → x.H.E) :
    ∀ᵐ η ∂volume,
      (∑ l, ((A.table.atKey key).packed.I l).indicator
        (keySection (A.table.atKey key).packed a) η) =
      keySection (A.table.atKey key).packed a η :=
  QG.Scalar.Evaporation.ClockPackedRetention.bins_recover_keys
    (installedRadialKeys A key) (installedPackingMargin A key) a

private theorem integrableOnPlateau (s : ScalarModel.BH.IdleLaw.Setting) {u : ℝ → x.H.E}
    (hu : MemLp u 2 volume) (hband : ∀ᵐ η ∂volume, η ∉ packedClockPlateau s → u η = 0) :
    Integrable u := by
  let plateau := packedClockPlateau s
  have hSet : MeasurableSet plateau := measurableSet_Icc
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict plateau) := ⟨by simp [plateau, packedClockPlateau]⟩
  have hInt : IntegrableOn u plateau volume := (hu.restrict plateau).integrable (by norm_num)
  refine (hInt.integrable_indicator hSet).congr ?_
  filter_upwards [hband] with η hη
  by_cases hm : η ∈ plateau
  · exact indicator_of_mem hm _
  · exact (indicator_of_notMem hm _).trans (hη hm).symm

private theorem transform_eq_translated {u profile : ℝ → x.H.E} {shift : ℝ}
    (hmove : u =ᵐ[volume] fun η => cis (-shift * η) • profile η) :
    TerminalSpectatorTail.transform u = fun t => TerminalSpectatorTail.transform profile (t - shift) := by
  funext t
  calc
    TerminalSpectatorTail.transform u t = TerminalSpectatorTail.transform (fun η => cis (-shift * η) • profile η) t := by
      unfold TerminalSpectatorTail.transform
      congr 1
      exact integral_congr_ae (hmove.mono fun η hη => congrArg (cis (t * η) • ·) hη)
    _ = TerminalSpectatorTail.transform profile (t - shift) := TerminalSpectatorTail.transform_modulated profile shift t

/-- The squared radial error of the installed moment synthesis costs
twice the shifted tail budget on the same vector-valued section. -/
theorem registeredPackedClock_loss (key : Live B) {u profile : ℝ → x.H.E} {shift budget : ℝ}
    (hu : MemLp u 2 volume) (h : PackedClockTailInput key.val u profile shift budget) :
    (∫ η, ‖u η - keySection (A.table.atKey key).packed
      (fun i => moment ((A.table.atKey key).packed.key i) u) η‖ ^ 2) ≤ 2 * budget := by
  let K := installedRadialKeys A key
  change (∫ η, ‖u η - projected K u η‖ ^ 2) ≤ 2 * budget
  have hTransform := transform_eq_translated h.modulation
  have hTime : MemLp (TerminalSpectatorTail.transform u) 2 (volume.restrict (packedClockStageWindow key.val)ᶜ) := by
    rw [hTransform]
    exact h.tail_memLp
  calc
    _ ≤ 2 * ∫ t in (packedClockStageWindow key.val)ᶜ, ‖TerminalSpectatorTail.transform u t‖ ^ 2 :=
      vector_loss K (reserve_pos (installedPackingMargin A key)) hu
        (integrableOnPlateau key.val hu h.support) h.support hTime
    _ ≤ 2 * budget := by
      rw [hTransform]
      exact mul_le_mul_of_nonneg_left h.tail_budget (by norm_num)

variable {radius : Radius} {cal : Body.Calibration radius} {Y : Body.Assignment f cal}
  {D : Placement Y A.table} {L : Chart D}

/-- Decode the scalar character from the actual placement inverse.
The radial inverse has already canceled the departed clock phase. -/
def unmixedPackedClockRead (N : Link D L) (key : Live B) (z : ScalarModel.BH.IdleLaw.Slot)
    (g : Mat3) (sign : Signs) (k : Space3) (η : ℝ) (out : x.H.E) : x.H.E :=
  ∑ e : Bool, conj (scalarFourier (sign.1, e) sign.2) •
    radialInverse N key z g (sign.1, e) k η out

/-- One registered positive placement gives the retained read on each
slot of its own signed continued recoil columns. The error bound holds
for every physical tail input on the very column read by that placement. -/
theorem registeredPackedClockReadAction (N : Link D L) (j : ℕ) (v : x.H.E)
    (hv : L.positive j v = v) :
    ∃ outputs : Live B → x.H.E, HasSum outputs (D.A j v) ∧ ∀ key,
      let incident := (D.sigma j).P ({key.val} ×ˢ Set.univ) v
      places (N.source key) (N.image key) incident (outputs key) ∧
      ∀ z : ScalarModel.BH.IdleLaw.Slot, ∀ᵐ g ∂(A.table.atKey key).frame.μ,
        ∃ u : Signs → RecoilSpace x.H,
          (∀ sign, ⇑(u sign) =ᵐ[volume] fieldContinued (N.source key) incident g sign z) ∧
          ∀ᵐ k ∂volume, ∀ sign : Signs,
            let sectionAt := guardedRecoil key (N.source key) (u sign) k
            let read := fun η => unmixedPackedClockRead A N key z g sign k η (outputs key)
            (read =ᵐ[volume] keySection (A.table.atKey key).packed
              (fun i => moment ((A.table.atKey key).packed.key i) sectionAt)) ∧
            ∀ (profile : ℝ → x.H.E) (shift budget : ℝ),
              PackedClockTailInput key.val sectionAt profile shift budget →
              (∫ η, ‖sectionAt η - read η‖ ^ 2) ≤ 2 * budget := by
  obtain ⟨outputs, hSum, hPlace⟩ := registeredStationaryPolygonReadAction A N j v hv
  refine ⟨outputs, hSum, fun key => ⟨(hPlace key).1, ?_⟩⟩
  intro z
  filter_upwards [(hPlace key).2 z] with g hg
  obtain ⟨u, hRep, hRead⟩ := hg
  refine ⟨u, hRep, ?_⟩
  have hReadAll := eventually_all.mpr hRead
  have hSquare : ∀ᵐ k ∂volume, ∀ sign : Signs,
      MemLp (guardedRecoil key (N.source key) (u sign) k) 2 volume :=
    eventually_all.mpr fun sign => guardedRecoil_memLp key (N.source key) (u sign)
  filter_upwards [hReadAll, hSquare] with k hk hSq
  have hSection (a : Signs) : ∀ᵐ η ∂volume,
      radialInverse N key z g a k η (outputs key) =
        keySection (A.table.atKey key).packed (signedCoefficients key (N.source key) u k a) η := by
    cases z with
    | resident a₀ m n =>
      filter_upwards [hk a,
        registeredPackedClock_bins A key (signedCoefficients key (N.source key) u k a)] with η hη hBins
      exact hη.trans hBins
    | departed a₀ date => exact hk a
  intro sign
  have hUnmix : (fun η => unmixedPackedClockRead A N key z g sign k η (outputs key)) =ᵐ[volume]
      keySection (A.table.atKey key).packed (fun i =>
        moment ((A.table.atKey key).packed.key i) (guardedRecoil key (N.source key) (u sign) k)) := by
    filter_upwards [eventually_all.mpr fun e : Bool => hSection (sign.1, e)] with η hη
    unfold unmixedPackedClockRead
    simp only [hη]
    exact keySection_signed_unmix key (N.source key) u k η sign.1 sign.2
  refine ⟨hUnmix, ?_⟩
  intro profile shift budget h
  exact (integral_congr_ae (hUnmix.mono fun _ hη => by rw [hη])).trans_le
    (registeredPackedClock_loss A key (hSq sign) h)

end QG.Scalar.Integration
