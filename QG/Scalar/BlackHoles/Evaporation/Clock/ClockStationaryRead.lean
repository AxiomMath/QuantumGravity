import QG.Scalar.BlackHoles.Evaporation.Clock.ClockOpeningRetention
import QG.Scalar.BlackHoles.Evaporation.Clock.ClockSignedProjection
import QG.Scalar.BlackHoles.Evaporation.Clock.ClockTaperedRetention

/-! The registered emission action yields the same decomposition for
the signed resident and departed clock reads on every physical slot. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical ComplexConjugate

namespace QG.Scalar.Evaporation.ClockStationaryRead

open QG.Scalar.Microscopic ClockPolygonPlaces ClockSignedProjection
open QG.Canonical.PartnerEntry (scalarFourier)
open QG.Canonical.BH.IdleLaw (Placement Chart Link Live radialInverse places fieldContinued RecoilSpace)
open private late from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryOpening
open private radialWindow from QG.Scalar.BlackHoles.Evaporation.Clock.ClockPackedVectorRetention
open private guardedRecoil_memLp from QG.Scalar.BlackHoles.Evaporation.Clock.ClockPolygonPlaces

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  (A : PhysicalStationaryOpening.Family B)
  {b : Radius} {P : Body.Calibration b} {Y : Body.Assignment f P}
  {D : Placement Y A.table} {L : Chart D}
  (N : Link D L)

local notation "Signs" => QG.Canonical.PartnerFrame.Signs

/-- The density loss of the literal packing taper on one guarded
radial section, and the subsequent squared energy outside the time band. -/
def radialCost (key : Live B) (u : ℝ → x.H.E) : ℝ :=
  (∫ η, (1 - scaledPackingTaper key.val η ^ 2) * ‖u η‖ ^ 2) +
    ∫ t in (radialWindow key.val)ᶜ,
      ‖TerminalSpectatorTail.transform (ClockTaperedRetention.tapered key.val u) t‖ ^ 2

/-- Both signs are recombined before the loss is measured on the
original Hilbert-valued recoil section. -/
def RadialBound (key : Live B) (z : QG.ScalarModel.BH.IdleLaw.Slot) (v out : x.H.E) : Prop :=
  ∀ᵐ g ∂(A.table.atKey key).frame.μ,
    ∃ u : Signs → RecoilSpace x.H,
      (∀ e, ⇑(u e) =ᵐ[volume] fieldContinued (N.source key) v g e z) ∧
      ∀ σ β : Bool, ∀ᵐ k ∂volume,
        (∫ η, ‖guardedRecoil key (N.source key) (u (σ,β)) k η -
          ∑ e : Bool, conj (scalarFourier (σ,e) β) • radialInverse N key z g (σ,e) k η out‖ ^ 2) ≤
          2 * radialCost key (guardedRecoil key (N.source key) (u (σ,β)) k)

/-- The reached read uses exactly the keys and bins of the installed
opening. Apply the radial comparison on every original slot of the
single registered output decomposition. -/
theorem action_read_bound (j : ℕ) (v : x.H.E) (hv : L.positive j v = v) :
    ∃ outputs : Live B → x.H.E, HasSum outputs (D.A j v) ∧ ∀ key z,
      RadialBound A N key z ((D.sigma j).P ({key.val} ×ˢ Set.univ) v) (outputs key) := by
  obtain ⟨outputs, hout, hplace⟩ := N.action j v hv
  refine ⟨outputs, hout, fun key z => ?_⟩
  let l := late A.charts A.floor key
  let h := (A.charts.dyad key.val.1 l.property).margin ⟨key, rfl⟩
  let K := packedRadialKeys key.val (PackedRadialBins.reserve_pos h)
  let vin := (D.sigma j).P ({key.val} ×ˢ Set.univ) v
  have hrestore :
      ∀ᵐ g ∂(A.table.atKey key).frame.μ,
        ∃ u : Signs → RecoilSpace x.H,
          (∀ e, ⇑(u e) =ᵐ[volume] fieldContinued (N.source key) vin g e z) ∧
          ∀ σ β : Bool, ∀ᵐ k ∂volume, ∀ᵐ η ∂volume,
            (∑ e : Bool, conj (scalarFourier (σ,e) β) • radialInverse N key z g (σ,e) k η (outputs key)) =
              ClockPackedVectorRetention.projected K
                (guardedRecoil key (N.source key) (u (σ,β)) k) η := by
    cases z with
    | resident a m n =>
      exact resident_unmix_of_places N key K h rfl (fun _ => rfl) rfl (fun _ => rfl)
        a m n vin (outputs key) (hplace key)
    | departed a date =>
      exact spent_unmix_of_places N key K rfl (fun _ => rfl) a date vin (outputs key) (hplace key)
  filter_upwards [hrestore] with g hg
  obtain ⟨u, hu, hr⟩ := hg
  refine ⟨u, hu, fun σ β => ?_⟩
  filter_upwards [hr σ β, guardedRecoil_memLp key (N.source key) (u (σ,β))] with k hk hLp
  exact ClockTaperedRetention.read_error K (PackedRadialBins.reserve_pos h) hLp hk

end QG.Scalar.Evaporation.ClockStationaryRead
