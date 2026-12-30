import QG.Scalar.BlackHoles.Evaporation.Clock.ClockRegisteredAge

/-! The registered positive action and the old-field age comparison
on the same signed recoil sections, for every resident and departed slot. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical ComplexConjugate

namespace QG.Scalar.Evaporation.ClockStationaryAge

open QG.Scalar.Microscopic
open QG.Canonical.BH.IdleLaw (Placement Chart Link Live radialInverse RecoilSpace fieldContinued)
open QG.Canonical.PartnerEntry (scalarFourier)
open ClockPolygonPlaces (guardedRecoil)
open private late from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryOpening
open private radialWindow packingPlateau from QG.Scalar.BlackHoles.Evaporation.Clock.ClockPackedVectorRetention
open private guardedRecoil_memLp from QG.Scalar.BlackHoles.Evaporation.Clock.ClockPolygonPlaces

local notation "Signs" => QG.Canonical.PartnerFrame.Signs

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  (A : PhysicalStationaryOpening.Family B)
  {b : Radius} {P : Body.Calibration b} {Y : Body.Assignment f P}
  {D : Placement Y A.table} {L : Chart D} (N : Link D L)

/-- The original squared spectral loss in the pre-cut old field,
including the finite orientation and coherent placement costs. -/
def translatingCost (key : Live B) (z : QG.ScalarModel.BH.IdleLaw.Slot) (v : x.H.E) : ℝ :=
  let G := N.source key
  (∑ l, ‖G.place z l‖) ^ 2 * ((A.table.atKey key).orient : ℝ) *
    ∑ j, ∫ q in (QG.Canonical.Precut.translatingWindow key.val)ᶜ,
      ‖G.precut.fourier (G.precut.guarded (G.old j v)) q‖ ^ 2

/-- On the original Haar measure the stationary radial inverse uses
one signed continuation and a comparison in the original age window.
The omitted old translating spectrum bounds the integrated reference
cost. The packing plateau loss keeps the literal momentum guard. -/
def SectionBound (key : Live B) (z : QG.ScalarModel.BH.IdleLaw.Slot) (v out : x.H.E) : Prop :=
  ∀ᵐ g ∂(A.table.atKey key).frame.μ,
    ∃ u : Signs → RecoilSpace x.H,
      (∀ e, ⇑(u e) =ᵐ[volume] fieldContinued (N.source key) v g e z) ∧
      ∀ σ β : Bool, ∃ ref : RecoilSpace x.H,
        (∀ᵐ q ∂volume, q.1 ∉ radialWindow key.val → ref q = 0) ∧
        let U := guardedRecoil key (N.source key) (u (σ,β))
        let V := guardedRecoil key (N.source key) ref
        ((∫ k, ∫ η, ‖U k η - V k η‖ ^ 2) ≤ translatingCost A N key z v) ∧
        ∀ᵐ k ∂volume,
          (∫ η, ‖U k η - ∑ e : Bool, conj (scalarFourier (σ,e) β) •
            radialInverse N key z g (σ,e) k η out‖ ^ 2) ≤
            6 * (∫ η in (packingPlateau key.val)ᶜ, ‖U k η‖ ^ 2) +
              4 * (∫ η, ‖U k η - V k η‖ ^ 2)

/-- Both original signed inverse legs of the single registered action
admit the age comparison, with the literal old translating cut and
packing plateau as the two spectral costs. -/
theorem action_read_age_bound
    (M : ∀ key, QG.Scalar.Microscopic.PhysicalPackedContinuationL2.MeasurableInputs (N.source key))
    (j : ℕ) (v : x.H.E) (hv : L.positive j v = v) :
    ∃ outputs : Live B → x.H.E, HasSum outputs (D.A j v) ∧ ∀ key z,
      SectionBound A N key z ((D.sigma j).P ({key.val} ×ˢ Set.univ) v) (outputs key) := by
  obtain ⟨outputs, hout, hSection⟩ := ClockStationaryRead.action_read_bound A N j v hv
  refine ⟨outputs, hout, fun key z => ?_⟩
  let vin := (D.sigma j).P ({key.val} ×ˢ Set.univ) v
  let l := late A.charts A.floor key
  let h := (A.charts.dyad key.val.1 l.property).margin ⟨key, rfl⟩
  have hs : 0 < reserve key.val := PackedRadialBins.reserve_pos h
  filter_upwards [hSection key z, (A.table.atKey key).frame.uniform.2.1] with g hg hFrame
  obtain ⟨u, hu, hread⟩ := hg
  refine ⟨u, hu, fun σ β => ?_⟩
  obtain ⟨ref, hAge, hDist, hTime⟩ :=
    ClockRegisteredAge.exists_guarded_comparison key (N.source key) (M key) hFrame
      (σ,β) z vin (hu (σ,β)) hs
  refine ⟨ref, hAge, hDist, ?_⟩
  filter_upwards [hTime, hread σ β,
    guardedRecoil_memLp key (N.source key) (u (σ,β))] with k hT hr hLp
  have hTaper := ClockAgeRetention.taper_deficit_le hs hLp
  rw [ClockStationaryRead.radialCost] at hr
  linarith

end QG.Scalar.Evaporation.ClockStationaryAge
