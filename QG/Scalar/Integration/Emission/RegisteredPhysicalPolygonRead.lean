import QG.Scalar.Integration.Emission.RegisteredSignedRecoil
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonRead

/-! The physical polygon read on the positive occupied clock incidence. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ENNReal

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.Null Witness Boson QG.Approximation QG.Canonical
open QG.Canonical.BH.IdleLaw
open QG.Scalar.Microscopic.PhysicalPolygonRead (Insertion Embedding OrderedCoordinates)

set_option autoImplicit false
set_option maxHeartbeats 1200000

section Polygon

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {f : Factors x} {J : ℝ}
    {barrier : Barrier} {B : QG.Canonical.BH.System w f J barrier} {key : ScalarModel.BH.IdleLaw.Setting}
    {P : Opening B key} {radius : Radius} {cal : Body.Calibration radius}

/-- The supplied insertion, enlarged slot embedding, and ordered-coordinate reconstruction
refer to the same opening and the same physical polygon chart. -/
structure PhysicalPolygonReadData (P : Opening B key) where
  insertion : Insertion P
  embedding : Embedding insertion
  coordinates : OrderedCoordinates (c := c) (x := x) P.polygonChart

namespace PhysicalPolygonReadData

variable (K : PhysicalPolygonReadData P)

abbrev Slots := lp (fun z => (K.insertion.space z).E) 2

/-- The canonical read obtained from the physical embedding. -/
def read : PolygonRead P := K.embedding.polygonRead K.coordinates

theorem focus_put (v : K.Slots) : K.read.focus (K.insertion.put v) = K.insertion.put v := by
  change K.insertion.put (K.insertion.put.toContinuousLinearMap.adjoint (K.insertion.put v)) = _
  congr 1
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact K.insertion.put.inner_map_map _ _

end PhysicalPolygonReadData

/-- The travelling coefficient equation for the original continued field and the supplied
packed slot vector. Square integrability is on the original time × space coordinates. -/
def PackedTravellingCoefficients (K : PhysicalPolygonReadData P) (G : Feed cal P)
    (incident : x.H.E) (slots : K.Slots) : Prop :=
  ∀ z : ScalarModel.BH.IdleLaw.Slot, ∀ᵐ g ∂P.frame.μ,
    ∃ h₂ : ∀ a : PartnerFrame.Signs, MemLp (fieldContinued G incident g a z) 2 volume,
      ∀ w : x.H.E, ∀ᵐ k ∂volume, ∀ᵐ ζ ∂volume, ∀ᵐ y ∂volume,
        ⟪w,K.insertion.view z (K.insertion.put slots) (g,k,ζ,y)⟫_ℂ =
          ∑ e : PartnerFrame.Signs, ∑ b : Bool, PartnerEntry.scalarFourier e b *
            clockRadial P z e (waveCoefficient G w
              ((h₂ (e.1,b)).toLp (fieldContinued G incident g (e.1,b) z)) k) ζ y

/-- The construction provides the `places` clause on the actual packed output. -/
theorem physicalPolygonPlaces_of_travelling (K : PhysicalPolygonReadData P) (G : Feed cal P)
    (incident : x.H.E) (slots : K.Slots) (h : PackedTravellingCoefficients K G incident slots) :
    places G K.read incident (K.insertion.put slots) :=
  QG.Scalar.Microscopic.PhysicalPolygonRead.places_of_continued G K.read _ _ (K.focus_put slots) h

end Polygon

section LinkAction

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {f : Factors x} {J : ℝ}
    {barrier : Barrier} {B : QG.Canonical.BH.System w f J barrier}
    {radius : Radius} {cal : Body.Calibration radius} {M : Body.Assignment f cal} {T : Table B}
    (D : Placement M T) (L : Chart D)
    (source : ∀ key : Live B, Feed cal (T.atKey key))
    (polygon : ∀ key : Live B, PhysicalPolygonReadData (T.atKey key))

/-- The packed insertion premise names the exact admitted column, chosen spectral incidence,
and packed Fourier coefficients. The outputs are produced by the given slot insertions. -/
def PhysicalPolygonPackedAction : Prop :=
  ∀ j v, L.positive j v = v →
    ∃ slots : ∀ key : Live B, (polygon key).Slots,
      HasSum (fun key => (polygon key).insertion.put (slots key)) (D.A j v) ∧
      ∀ key, PackedTravellingCoefficients (polygon key) (source key)
        ((D.sigma j).P ({key.val} ×ˢ Set.univ) v) (slots key)

/-- The exact `Link.action` law for the original sources and the constructed reads. -/
theorem physicalPolygon_linkAction (hPacked : PhysicalPolygonPackedAction D L source polygon)
    (j : ℕ) (v : x.H.E) (hv : L.positive j v = v) :
    ∃ outputs : Live B → x.H.E, HasSum outputs (D.A j v) ∧ ∀ key,
      places (source key) (polygon key).read ((D.sigma j).P ({key.val} ×ˢ Set.univ) v) (outputs key) := by
  obtain ⟨slots, hSum, hTravel⟩ := hPacked j v hv
  exact ⟨_, hSum, fun key => physicalPolygonPlaces_of_travelling (polygon key) (source key)
    _ (slots key) (hTravel key)⟩

end LinkAction

section Registered

variable {c : Constants} {P : WeightedAxes} {m k : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c))
    (p : CutPlan F.finalLaws P m) (q : CutPlan F.stopLaws P k)
    (o s : OperatingData completedHilbert)
    {C : RegisteredCollapseChoices F p o} {radius : Radius} {cal : Body.Calibration radius}
    {M : Body.Assignment (registeredFactors F p o) cal} {T : Table C.collapse}
    (D : Placement M T) (L : Chart D)
    (source : ∀ key : Live C.collapse, Feed cal (T.atKey key))
    (polygon : ∀ key : Live C.collapse, PhysicalPolygonReadData (T.atKey key))

/-- The chosen positive occupied incidence has the signed recoil read with the physical
embedding. The original packed insertion is used at every setting. -/
theorem registeredSignedRecoil_of_physicalPolygon
    (hPacked : PhysicalPolygonPackedAction D L source polygon)
    (hTransform : ∀ key, (source key).recoil = QG.Scalar.Microscopic.RecoilTransform.canonical completedHilbert)
    (i : Bool) {R : ℝ} (hR : C.A.first ≤ R) (j : ℕ) (t : ℝ) (v : Letters.E)
    (hInt : ∀ key, IntegrableRecoilIncidence (source key)
      ((D.sigma j).P ({key.val} ×ˢ Set.univ) (registeredOpenedClockInput F p q o s D L i hR j t v))) :
    let input := registeredOpenedClockInput F p q o s D L i hR j t v
    ∃ outputs : Live C.collapse → completedHilbert.E,
      HasSum outputs (D.A j input) ∧ ∀ key,
        let incident := (D.sigma j).P ({key.val} ×ˢ Set.univ) input
        places (source key) (polygon key).read incident (outputs key) ∧
        SignedPolygonPlaces (source key) (polygon key).read incident (outputs key) := by
  intro input
  have hFix : L.positive j input = input := by
    rw [show input = L.positive j (D.sine j (late D C.A i hR j t v)) from
      registeredOpenedClockInput_eq F p q o s D L i hR j t v]
    exact DFunLike.congr_fun (L.halves j).1.2 _
  obtain ⟨outputs, hSum, hPlace⟩ := physicalPolygon_linkAction D L source polygon hPacked j input hFix
  exact ⟨outputs, hSum, fun key => ⟨hPlace key, signedPolygonPlaces_of_places
    (source key) (polygon key).read (hTransform key) (hPlace key) (hInt key)⟩⟩

end Registered

end QG.Scalar.Integration
