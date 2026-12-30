import QG.Scalar.Integration.Experiments.RegisteredCommonChart
import QG.Scalar.Integration.RegisteredAssembly
import QG.Scalar.Scattering.Transport.FieldPrincipalPlacement
import QG.Canonical.RadialAssignment

/-! Transfer the selected Theorem 5 witnesses and independent principal assignments to the
smaller chart of the registered slab. -/

noncomputable section

open Filter

namespace QG.Scalar.Integration.ChartRestriction

open ScalarModel Canonical

set_option autoImplicit false
set_option maxRecDepth 4000
set_option synthInstance.maxSize 4096

variable {c : Constants} {s : ℝ}
variable (x : Realized c) (hs : 0 < s) (hr : s ≤ x.Q.cutoff.chart.radius)

local notation "Y" => cut x hs hr

def packets (p : Packets x) : Packets Y := { p with }

def reserve {M : RadialDelay.UpperMesh} {ϑ : LogMass.Cutoff} (V : CellReserve.Data x M ϑ) :
    CellReserve.Data Y M ϑ where
  blocks := V.blocks
  four j hj :=
    let a := V.four j hj
    ⟨a.profile, { a.lane with }⟩
  fourWidth := V.fourWidth
  large j k hj hk :=
    let a := V.large j k hj hk
    { a with lane := { a.lane with } }

def flow (g : RadialGroup.Flow x) : RadialGroup.Flow Y := { g with }

def radial {p : Packets x} {A : CollisionData} {f : Factors x} (R : RadialProduct.Data p A f) :
    RadialProduct.Data (packets x hs hr p) A (maps x hs hr f) :=
  { R with
    V := reserve x hs hr R.V
    low := { R.low with
      total := { R.low.total with }
      shift := flow x hs hr R.low.shift
      insert := flow x hs hr R.low.insert }
    pulse := { R.pulse with
      total := { R.pulse.total with }
      first := flow x hs hr R.pulse.first
      second := flow x hs hr R.pulse.second }
    upper := { R.upper with
      fit := { R.upper.fit with region := { R.upper.fit.region with } }
      frame := { R.upper.frame with
        injection := { R.upper.frame.injection with }
        reference := { R.upper.frame.reference with } }
      total := { R.upper.total with }
      insert := flow x hs hr R.upper.insert } }

theorem boson {l : List x.H.E} {v : x.H.E} (h : BosonProduct x l v) :
    BosonProduct Y l v := by
  induction l generalizing v with
  | nil => exact h
  | cons t l ih =>
    simp only [BosonProduct] at h ⊢
    obtain ⟨u, a, b⟩ := h
    exact ⟨u, ih a, b⟩

theorem cluster (h : Cluster x) : Cluster Y := by
  intro k u hu y hy R ε hR hε
  filter_upwards [h k u hu y hy R ε hR hε] with m hm
  obtain ⟨v, a, b, d⟩ := hm
  refine ⟨v, boson x hs hr a, b, fun t ht => ?_⟩
  obtain ⟨q, i, j⟩ := d t ht
  exact ⟨q, boson x hs hr i, j⟩

set_option maxHeartbeats 1400000 in
/-- The original collision, measured packets and radial product remain together. -/
theorem selected (w : Field x) (f : Factors x) (h : RadialAssignment.Selected w f) :
    RadialAssignment.Selected (fields x hs hr w) (maps x hs hr f) := by
  obtain ⟨r, pole, cl, A, p, z, m, gen, ceil, sep, defl, esc, sub, complete,
    field, hard, fast, prob, soft, pair, ⟨R⟩⟩ := h
  let u := packets x hs hr p
  let z' : Residues u (maps x hs hr f) (fields x hs hr w) := { z with }
  let m' : Ends z' := { m with }
  exact ⟨r, pole, cluster x hs hr cl, A, u, z', m', gen, ceil, sep, defl, esc, sub,
    complete, field, hard, fast, prob, soft, pair, ⟨radial x hs hr R⟩⟩

theorem radialEnds (f : Factors x) (h : RadialGroup.RadialEnds f) :
    RadialGroup.RadialEnds (maps x hs hr f) := h

theorem principalRotation (f : Factors x) (h : ExtraRotation.Principal f) :
    ExtraRotation.Principal (maps x hs hr f) := { h with }

end QG.Scalar.Integration.ChartRestriction

namespace QG.Scalar.Integration

open ScalarModel Canonical

/-- The same enclosure used for the field tail supplies the exact
number projection in the principal rotation assignment. -/
theorem principalOfEnclosure {c : Constants} {x : Realized c} {f : Factors x}
    {J : ℝ} {d : Canonical.BH.HighClock x f J}
    (ha : Assigned x f) (E : Scattering.FieldPrincipalEnclosure d) :
    ExtraRotation.Principal f := by
  apply principalOfPlacement x f ha
  intro v
  apply E.low
  unfold finiteCount
  norm_num only [Nat.cast_ofNat]
  let P := x.F.number.P (Set.Iic 2)
  change (P * P) v = P v
  unfold P
  rw [← x.F.number.inter _ _ measurableSet_Iic measurableSet_Iic, Set.inter_self]

end QG.Scalar.Integration

namespace QG.Scalar.Integration.RegisteredSlab

open ScalarModel Boson Witness QG.Approximation Canonical

variable {c : Constants} {r₀ cap horizon : ℝ}
    (D : RegisteredSlab c r₀ cap horizon) {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert)

/-- Apply the Theorem 5 projection to the same selected witness retained at the registered
final cut, along with both radial ends and the principal rotation. -/
theorem selectedScattering
    (hSelected : RadialAssignment.Selected (Fields.field F.finalLaws p o) (registeredFactors F p o))
    (hEnds : RadialGroup.RadialEnds (registeredFactors F p o))
    (hRotation : ExtraRotation.Principal (registeredFactors F p o)) :
    RadialAssignment.Selected (D.field F p o) (D.factors F p o) ∧
    Canonical.Scattering (D.field F p o) (D.factors F p o) ∧
    RadialGroup.RadialEnds (D.factors F p o) ∧ ExtraRotation.Principal (D.factors F p o) := by
  have h : RadialAssignment.Selected (D.field F p o) (D.factors F p o) :=
    ChartRestriction.selected (finalCut F p o) D.positive D.chart _ _ hSelected
  exact ⟨h, h.original,
    ChartRestriction.radialEnds (finalCut F p o) D.positive D.chart _ hEnds,
    ChartRestriction.principalRotation (finalCut F p o) D.positive D.chart _ hRotation⟩

end QG.Scalar.Integration.RegisteredSlab
