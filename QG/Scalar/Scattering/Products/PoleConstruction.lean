import QG.Scalar.Scattering.Products.PoleReality
import QG.Scalar.Scattering.Products.MarkOccupations
import QG.Scalar.Scattering.Products.MarkTransport
import QG.Scalar.Scattering.Products.PoleAnnularLimit
import QG.Scalar.Scattering.Products.PoleRates
import QG.Scalar.Scattering.Products.PoleLowTransport

/-! Construction of the three physical marked residues. All derivatives
refer to the same field and both spectral comparisons use the given
identification on singles. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexOrder Topology
namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Recognition Canonical.RadialGroup
open private fieldMap_preserves_vacuum from QG.Scalar.Fields.Returns.Closing.RareReturnKickPower

variable {c : Constants} {x : Realized c} {f : Factors x} {p : Packets x}

/-- Two estimates on the single occupation of a comparison. -/
structure SingleTransport (p : Packets x) (U : Unitary x.H x.H) : Prop where
  small : ∀ g, Amplitude g → ‖U (p.single g) - p.single g‖ ≤ (1/4 : ℝ) * normAmp g
  annular : ∀ a b : ℝ, 0 < a → a < b → ∀ ε > (0 : ℝ), ∀ᶠ L in atTop, ∀ g,
    Amplitude g → inBand (a/L) (b/L) g →
      ‖U (p.single g) - p.single g‖ ≤ L^(-1+ε) * normAmp g

theorem SingleTransport.installed {A : CollisionData} {full : Bool}
    (ha : Assigned x f) (hs : Canonical.NewSupports f)
    (hpl : ∀ v, finiteCount x 2 v → f.placement v = v)
    (hgen : GeneratorLaw p A full) (he : RadialEnds f) {V Q : Unitary x.H x.H}
    (hV : f.regular = V.trans Q) (hQ : ∀ v, finiteCount x 1 v → Q v = v)
    (h : SingleTransport p V) : SingleTransport p (x.J.trans x.energyMap) := by
  have heq {g : Amp} (hg : Amplitude g) := pole_colour_single ha hs hpl hgen he hV hQ hg
  constructor
  · intro g hg
    exact (heq hg).trans_le (h.small g hg)
  · intro a b h₁ h₂ ε hε
    filter_upwards [h.annular a b h₁ h₂ ε hε] with L hL g hg hband
    exact (heq hg).trans_le (hL g hg hband)

variable (p) (S : Sectors x.H) (B : WhiteBasis)
  (hx : x.θ.boundary = (lateShear c).boundary S B) (ha : Assigned x f)

include hx ha in
private theorem mark_compression (j : MarkKind) :
    ∃ z, PoleCompression p (fun g => x.energyMap (x.J (cutMark (lateShear c) S B j g))) z := by
  have hF : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  apply exists_poleCompression
  · intro g k hg hk a
    simp only [cutMark_linear _ _ _ _ g k hg hk, map_smul, map_add]
  · intro g k hg hk he
    rw [cutMark_congr _ _ _ _ g k hg hk he]
  · intro g hg
    rw [x.energyMap.norm_map, x.J.norm_map]
    exact cutMark_norm p S B hF j hg
  · intro M g hg
    rw [spectralProduct_motion ha M, cutMark_motion _ _ _ hx M j hg]

include hx ha in
theorem physical_residues (w : Field x)
    (he : ∀ g, Amplitude g → x.energyMap (f.particle (p.single g)) = p.single g)
    (h : SingleTransport p (x.J.trans x.energyMap)) :
    PoleCorrelation w ∧ ∃ r : Residues p f w, r.D = markOperator w ∧
      r.vacuum = fun j g => x.J (cutMark (lateShear c) S B j g) := by
  have hF : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  have hJ : x.J S.vac = S.vac := by
    have ho : x.o = S.vac := by
      change x.C.D.S.vacuum = _
      rw [x.Q.vacuum, hx]
      rfl
    rw [← ho]
    exact fieldMap_preserves_vacuum ha
  refine ⟨poleCorrelation_of_annular p _ S B hx hJ w h.annular, ?_⟩
  let d := cutMark (lateShear c) S B
  choose z hz using mark_compression p S B hx ha
  have gap (j : MarkKind) : ∀ g, Amplitude g →
      normAmp (z j g - g) ≤ (5/16 : ℝ) * normAmp g :=
    residue_gap_bound p (d j) (z j) (hz j).valid (hz j).projection
      (fun _ hg => cutMark_small p S B hF j hg) h.small
  have hd : (5/16 : ℝ) < 1/2 := by norm_num
  choose undo hu using fun j => residue_inverse p (z j) (hz j).valid (hz j).linear
    (hz j).congr hd (gap j)
  have hRate (a b : ℝ) (h₁ : 0 < a) (h₂ : a < b) (j : MarkKind) :=
    residue_annular_bounds p (d j) (z j) (hz j).valid (hz j).linear (hz j).multiplier
      (hz j).congr (hz j).real (fun _ hg => (cutMark_counts p _ S B hF j hg).1)
      (hz j).projection a b (fun ε hε =>
        (cutMark_annular p _ S B hF a b h₁ h₂ ε hε).mono fun _ hL => hL j)
      (h.annular a b h₁ h₂)
  refine ⟨{
    D := markOperator w
    operator := fun j g _ => graph_markOperator w j g
    vacuum := fun j g => x.J (d j g)
    derivative := fun j _ hg => cutMark_graph _ _ _ hx hJ w j hg.1
    extend := cutMark_extend p S B hF
    z := z
    undo := undo
    linear := fun j => (hz j).linear
    multiplier := fun j => (hz j).multiplier
    positive := fun j g hg => ⟨(hz j).valid g hg, (hu j g hg).1, (hu j g hg).2,
      residue_positive _ (hz j).valid hd (gap j) (hz j).real g hg⟩
    gap := ⟨_, hd, gap⟩
    image := ?_
    full := pole_particle p f he
    spectral := he
    bounds := ?_
  }, rfl, rfl⟩
  · intro j g hg
    apply x.energyMap.injective
    rw [pole_energyMap, he _ ((hz j).valid g hg)]
    exact (hz j).projection g hg
  · intro a b h₁ h₂ ε hε
    filter_upwards [hRate a b h₁ h₂ .real ε hε, hRate a b h₁ h₂ .imaginary ε hε,
      hRate a b h₁ h₂ .both ε hε] with L hr hi hb j
    cases j
    · exact hr
    · exact hi
    · exact hb

end QG.Scalar.Scattering
