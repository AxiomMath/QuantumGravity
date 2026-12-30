import QG.Scalar.Scattering.Collision.Generators.FullDatedHard
import QG.Scalar.Integration.SlowRows.RegisteredLowerRadialEnds
import QG.Scalar.Scattering.Radial.RadialSelection

/-! Transport the hard estimates through the installed signed generator. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering.FullCollisionCoreBounds
open ScalarModel

open private installedCollision_operator_eq wave_eq_of_operator_eq from QG.Scalar.Integration.SlowRows.RegisteredLowerRadialEnds

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
  (h : FullCollisionCoreBounds p A) {f : Factors x} {w : Field x} {z : Residues p f w}

private def comparisonFactors (f : Factors x) : Factors h.fullSignedRealization :=
  ⟨f.particle, f.radial, f.regular, f.placement, f.binding, f.clockRotation,
    f.occupied, f.emission, f.symmetries⟩

private def comparisonField (w : Field x) : Field h.fullSignedRealization :=
  ⟨w.W, w.Φ, w.freeΦ, w.extend, w.dense, w.strong, w.physical, w.ordinary⟩

private def comparisonResidues (z : Residues p f w) :
    Residues h.fullSignedPackets (comparisonFactors h f) (comparisonField h w) :=
  ⟨z.D, z.operator, z.vacuum, z.derivative, z.extend, z.z, z.undo, z.linear, z.multiplier,
    z.positive, z.gap, z.image, z.full, z.spectral, z.bounds⟩

private def comparisonEnds (e : Ends z) : Ends (comparisonResidues h z) :=
  ⟨e.C, e.normalized, e.extendsBy⟩

private theorem comparisonCollision_eq (g : GeneratorLaw p A true) (t : ℝ) (v : x.H.E) :
    collision h.fullSignedRealization t v = collision x t v :=
  wave_eq_of_operator_eq (installedCollision_operator_eq h g).symm t v

private theorem comparisonTested_eq (g : GeneratorLaw p A true) (e : Ends z)
    {r s : ℕ} (i : EndKind r) (j : EndKind s) (u : Sector r) (v : Sector s)
    (t : Option Dates) :
    tested (comparisonEnds h e) i j u v t = tested e i j u v t := by
  cases t with
  | none =>
    change ⟪p.inject s v, collision h.fullSignedRealization 1 (p.inject r u)⟫_ℂ =
      ⟪p.inject s v, collision x 1 (p.inject r u)⟫_ℂ
    exact congrArg (fun y => ⟪p.inject s v, y⟫_ℂ)
      (comparisonCollision_eq h g 1 (p.inject r u))
  | some t =>
    cases i <;> cases j <;> rfl

private theorem comparisonHardError_eq (g : GeneratorLaw p A true) (e : Ends z)
    {r s : ℕ} (i : EndKind r) (j : EndKind s) (u : Sector r) (v : Sector s)
    (a : ℝ) (t : Option Dates) :
    hardError (comparisonEnds h e) i j u v a t = hardError e i j u v a t := by
  simp only [hardError, transition, comparisonTested_eq h g]
  rfl

private theorem comparisonDated_eq (e : Ends z) {n : ℕ} (i : EndKind n)
    (t : ℝ) (u : Sector n) :
    datedEnergyColumn (comparisonEnds h e) i t u = datedEnergyColumn e i t u := by
  cases i <;> rfl

private theorem comparisonCorrection_eq (e : Ends z) {n : ℕ} (i : EndKind n)
    (t : ℝ) (u : Sector n) :
    markedEnergyCorrection (comparisonEnds h e) i t u = markedEnergyCorrection e i t u := by
  simp only [markedEnergyCorrection, comparisonDated_eq]; rfl

include h in
/-- The signed comparison and the actual cut have the same stationary
pairings when their generators agree on the collision core. -/
theorem hardError_undated_installed (g : GeneratorLaw p A true)
    (hreserve : OrdinaryBandReserve p A)
    (hcharge : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ y in 𝓝[>] (0 : ℝ),
      |A.u y / y - 1| ≤ B * y * (1 + |Real.log y|))
    (e : Ends z) (d : ℕ) (hd : 4 ≤ d) :
    ∃ b : ℝ, ∀ r s, 2 ≤ r → 2 ≤ s → r+s = d →
      ∀ U : Set (Shell r), ∀ V : Set (Shell s), Hard U V →
      ∃ B : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u v, supported U u → supported V v →
        Integrable (contraction (treeEntry c) (symmetrize u) (symmetrize v)) (p.measure r s) ∧
        hardError e none none u v a none ≤ B * a^d * (1+|Real.log a|)^b *
          normSector (cartesian c u) * normSector (cartesian c v) := by
  have he := h.hardError_undated_full hreserve hcharge (comparisonEnds h e) d hd
  obtain ⟨b, he⟩ := he
  refine ⟨b, fun r s hr hs hrs U V hUV => ?_⟩
  obtain ⟨B, he⟩ := he r s hr hs hrs U V hUV
  refine ⟨B, ?_⟩
  filter_upwards [he] with a ha u v hu hv
  exact ⟨(ha u v hu hv).1,
    (comparisonHardError_eq h g e none none u v a none) ▸ (ha u v hu hv).2⟩

include h in
/-- The dated comparison uses the same ends and the same energy transport. -/
theorem hardEstimates_of_installedPairings (g : GeneratorLaw p A true)
    (hreserve : OrdinaryBandReserve p A)
    (hcharge : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ y in 𝓝[>] (0 : ℝ),
      |A.u y / y - 1| ≤ B * y * (1 + |Real.log y|))
    (e : Ends z)
    (hdates : ∀ d ≥ 4, ∃ b P : ℝ, 0 < P ∧ UniformDatedEnergyPairings e d b P) :
    HardEstimates e := by
  have hd' : ∀ d ≥ 4, ∃ b P : ℝ, 0 < P ∧
      UniformDatedEnergyPairings (comparisonEnds h e) d b P := by
    intro d hd
    obtain ⟨b, P, hP, he⟩ := hdates d hd
    refine ⟨b, P, hP, fun r s hr hs hrs U V hUV F G hF hG => ?_⟩
    obtain ⟨B, hB, he⟩ := he r s hr hs hrs U V hUV F G hF hG
    refine ⟨B, hB, ?_⟩
    filter_upwards [he] with a ha t ht u hu v hv i j
    rw [comparisonTested_eq h g, comparisonDated_eq, comparisonDated_eq,
      comparisonCorrection_eq, comparisonCorrection_eq]
    exact ha t ht u hu v hv i j
  have he := h.hardEstimates_of_datedEnergyPairings hreserve hcharge _ hd'
  intro d hd
  obtain ⟨b, P, hP, he⟩ := he d hd
  refine ⟨b, P, hP, fun r s hr hs hrs U V hUV => ?_⟩
  obtain ⟨⟨B, hstat⟩, he⟩ := he r s hr hs hrs U V hUV
  refine ⟨⟨B, ?_⟩, ?_⟩
  · filter_upwards [hstat] with a ha u v hu hv
    exact ⟨(ha u v hu hv).1,
      (comparisonHardError_eq h g e none none u v a none) ▸ (ha u v hu hv).2⟩
  · intro F G hF hG
    obtain ⟨C, he⟩ := he F G hF hG
    refine ⟨C, ?_⟩
    filter_upwards [he] with a ha t ht u hu v hv i j
    exact (comparisonHardError_eq h g e i j u v a (some t)) ▸ (ha t ht u hu v hv i j)

end QG.Scalar.Scattering.FullCollisionCoreBounds

namespace QG.Scalar.Scattering.RadialRegistration
namespace Selection
open ScalarModel Witness Boson QG.Approximation Canonical
open private installedBounds from QG.Scalar.Scattering.Collision.Generators.FullSignedComparison

variable {c : Constants} {A : CollisionData} {T : ℝ}
  {D : SmoothMixedCollision c A T}
  (S : Selection c (adjusted A D.adjustment))
  {F : FactorFamily (elementaryBoundary c)} {P : WeightedAxes} {m : ℕ → ℕ}
  {plan : CutPlan F.finalLaws P m} {o : OperatingData completedHilbert}

local notation "ops" => operating S.core o
local notation "Y" => QG.Scalar.Integration.finalCut F plan ops
local notation "q" => atCut F plan ops S.core.fullSignedPackets

variable {w : ScalarModel.Field (QG.Scalar.Integration.finalCut F plan (operating S.core o))}
  {z : Residues (atCut F plan (operating S.core o) S.core.fullSignedPackets)
    (QG.Scalar.Integration.registeredFactors F plan (operating S.core o)) w}

set_option maxHeartbeats 1600000 in
/-- The undated bound on the installed packets follows from the signed
collision and the original reserves, uniformly over each hard support. -/
theorem hardError_undated (e : Ends z) (d : ℕ) (hd : 4 ≤ d) :
    ∃ b : ℝ, ∀ r s, 2 ≤ r → 2 ≤ s → r+s = d →
      ∀ U : Set (Shell r), ∀ V : Set (Shell s), Hard U V →
      ∃ B : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u v, supported U u → supported V v →
        Integrable (contraction (treeEntry c) (symmetrize u) (symmetrize v)) ((q).measure r s) ∧
        hardError e none none u v a none ≤ B * a^d * (1+|Real.log a|)^b *
          normSector (cartesian c u) * normSector (cartesian c v) := by
  let h := coreBounds F plan ops (installedBounds S.core)
  have hr := (D.installation q).2.2.2.1
  have g : GeneratorLaw q (adjusted A D.adjustment) true := S.core.fullSignedRealization_generator
  exact h.hardError_undated_installed g hr D.solution.chargePrice e d hd

set_option maxHeartbeats 1600000 in
/-- Supply the four radial pairings on this same cut, with the original
quantifier order, to obtain the full quantitative physical-date result. -/
theorem hardEstimates_of_datedEnergyPairings (e : Ends z)
    (hdates : ∀ d ≥ 4, ∃ b P : ℝ, 0 < P ∧ UniformDatedEnergyPairings e d b P) :
    HardEstimates e := by
  let h := coreBounds F plan ops (installedBounds S.core)
  have hr := (D.installation q).2.2.2.1
  have g : GeneratorLaw q (adjusted A D.adjustment) true := S.core.fullSignedRealization_generator
  exact h.hardEstimates_of_installedPairings g hr D.solution.chargePrice e hdates

end Selection
end QG.Scalar.Scattering.RadialRegistration
