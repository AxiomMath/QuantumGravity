import QG.Scalar.Dynamics.Einstein.Opening.OpeningFamily
import QG.Scalar.Geometry.Dirichlet.StrongBounds
import QG.Scalar.Geometry.Normalization.WeakSlope

/-! A compact cover by simultaneous entrance and energy neighborhoods. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Witness Boson QG.Approximation Canonical.BH.RegularFlow
open QG.Scalar.Geometry (energyData_smul coordinates_add coordinates_smul xNorm_le_coordinates)
open QG.Scalar.Geometry.Dirichlet (x_sub coordinates_sub)
open private energyData_add from QG.Scalar.Geometry.Normalization.LabelHessian

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {c : Constants} {r₀ cap horizon : ℝ}
    (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon) {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert)

local notation "X₀" => D.final F p o

/-- The local entrance and energy tests on one compact finite-plane set
hold throughout that set at one eventual scale. -/
theorem opening_positive_cover {n : ℕ} (z : Fin n → Label) {K : Set Label}
    (hK : IsCompact K) (hSpan : K ⊆ Submodule.span ℝ (range z))
    (hSmall : ∀ a ∈ K, smallData D.s a) {δ : ℝ} (hδ : 0 < δ) (test : ℝ → Label → Prop)
    (localTest : ∀ a ∈ K, ∃ ρ > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ b ∈ K,
      xNorm 2 (energyData c b - energyData c a) ≤ ρ →
      |(X₀).Q.cutoff.chart.energy b - (X₀).Q.cutoff.chart.energy a| ≤ δ → test L b) :
    ∀ᶠ L : ℝ in atTop, ∀ a ∈ K, test L a := by
  classical
  let V := Submodule.span ℝ (range z)
  let q : K → V := fun a => ⟨a.val, hSpan a.property⟩
  let A : V →ₗ[ℝ] Phase :=
    { toFun := fun a => coordinates 2 (energyData c a)
      map_add' := by
        intro a b
        change coordinates 2 (energyData c ((a : Label) + b)) = _
        rw [energyData_add, coordinates_add (Canonical.CarrierLabels.smoothLabels c a 2)
          (Canonical.CarrierLabels.smoothLabels c b 2)]
      map_smul' := by
        intro s a
        change coordinates 2 (energyData c (s • (a : Label))) = s • coordinates 2 (energyData c a)
        rw [energyData_smul, coordinates_smul s (Canonical.CarrierLabels.smoothLabels c a 2)] }
  let Z := A ∘ q
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite _ (finite_range z)
  have hZ : Continuous Z := A.continuous_of_finiteDimensional.comp
    (show Continuous q from continuous_subtype_val.subtype_mk _)
  let C : ℝ := Real.sqrt (Fintype.card ScalarModel.Component)
  have hInput (a b : K) : xNorm 2 (energyData c b - energyData c a) ≤ C * ‖Z b - Z a‖ := by
    have ha := Canonical.CarrierLabels.smoothLabels c a 2
    have hb := Canonical.CarrierLabels.smoothLabels c b 2
    have h := xNorm_le_coordinates (x_sub hb ha)
    rw [coordinates_sub hb ha] at h
    exact h
  let f : K → ℝ := fun a => (X₀).Q.cutoff.chart.energy a
  have hf : Continuous f := by
    let e := D.background F p o
    obtain ⟨g, hg, hgEq⟩ := e.strongAnalytic.energy
    have hBall (a : K) : inBall e.radius (energyData c a) :=
      (D.entrance a (hSmall a a.property)).2.2.1
    have hEnergy : g ∘ Z = f := by
      funext a
      exact (hgEq _ (hBall a)).trans (e.agrees a (hSmall a a.property) (hBall a))
    rw [← hEnergy]
    exact hg.continuousOn.comp_continuous hZ fun a => ⟨_, hBall a, rfl⟩
  have hLocal (a : K) := localTest a.val a.property
  choose ρ hρ hTest using hLocal
  let U (a : K) : Set K := {b | C * ‖Z b - Z a‖ < ρ a ∧ |f b - f a| < δ}
  have hOpen (a : K) : IsOpen (U a) :=
    (isOpen_lt (continuous_const.mul (hZ.sub continuous_const).norm) continuous_const).inter
      (isOpen_lt (hf.sub continuous_const).abs continuous_const)
  have hCover : (univ : Set K) ⊆ ⋃ a, U a := by
    intro a _
    refine mem_iUnion.mpr ⟨a, ?_⟩
    change C * ‖Z a - Z a‖ < ρ a ∧ |f a - f a| < δ
    simpa only [sub_self, norm_zero, mul_zero, abs_zero] using And.intro (hρ a) hδ
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover U hOpen hCover
  filter_upwards [(eventually_all_finset S).mpr (fun a _ => hTest a)] with L hL b hb
  let b₀ : K := ⟨b, hb⟩
  obtain ⟨a, ha⟩ := mem_iUnion.mp (hS (mem_univ b₀))
  obtain ⟨haS, hNear⟩ := mem_iUnion.mp ha
  exact hL a haS b hb ((hInput a b₀).trans hNear.1.le) hNear.2.le

end QG.Scalar.Dynamics.Einstein
