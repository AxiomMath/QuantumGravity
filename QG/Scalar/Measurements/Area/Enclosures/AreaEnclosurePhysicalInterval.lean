import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureSpectralCut
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureScreenPropagation
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Completion of the interval propagation on the actual Cartesian screen. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null
open QG.Scalar.Barriers QG.Scalar.Evaporation.TerminalAngularTranslation
open scoped Classical ContDiff Topology

namespace QG.Scalar.Laboratory.Enlargement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Propagation of the complex combinations is closed in the product
Hilbert norm, with the original spectral cut and constants. -/
theorem complexPropagation_closure {K : Submodule ℝ E}
    {P : E →L[ℂ] E} {B α : ℝ} (hα : 0 ≤ α) (hα₁ : α ≤ 1)
    (h : ComplexPropagation K P B α) :
    ComplexPropagation K.topologicalClosure P B α := by
  intro f hf g hg
  let u : E × E → E := fun p => p.1 + Complex.I • p.2
  let M : E × E → ℝ := fun p => ‖p.1‖ + ‖p.2‖
  have hu : Continuous u := by unfold u; fun_prop
  have hM : Continuous M := by unfold M; fun_prop
  have hMain : IsClosed {p : E × E | ‖u p‖ ≤ Real.exp B * M p ^ (1-α) * ‖P (u p)‖ ^ α} :=
    isClosed_le hu.norm ((continuous_const.mul
      (Real.continuous_rpow_const (sub_nonneg.mpr hα₁) |>.comp hM)).mul
        (Real.continuous_rpow_const hα |>.comp (P.continuous.comp hu).norm))
  have hSub : (K : Set E) ×ˢ (K : Set E) ⊆
      {p : E × E | ‖u p‖ ≤ Real.exp B * M p ^ (1-α) * ‖P (u p)‖ ^ α} := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    exact h x hx y hy
  have hClose := closure_minimal hSub hMain
  rw [closure_prod_eq] at hClose
  exact hClose (show (f,g) ∈ closure (K : Set E) ×ˢ closure (K : Set E) from ⟨hf,hg⟩)

section Cartesian

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {H : Harmonics} {I : Band}

/-- The existing completed compact-interval real label space on the actual
Cartesian screen, using the installed angular and radial isometry. -/
def screenInterval (B : FlatInverse e H I) (t : ℝ) : Submodule ℝ dialScreen :=
  (areaAngularLogitReal ModeIndex c).comap
    ((areaEnclosureChiralScreenEquiv B t).symm.toLinearEquiv.toLinearMap.restrictScalars ℝ)

theorem screenInterval_closed (B : FlatInverse e H I) (t : ℝ) :
    IsClosed (screenInterval B t : Set dialScreen) :=
  (areaAngularLogitReal_isClosed ModeIndex c).preimage
    (areaEnclosureChiralScreenEquiv B t).symm.continuous

theorem screenInterval_separated (B : FlatInverse e H I) (t : ℝ) :
    Separated (screenInterval B t) := by
  intro f hf g hg he
  let A := (areaEnclosureChiralScreenEquiv B t).symm
  have h := congrArg A he
  rw [map_add, map_smul, map_zero] at h
  obtain ⟨h₁,h₂⟩ := areaAngularLogitReal_separating c hf hg h
  exact ⟨A.injective (h₁.trans (map_zero A).symm), A.injective (h₂.trans (map_zero A).symm)⟩

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
theorem screenInterval_tomitaGraph (B : FlatInverse e H I) (t : ℝ) :
    tomitaGraph (screenInterval B t) = areaEnclosureChiralScreenTomita B t := by
  let A := areaEnclosureChiralScreenEquiv B t
  rw [areaEnclosureChiralScreenTomita, areaAngularLogitTomita_coordinates]
  ext uv
  constructor
  · rintro ⟨f,hf,g,hg,h₁,h₂⟩
    refine ⟨_, ⟨(A.symm f,A.symm g),⟨hf,hg⟩,rfl⟩,?_⟩
    apply Prod.ext
    · change A (A.symm f + Complex.I • A.symm g) = uv.1
      rw [map_add, map_smul, A.apply_symm_apply, A.apply_symm_apply, h₁]
    · change A (A.symm f - Complex.I • A.symm g) = uv.2
      rw [map_sub, map_smul, A.apply_symm_apply, A.apply_symm_apply, h₂]
  · rintro ⟨_, ⟨⟨f,g⟩,⟨hf,hg⟩,rfl⟩,rfl⟩
    change ∃ f' ∈ screenInterval B t, ∃ g' ∈ screenInterval B t,
      A (f + Complex.I • g) = f' + Complex.I • g' ∧
      A (f - Complex.I • g) = f' - Complex.I • g'
    have hf' : A f ∈ screenInterval B t := by
      change A.symm (A f) ∈ areaAngularLogitReal ModeIndex c
      rwa [A.symm_apply_apply]
    have hg' : A g ∈ screenInterval B t := by
      change A.symm (A g) ∈ areaAngularLogitReal ModeIndex c
      rwa [A.symm_apply_apply]
    exact ⟨A f,hf',A g,hg',by rw [map_add,map_smul],by rw [map_sub,map_smul]⟩

set_option backward.isDefEq.respectTransparency false in
theorem screenInterval_complexDomain_dense (B : FlatInverse e H I) (t : ℝ) :
    Dense (complexDomain (screenInterval B t)) := by
  have hDomain := tomitaGraph_domain (screenInterval B t)
  rw [← hDomain, screenInterval_tomitaGraph]
  exact areaEnclosureChiralScreenTomita_dense_domain B t

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
/-- The installed physical Fourier estimate holds on the original closed
real interval space, with the same exponent for every R ≥ 1. -/
theorem screenInterval_complexPropagation (B : FlatInverse e H I) (t : ℝ) :
    ∃ A > (0 : ℝ), ∀ R ≥ (1 : ℝ),
      ComplexPropagation (screenInterval B t) (areaEnclosureScreenMomentum.P (Ioi R))
        (A * R) areaRadialPropagationExponent := by
  obtain ⟨A, hA, hProp⟩ := areaEnclosureChiralScreen_propagation B t
  refine ⟨A, hA, ?_⟩
  intro R hR f hf g hg
  let U := areaEnclosureChiralScreenEquiv B t
  have hf' : U.symm f ∈ areaAngularLogitReal ModeIndex c := hf
  have hg' : U.symm g ∈ areaAngularLogitReal ModeIndex c := hg
  have h := hProp (U.symm f) (U.symm g) hf' hg' R hR
  change ‖U (U.symm f + Complex.I • U.symm g)‖ ≤ Real.exp (A * R) *
    (‖U.symm f‖ + ‖U.symm g‖) ^ (1 - areaRadialPropagationExponent) *
    ‖areaEnclosureScreenMomentum.P (Ioi R) (U (U.symm f + Complex.I • U.symm g))‖ ^
      areaRadialPropagationExponent at h
  rw [map_add, map_smul, U.apply_symm_apply, U.apply_symm_apply, U.symm.norm_map, U.symm.norm_map] at h
  exact h

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
/-- Physical enclosure standardness at every funded frequency cutoff,
for the fixed space of the supplied white conjugation on the same
Cartesian carrier. -/
theorem screenInterval_enlargement (B : FlatInverse e H I) (t R : ℝ) (hR : 1 ≤ R)
    (J : dialScreen ≃ₛₗᵢ[starRingEnd ℂ] dialScreen) :
    let K := screenInterval B t
    let C_R := lowBandReal (areaEnclosureScreenMomentum.P (Iic R)) J
    let H_R := K ⊔ C_R
    Disjoint K C_R ∧ IsClosed (H_R : Set dialScreen) ∧ Separated H_R ∧
    IsClosed (tomitaGraph H_R) ∧ Dense (Prod.fst '' tomitaGraph H_R) ∧
    ∀ ⦃v w w' : dialScreen⦄,
      (v, w) ∈ tomitaGraph H_R → (v, w') ∈ tomitaGraph H_R → w = w' := by
  obtain ⟨A, hA, hProp⟩ := screenInterval_complexPropagation B t
  exact standard_sum_lowBand areaEnclosureScreenMomentum R J (screenInterval B t)
    areaRadialPropagationExponent_mem.1 areaRadialPropagationExponent_mem.2.le
    (screenInterval_closed B t) (screenInterval_separated B t)
    (screenInterval_complexDomain_dense B t) (hProp R hR)

end Cartesian

end QG.Scalar.Laboratory.Enlargement
