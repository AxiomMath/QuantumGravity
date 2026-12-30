import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCommutantWeighted
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureEnlargedMoment

/-! The Tomita form follows from the exact polar graph on the same spectrum. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Recognition QG.Spectral
open scoped ClosedSubmodule ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory.Enlargement

open private anti_inner from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureTomitaSpectrum

private theorem negativeExp_half_square {H : Hilbert} (K : Spectrum H) (v w : H.E) :
    Graph (K.mult (fun k => (Real.exp (-k) : ℂ))) v w ↔
      ∃ r, Graph (K.mult (enclosureExpSymbol (-(1/2)))) v r ∧
        Graph (K.mult (enclosureExpSymbol (-(1/2)))) r w := by
  let f := enclosureExpSymbol (-(1/2))
  let g (k : ℝ) : ℂ := Real.exp (-k)
  have hf : Measurable f := enclosureExpSymbol_measurable _
  have hg : Measurable g := by dsimp [g]; fun_prop
  have hsq : f * f = g := by
    funext k
    change (Real.exp ((-(1/2) : ℝ) * k) : ℂ) * (Real.exp ((-(1/2) : ℝ) * k) : ℂ) = _
    rw [← Complex.ofReal_mul, ← Real.exp_add, show (-(1/2) : ℝ) * k + (-(1/2)) * k = -k by ring]
  change Graph (K.mult g) v w ↔ ∃ r, Graph (K.mult f) v r ∧ Graph (K.mult f) r w
  constructor
  · intro hw
    let := K.finite v
    have hi := (K.domain g hg v).mp hw.choose
    have hd : v ∈ (K.mult f).domain := by
      apply (K.domain f hf v).mpr
      apply ((integrable_const (1 : ℝ)).add hi).mono' (hf.norm.pow_const 2).aestronglyMeasurable
      apply Filter.Eventually.of_forall
      intro k
      have he : ‖f k‖ ^ 2 = ‖g k‖ := by
        rw [← hsq, Pi.mul_apply, norm_mul, pow_two]
      rw [Real.norm_of_nonneg (sq_nonneg _), he]
      change ‖g k‖ ≤ 1 + ‖g k‖ ^ 2
      nlinarith only [sq_nonneg (‖g k‖ - 1 / 2)]
    obtain ⟨r, hr⟩ := graphExists.mp hd
    exact ⟨r, hr, (graphProduct hf hf hr).mpr (hsq.symm ▸ hw)⟩
  · rintro ⟨r, hr, he⟩
    exact hsq ▸ (graphProduct hf hf hr).mp he

/-- Full polar graph equality supplies the Tomita form on its given
spectrum, by self-adjointness of the negative exponential half-power. -/
theorem tomitaSpectralForm_of_polarGraph {H : Hilbert}
    (S : Submodule ℝ H.E) (KR : Spectrum H) (J : H.E ≃ₛₗᵢ[starRingEnd ℂ] H.E)
    (hPolar : ∀ v a : H.E, (v,a) ∈ tomitaGraph S ↔
      Graph (KR.mult (enclosureExpSymbol (-(1/2)))) v (J.symm a)) :
    TomitaSpectralForm KR (tomitaGraph S) := by
  intro v w
  rw [negativeExp_half_square]
  let T := KR.mult (enclosureExpSymbol (-(1/2)))
  have hT : IsSelfAdjoint T :=
    KR.real (fun k => Real.exp ((-(1/2) : ℝ) * k)) (by fun_prop)
  have hInner (a b : H.E) : ⟪a,b⟫_ℂ = ⟪J.symm b,J.symm a⟫_ℂ := by
    rw [anti_inner, inner_conj_symm]
  have hTest (a : H.E) : Graph T (J.symm a) w ↔
      ∀ y b : H.E, (y,b) ∈ tomitaGraph S → ⟪a,b⟫_ℂ = ⟪y,w⟫_ℂ := by
    rw [selfAdjointGraph hT]
    constructor
    · intro h y b hb
      have he := h y (J.symm b) ((hPolar y b).mp hb)
      rw [hInner a b]
      simpa only [inner_conj_symm] using (congrArg (starRingEnd ℂ) he).symm
    · intro h y r hr
      have hb : (y,J r) ∈ tomitaGraph S :=
        (hPolar y (J r)).mpr (by simpa only [J.symm_apply_apply] using hr)
      have he := h y (J r) hb
      rw [hInner a (J r), J.symm_apply_apply] at he
      simpa only [inner_conj_symm] using (congrArg (starRingEnd ℂ) he).symm
  constructor
  · rintro ⟨r,hr,hRw⟩
    have he := J.symm_apply_apply r
    exact ⟨J r, (hPolar v (J r)).mpr (he.symm ▸ hr), (hTest (J r)).mp (he.symm ▸ hRw)⟩
  · rintro ⟨a,ha,h⟩
    exact ⟨J.symm a, (hPolar v a).mp ha, (hTest a).mpr h⟩

/-- The original polar graph returned by the complementary half-quarter
construction supplies the required physical form on its identical `KR`. -/
theorem physical_enlarged_tomitaSpectralForm_of_polarGraph
    {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
    {H : Harmonics} {I : Band} (B : FlatInverse e H I) (t R : ℝ) (hR : 1 ≤ R)
    (KR : Spectrum areaEnclosureScreenHilbert) (J : dialScreen ≃ₛₗᵢ[starRingEnd ℂ] dialScreen)
    (hPolar : ∀ v a : dialScreen,
      (v,a) ∈ tomitaGraph (physical_enlargedStandard B t R hR).toClosedSubmodule.toSubmodule ↔
        Graph (KR.mult (enclosureExpSymbol (-(1/2)))) v (J.symm a)) :
    TomitaSpectralForm KR (tomitaGraph (screenInterval B t ⊔ screenWhiteBand R)) :=
  tomitaSpectralForm_of_polarGraph _ KR J hPolar

end QG.Scalar.Laboratory.Enlargement
