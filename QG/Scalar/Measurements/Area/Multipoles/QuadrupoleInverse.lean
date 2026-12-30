import QG.Scalar.Measurements.Area.Multipoles.QuadrupolePairing
import QG.Scalar.Measurements.Area.Multipoles.DipoleAdmission

/-! Identification of the full marked inverse on the five degree-two rows. -/

noncomputable section
open MeasureTheory Set
open scoped Topology ContDiff ComplexConjugate ENNReal

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Null
open private compact_iteratedDeriv from QG.Scalar.Measurements.Area.Modular.AreaInverse
open private dipole_compact_profile from QG.Scalar.Measurements.Area.Multipoles.DipoleAdmission

/-- A profile supported on one of the five real scalar quadrupoles. -/
def scalarQuadrupoleProfile (i : Fin 5) (g : ℝ → ℝ) : Profile := by
  classical
  exact fun j => if j = scalarQuadrupoleMode i then g else 0

/-- The single degree-two entry carries exactly the smooth compact profile
data required by the certified inverse. -/
theorem smoothList_scalarQuadrupoleProfile (i : Fin 5) {I : Band} {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range) :
    smoothList (scalarQuadrupoleProfile i g) I.range := by
  classical
  have hc := dipole_compact_profile hs
  refine ⟨⟨tsupport g, hc, hs, ?_⟩, ?_, ?_⟩
  · intro j
    by_cases hj : j = scalarQuadrupoleMode i <;> simp [scalarQuadrupoleProfile, hj]
  · intro j n
    by_cases hj : j = scalarQuadrupoleMode i
    · simp only [scalarQuadrupoleProfile, hj, ite_true]
      exact hg.of_le (by simp)
    · rw [scalarQuadrupoleProfile, ite_eq_right hj]
      exact contDiff_const (c := (0 : ℝ))
  · intro n m
    rw [tsum_eq_single (scalarQuadrupoleMode i)]
    · simp only [scalarQuadrupoleProfile, ite_true]
      have hi : Integrable (fun r => (iteratedDeriv n g r)^2) := by
        apply ((hg.continuous_iteratedDeriv n (by simp)).pow 2).integrable_of_hasCompactSupport
        simpa only [pow_two] using
          (compact_iteratedDeriv hc n).mul_right (f' := iteratedDeriv n g)
      exact (hi.const_mul ((((scalarQuadrupoleMode i).degree : ℝ)+1)^m)).lintegral_lt_top
    · intro j hj
      simp [scalarQuadrupoleProfile, hj]

private theorem transformShape_quadrupole (i : Fin 5) (g : ℝ → ℝ) :
    transformShape (scalarQuadrupoleProfile i g) = scalarQuadrupoleProfile i g := by
  classical
  funext j
  by_cases h : j = scalarQuadrupoleMode i
  · subst j
    simp [transformShape, scalarQuadrupoleMode]
  · have h0 : tensorT (0 : ℝ → ℝ) = 0 := by funext r; simp [tensorT]
    simp [transformShape, scalarQuadrupoleProfile, h, h0]

private theorem hasSum_scalarQuadrupole_flux (c : Constants) (H : Harmonics) (I : Band)
    (i : Fin 5) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range)
    {z : Amp} (hz : Annular z) {U : ℝ → Rays} (hU : Canonical.FlatCone.RaysAt c I z U) :
    HasSum (fun j => ∫ r in Ioi 0, deriv (Canonical.FlatCone.profile c H z U j) r *
        transformShape (scalarQuadrupoleProfile i g) j r)
      (c.hbar * (pairAmp z (scalarQuadrupoleAmplitude c H I i g)).im) := by
  classical
  rw [transformShape_quadrupole, ← (scalarQuadrupoleAmplitude_modeFlux c H I i hg hs hz hU).2]
  let f := fun j => ∫ r in Ioi 0, deriv (Canonical.FlatCone.profile c H z U j) r *
    scalarQuadrupoleProfile i g j r
  have h0 : ∀ j ≠ scalarQuadrupoleMode i, f j = 0 := by
    intro j hj
    simp [f, scalarQuadrupoleProfile, hj]
  simpa only [f, scalarQuadrupoleProfile, ite_true] using hasSum_single (scalarQuadrupoleMode i) h0

/-- Every assigned degree-two inverse column agrees almost everywhere with
the explicit amplitude, by uniqueness against the matched annular tests. -/
theorem scalarQuadrupoleAmplitude_inverse_eq {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {H : Harmonics} {I : Band}
    (B : Canonical.Null.FlatInverse e H I) (i : Fin 5) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range) :
    B.test (scalarQuadrupoleProfile i g) =ᵐ[volume] scalarQuadrupoleAmplitude c H I i g := by
  have hY := smoothList_scalarQuadrupoleProfile i hg hs
  apply amplitude_eq_of_annular_im (B.finite _ hY).1
    (scalarQuadrupoleAmplitude_admissible c H I i hg hs)
  intro z hz
  obtain ⟨U, hU, hB⟩ := B.duality z hz
  exact mul_left_cancel₀ c.quantum.ne'
    ((hB _ hY).2.unique (hasSum_scalarQuadrupole_flux c H I i hg hs hz hU))

/-- The certified marked inverse has the exact complex Gram on the five
quadrupoles, including pairs of distinct rows and distinct radial profiles. -/
theorem scalarQuadrupoleInverse_gram {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {H : Harmonics} {I : Band}
    (B : Canonical.Null.FlatInverse e H I) (i j : Fin 5)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfs : tsupport f ⊆ I.range) (hgs : tsupport g ⊆ I.range) :
    pairAmp (B.test (scalarQuadrupoleProfile i f)) (B.test (scalarQuadrupoleProfile j g)) =
      (if i = j then 1 else 0) * ((2 / (c.hbar : ℂ)) *
        ∫ ξ in Ioi (0 : ℝ), (ξ : ℂ) * (conj (transform1 f ξ) * transform1 g ξ)) := by
  rw [← scalarQuadrupoleAmplitude_gram c H I i j hf hg hfs hgs]
  unfold pairAmp
  apply integral_congr_ae
  filter_upwards [scalarQuadrupoleAmplitude_inverse_eq B i hf hfs,
    scalarQuadrupoleAmplitude_inverse_eq B j hg hgs] with k hkf hkg
  rw [hkf, hkg]

end QG.Scalar.Laboratory
