import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureAmplifiedAdditiveForm

/-! Uniform physical form comparison on the exact amplified spectrum. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Recognition QG.Spectral
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory.Enlargement

variable {c₀ : Constants} {x : Realized c₀} {e : QG.Canonical.Background x}
  {H : Harmonics} {I : Band}

set_option maxHeartbeats 1400000 in
/-- In every finite mixed occupation the additive root on the amplified
Fock spectrum obeys the original one-particle comparison constant. -/
theorem physical_enlarged_amplifiedAdditiveForm_bound (B : FlatInverse e H I) (t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R ≥ (1 : ℝ), ∀ KR : Spectrum areaEnclosureScreenHilbert,
      TomitaSpectralForm KR (tomitaGraph (screenInterval B t ⊔ screenWhiteBand R)) →
      ∀ (W : Spectrum x.H), W.nonnegative →
        coherentWeightGraph x.F (KR.mult ((Real.sqrt 3 : ℂ) • enclosureFourthWeight)) ⊆
          (W.operator.graph : Set (x.H.E × x.H.E)) →
      ∀ {ι : Type*} [Fintype ι] (a p : ι → dialScreen),
        (∀ i, Graph (positiveMomentRoot areaEnclosureScreenMomentum) (a i) (p i)) →
        ∀ (n : ℕ) (d : ι → ℂ),
          ∃ r : x.H.E, Graph (amplifiedAdditiveRoot W n)
            (∑ i, d i • screenExpOccupation x.F n (a i)) r ∧
            ‖r‖ ^ 2 ≤ C * (R * (n : ℝ) * ‖∑ i, d i • screenExpOccupation x.F n (a i)‖ ^ 2 +
              coherentOccupationForm n a p d) := by
  obtain ⟨C,hC,hBound⟩ := physical_enlarged_mixed_occupation_moment B t
  refine ⟨C,hC,fun R hR KR hKR W hW hGraph _ _ a p hp n d => ?_⟩
  obtain ⟨q,hq,hCompare⟩ := hBound R hR KR hKR a p hp
  obtain ⟨r,hr,hNorm⟩ := amplifiedOccupation_additiveForm x.F KR W hW hGraph n a q hq d
  exact ⟨r,hr,hNorm.le.trans (hCompare n d)⟩

end QG.Scalar.Laboratory.Enlargement
