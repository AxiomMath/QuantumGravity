import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureProfileLimit
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureChiralLogitEquiv
import QG.Scalar.Measurements.Area.Modular.AreaMonopoleLogitRealSpan

/-! The compact offset profile of each completed scalar logit real vector. -/

noncomputable section

open Filter Function MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null
open scoped ComplexConjugate ContDiff ENNReal Topology

namespace QG.Scalar.Laboratory

open private chiralComplex from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureChiralLogitScalar
open private chiralLogit_memLp chiralLogitProfile chiralLogit from
  QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureChiralLogitEquiv
open private areaOrbit_band areaInteriorLogitProfile_domain from
  QG.Scalar.Measurements.Area.Modular.AreaSignedMonopoleModularOrbit
open private test_radius from QG.Scalar.Measurements.Area.Modular.AreaMonopoleInteriorLogitIsometry
open private offsetMeasure positiveMeasure from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureProfileLimit

private def scalarConjugation : ℂ →ₗᵢ[ℝ] ℂ where
  toLinearMap := Complex.conjCLE.toLinearEquiv.toLinearMap
  norm_map' := Complex.norm_conj

/-- The completed scalar real chiral space uses the original fixed compact
interval and restricted Lebesgue measure, with its exact Fourier readback. -/
theorem areaEnclosureChiral_scalarProfile {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} (B : FlatInverse e H I)
    {v : Lp ℂ 2 (areaMonopoleLogitMeasure c)}
    (hv : v ∈ areaMonopoleLogitClosedRealSpan c) :
    ∃ f : Lp ℂ 2 (offsetMeasure I.A I.B),
      ‖f‖ ≤ (I.B+2-I.A) * Real.sqrt (2*Real.pi*c.hbar) * ‖v‖ ∧
      (∀ᵐ s ∂offsetMeasure I.A I.B, conj (f s) = f s) ∧
      areaEnclosureChiralLogitIsometry B v
        =ᵐ[positiveMeasure] areaEnclosureChiral (H := chiralComplex) c I.A I.B f := by
  change v ∈ closure (areaMonopoleLogitRealTests c) at hv
  obtain ⟨a, ha, hLim⟩ := mem_closure_iff_seq_limit.mp hv
  choose F hCompact hSmooth hEval using ha
  let T (n : ℕ) : AreaMonopoleLogitTest := ⟨F n,hCompact n,hSmooth n⟩
  let q (n : ℕ) (r : ℝ) : ℂ := chiralLogitProfile I (T n) r
  have hProfile (n : ℕ) :
      HasCompactSupport (chiralLogitProfile I (T n)) ∧
      support (chiralLogitProfile I (T n)) ⊆ Icc I.A I.B ∧
      ContDiff ℝ ∞ (chiralLogitProfile I (T n)) := by
    obtain ⟨_, hR⟩ := test_radius (T n)
    obtain ⟨hK,hI,hSupp,hS⟩ :=
      areaInteriorLogitProfile_domain (areaOrbit_band I) (hSmooth n) hR
    exact ⟨hK.of_isClosed_subset isClosed_closure hSupp,
      subset_closure.trans (hSupp.trans (hI.trans Ioo_subset_Icc_self)), hS⟩
  have hContinuous (n : ℕ) : Continuous (q n) :=
    Complex.continuous_ofReal.comp (hProfile n).2.2.continuous
  have hSupp (n : ℕ) : support (q n) ⊆ Icc I.A I.B := by
    intro r hr
    apply (hProfile n).2.1
    exact fun h => hr (by simp [q, h])
  have h₂ (n : ℕ) : MemLp (q n) 2 volume :=
    (hContinuous n).memLp_of_hasCompactSupport ((hProfile n).1.comp_left Complex.ofReal_zero)
  have hRead (n : ℕ) : areaEnclosureChiralLogitIsometry B (a n) =ᵐ[positiveMeasure]
      areaEnclosureChiral (H := chiralComplex) c I.A I.B (q n) := by
    rw [Lp.ext ((hEval n).trans (areaMonopoleLogitTestFrequency_ae c (T n)).symm),
      areaEnclosureChiralLogitIsometry_apply_test]
    exact (chiralLogit_memLp c I (T n)).coeFn_toLp
  obtain ⟨f, hf, hReal, hF⟩ :=
    areaEnclosureChiral_realProfile_limit (H := chiralComplex) c (areaOrbit_band I).le
      scalarConjugation (fun _ _ => map_mul (starRingEnd ℂ) _ _)
      (fun n => (hContinuous n).stronglyMeasurable) h₂ hSupp
      (fun n r => Complex.conj_ofReal (chiralLogitProfile I (T n) r))
      hRead ((areaEnclosureChiralLogitIsometry B).continuous.continuousAt.tendsto.comp hLim)
  exact ⟨f, by simpa only [LinearIsometry.norm_map] using hf, hReal, hF⟩

end QG.Scalar.Laboratory
