import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickFock
import QG.Scalar.Dynamics.Radiation.Counting.LargeMomentsTangent
import QG.Scalar.Fields.Operators.Extension

/-! Transport of ordered physical field products by the fitted implementer. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields QG.Scalar.Laboratory

private abbrev Labels (ι : Type*) := ι → {f : Amp // Amplitude f}

/-- Covariance of the fitted Weyl lines transports every maximal graph
in a finite product, including before taking a vacuum expectation. -/
theorem fockFieldGraphs_of_weyl {H : Hilbert} {ι : Type*} (S : Sectors H)
    (V : Unitary H H) (g h : Labels ι)
    (Lg : ∀ i, OneDateLadder S (g i).val) (Lh : ∀ i, OneDateLadder S (h i).val)
    (hW : ∀ i (t : ℝ) v, S.displacement (t • (Complex.I • (g i).val)) (V v) =
      V (S.displacement (t • (Complex.I • (h i).val)) v))
    {v y : H.E} (xs : List ι)
    (hy : fieldGraphs (fun i => (Lh i).Y) v xs y) :
    fieldGraphs (fun i => (Lg i).Y) (V v) xs (V y) := by
  induction xs generalizing y with
  | nil => exact congrArg V hy
  | cons i rest ih =>
    obtain ⟨z,hz,hzy⟩ := hy
    refine ⟨V z,ih hz,?_⟩
    exact (transferGraph (stone_law (Lh i).vertical (Lg i).vertical V (hW i))
      Complex.continuous_ofReal.measurable z y).mp hzy

private theorem displacement_vacuum_vertical {H : Hilbert} (S : Sectors H)
    {f : Amp} (hf : Amplitude f) :
    ⟪S.vac,S.displacement (Complex.I • f) S.vac⟫_ℂ = Complex.exp (-pairAmp f f / 2) := by
  rw [Sectors.vac,S.displacement_expect (amplitude_smul Complex.I hf),
    pair_smul_left,pair_smul_right,Complex.conj_I,← mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul]

end QG.Scalar.Dynamics.Radiation
