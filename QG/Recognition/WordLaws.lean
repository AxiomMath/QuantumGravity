import QG.Recognition.Energy
import QG.Recognition.Fourier
import QG.Recognition.OldSpan

/-! Canonical energy laws on arbitrary finite combinations and the exact
coherent support condition. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

open Finsupp

variable {H : Hilbert} {hbar : ℝ} (D : Dynamics H hbar)

def combo : Coeff →ₗ[ℂ] H.E := linearCombination ℂ D.S.column

theorem comboSingle (w : Words) : combo D (oneWord w) = D.S.column w := by
  rw [combo, oneWord, linearCombination_single, one_smul]

def wordLaws (c : Coeff) := D.energy.law (combo D c)

theorem comboInner (c d : Coeff) (t : ℝ) :
    ⟪combo D c, D.S.act (.wait t) (combo D d)⟫_ℂ =
    form (Matrix.of fun w u => Matrix.gram ℂ D.S.column w (.wait t :: u)) c d := by
  simp only [combo, linearCombination_apply, Finsupp.sum, map_sum, map_smul, form,
    Matrix.of_apply, Matrix.gram_apply, System.column, sum_inner]
  simp only [inner_sum, inner_smul_left,
    inner_smul_right]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem canonicalLaws : FourierLaws hbar (Matrix.gram ℂ D.S.column) (wordLaws D) := by
  intro c
  refine ⟨D.energy.finite _, (lawZero _ measurableSet_Iio _).mpr ?_, fun t => ?_⟩
  · rw [D.positive, _root_.zero_apply]
  rw [wordLaws, ← boundedDiag _ (forwardBB _ _), ← D.wait, comboInner]

theorem lawsUnique {μ : Coeff → Measure ℝ}
    (h : FourierLaws hbar (Matrix.gram ℂ D.S.column) μ) : μ = wordLaws D := by
  ext c : 1
  let := (h c).1
  let := (canonicalLaws D c).1
  apply forwardDetermines D.S.hbar_pos
  exact fun t => ((h c).2.2 t).trans ((canonicalLaws D c).2.2 t).symm

def displacementWord (z : Label) : Words := [.disp z]

theorem coherentIff (c : Coeff) : coherent c ↔
    ∀ w ∈ c.support, w ∈ Set.range displacementWord := by
  constructor
  · intro h w hw
    obtain ⟨z, he⟩ := h w hw
    exact ⟨z, he.symm⟩
  · intro h w hw
    obtain ⟨z, he⟩ := h w hw
    exact ⟨z, he.symm⟩

theorem displacedSpan (v : H.E) :
    v ∈ Submodule.span ℂ (Set.range D.displaced) ↔ ∃ c, coherent c ∧ combo D c = v := by
  constructor
  · rw [← range_linearCombination]
    rintro ⟨c, rfl⟩
    refine ⟨mapDomain displacementWord c, (coherentIff _).mpr (supportedPush _ _), ?_⟩
    rw [combo, linearCombination_mapDomain]
    rfl
  rintro ⟨c, hc, rfl⟩
  exact supportedCombination D.S.column displacementWord c ((coherentIff _).mp hc)

theorem comboForm (hc : ∀ z, D.displaced z ∈ D.energy.root.domain)
    {c : Coeff} (h : coherent c) : combo D c ∈ D.energy.root.domain :=
  (Submodule.span_le.mpr (Set.range_subset_iff.mpr hc))
    ((displacedSpan D _).mpr ⟨c, h, rfl⟩)

theorem coherentDom :
    (∀ c, coherent c → Integrable (fun e => 1 + e) (wordLaws D c)) ↔
      ∀ z, D.displaced z ∈ D.energy.root.domain := by
  have he (c : Coeff) : combo D c ∈ D.energy.root.domain ↔
      Integrable (fun e => 1 + e) (wordLaws D c) :=
    (rootIffLift D.positive _).trans (liftDom D.positive _)
  constructor
  · intro h z
    obtain ⟨c, hc, hz⟩ := (displacedSpan D _).mp (Submodule.subset_span (Set.mem_range_self z))
    rw [← hz]
    exact (he c).mpr (h c hc)
  exact fun h c hc => (he c).mp (comboForm D h hc)

end QG.Recognition
