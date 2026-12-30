import QG.Recognition.Levy
import QG.Recognition.Actions
import QG.Recognition.FieldTest

/-! Field spectra on the very same space. Use one unit scalar law per
word and extend to arbitrary vectors by spectralOfCharacters. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {H : Hilbert} {hbar : ℝ} {A : Arrays hbar} {S : System Label H.E hbar}
    {J : ∀ i, Unitary (A.H i) H}

theorem colCharFun (hc : ColumnLimits A.net S J) (z : Label) (w : Words) (b : ℝ) :
    Tendsto (fun i => charFun (((A.osc i).dyn.field z).law ((A.osc i).dyn.S.column w)) b)
      A.grid.tail (𝓝 ⟪S.column w, S.act (.disp (b • z)) (S.column w)⟫_ℂ) := by
  apply ((columnAt hc w).inner (𝕜 := ℂ) (columnAt hc (.disp (b • z) :: w))).congr
  intro i
  exact ((J i).inner_map_map _ _).trans (fieldLaw (A.osc i).dyn z _ b).symm

theorem colLaws (hc : ColumnLimits A.net S J)
    (hs : ∀ v, Continuous fun z => S.act (.disp z) v) (z : Label) (w : Words) :
    ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ ∀ b,
      ⟪S.column w, S.act (.disp (b • z)) (S.column w)⟫_ℂ = ∫ e, wave b e ∂ν := by
  let := gridCountable A.grid
  have h := (hs (S.column w)).comp (show Continuous fun b : ℝ => b • z by fun_prop)
  have hv := (continuous_const (y := S.column w)).inner (𝕜 := ℂ) h
  obtain ⟨ν, hν, hh⟩ := levyExists (l := A.grid.tail) _
    (fun i => unitLaw _ _ (columnUnit (A.osc i).dyn.S w)) hv.continuousAt
    (colCharFun hc z w)
  exact ⟨ν, inferInstance, fun b => (hh b).trans (waveChar _ _).symm⟩

theorem lineGroup (hk : S.sigma = sigma) (z : Label) (s t : ℝ) (v : H.E) :
    S.act (.disp (s • z)) (S.act (.disp (t • z)) v) = S.act (.disp ((s+t) • z)) v := by
  have hz : sigma z z = 0 := by linarith [sigmaSkew z z]
  rw [S.weyl, hk, sigmaScale, sigmaSkew, sigmaScale, hz, add_smul]
  simp [phase]

theorem fieldSpectrum (hc : ColumnLimits A.net S J) (ht : Total S.column)
    (hs : ∀ v, Continuous fun z => S.act (.disp z) v) (hk : S.sigma = sigma) (z : Label) :
    ∃ B : Spectrum H, Stone B (fun t => S.act (.disp (t • z))) := by
  choose μ hm hh using colLaws hc hs z
  obtain ⟨B, _, hu⟩ := spectralOfCharacters wave waveBB waveZero waveAdd waveNeg
    waveDetermines (fun t => S.act (.disp (t • z))) (lineGroup hk z) ht hm hh
  exact ⟨B, stoneOfGroup B hu⟩

end QG.Recognition
