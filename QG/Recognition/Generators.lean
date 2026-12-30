import QG.Recognition.Positive
import QG.Recognition.Operators

/-! Stone domains and the physical normalizations of the two reduced fields.
Multiplication by a nonzero real scalar preserves the full domain. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {H : Hilbert} {hbar : ℝ}

theorem generatorOfStone {B : Spectrum H} {U : ℝ → Unitary H H} (h : Stone B U) :
    Targets.Generator U :=
  fun _ _ => ⟨B.operator, B.real id measurable_id, h.2⟩

theorem waitGenerator (D : Dynamics H hbar) : Targets.Generator (timeGroup D.S) :=
  generatorOfStone (energyStone D)

theorem fieldGenerator (D : Dynamics H hbar) (z : Label) :
    Targets.Generator (fun t => D.S.act (.disp (t • z))) :=
  generatorOfStone (D.stone z)

theorem scaledGraph (B : Spectrum H) {a : ℝ} (ha : a ≠ 0) (v w : H.E) :
    Graph (B.mult (fun e => (a * e : ℝ))) v ((a : ℂ) • w) ↔ Graph B.operator v w := by
  let c : ℂ := a
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have he : (fun e => ((a * e : ℝ) : ℂ)) = c • freq := by
    ext e
    simp [c, freq]
  have hs : MemLp (c • freq) 2 (B.law v) ↔ MemLp freq 2 (B.law v) := by
    refine ⟨fun h => ?_, fun h => h.const_smul c⟩
    simpa only [inv_smul_smul₀ hc] using h.const_smul c⁻¹
  rw [he, graphSpectral B (freqMeas.const_smul c),
    show B.operator = B.mult freq from rfl, graphSpectral B freqMeas, hs]
  apply and_congr_right
  intro hv
  let h : Represents (fromSpectral B).action v (B.law v) := (fromSpectral B).repr v
  change h.vec (c • freq) = c • w ↔ h.vec freq = w
  rw [h.smul c hv, (smul_right_injective H.E hc).eq_iff]

theorem configurationGraph (D : Dynamics H hbar) (f : Slice) (v w : H.E) :
    Graph (D.configuration f) v ((hbar : ℂ) • w) ↔
      HasDerivAt (fun t : ℝ => D.S.act (.disp (t • ((0, f) : Label))) v) (Complex.I • w) 0 :=
  (scaledGraph _ D.S.hbar_pos.ne' v w).trans ((D.stone (0, f)).2 v w).symm

theorem momentumGraph (D : Dynamics H hbar) (f : Slice) (v w : H.E) :
    Graph (D.momentum f) v (((-hbar : ℝ) : ℂ) • w) ↔
      HasDerivAt (fun t : ℝ => D.S.act (.disp (t • ((f, 0) : Label))) v) (Complex.I • w) 0 :=
  (scaledGraph _ (neg_ne_zero.mpr D.S.hbar_pos.ne') v w).trans ((D.stone (f, 0)).2 v w).symm

end QG.Recognition
