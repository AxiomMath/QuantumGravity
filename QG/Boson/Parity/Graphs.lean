import QG.Boson.Parity
import QG.Recognition.Levy

/-! Both vacuum word symmetries preserve the entire spectral law of
energy and the maximal graphs of its real functions. These implications
apply equally to the continuum at prescribed maps. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology
namespace QG.Boson
open ScalarModel Recognition

namespace LetterSymmetries
variable {H : Hilbert} {S : Sectors H} {h : ℝ} {D : Dynamics H h}
    (a : LetterSymmetries S D.S)
include a

theorem sign_law (v : H.E) : D.energy.law (S.sign v) = D.energy.law v := by
  let _ := D.energy.finite (S.sign v)
  let _ := D.energy.finite v
  apply waveDetermines
  intro t
  rw [waveChar, waveChar, energyLaw, energyLaw]
  have he := a.sign (.wait (-t * h)) v
  rw [scalarLetter] at he
  rw [← he, S.sign.inner_map_map]

theorem mate_law (v : H.E) : D.energy.law (S.mate v) = D.energy.law v := by
  let _ := D.energy.finite (S.mate v)
  let _ := D.energy.finite v
  apply waveDetermines
  intro t
  have he := a.mate (.wait (- -t * h)) v
  rw [reverseLetter, neg_neg, ← neg_mul] at he
  rw [waveChar, energyLaw, ← he, S.anti]
  have hl := energyLaw D v (-t)
  rw [neg_neg, ← waveChar, waveNeg] at hl
  rw [← hl, ← integral_conj]
  simp

private theorem mate_bounded {f : ℝ → ℂ} (hf : IsBoundedBorel f)
    (hr : ∀ x, conj (f x) = f x) (v : H.E) :
    S.mate (D.energy.bounded f v) = D.energy.bounded f (S.mate v) := by
  let T : Op H := {
    toFun := fun u => S.mate (D.energy.bounded f (S.mate u))
    map_add' u w := by rw [S.mate_add, map_add, S.mate_add]
    map_smul' k u := by rw [S.mate_smul, map_smul, S.mate_smul, starRingEnd_self_apply]; rfl
    cont := S.mate_continuous.comp ((D.energy.bounded f).continuous.comp S.mate_continuous) }
  have he : T = D.energy.bounded f := by
    apply operatorDiag
    intro w
    have hm := S.anti (S.mate w) (D.energy.bounded f (S.mate w))
    rw [S.mate_sq, boundedDiag _ hf, a.mate_law, ← integral_conj] at hm
    simp only [hr] at hm
    exact hm.trans (boundedDiag _ hf _).symm
  have hT := DFunLike.congr_fun he (S.mate v)
  change S.mate (D.energy.bounded f (S.mate (S.mate v))) = _ at hT
  rwa [S.mate_sq] at hT

theorem energy_graphs {f : ℝ → ℝ} (hf : Measurable f) (v w : H.E) :
    let A := D.energy.mult (fun e => (f e : ℂ))
    (Graph A v w ↔ Graph A (S.sign v) (S.sign w)) ∧
    (Graph A v w ↔ Graph A (S.mate v) (S.mate w)) := by
  have hm := Complex.measurable_ofReal.comp hf
  refine ⟨transferGraph a.sign_law hm v w, ?_⟩
  have hr (n : ℕ) (x : ℝ) :
      conj (Recognition.cut (Complex.ofReal ∘ f) n x) = Recognition.cut (Complex.ofReal ∘ f) n x := by
    by_cases hx : x ∈ band (Complex.ofReal ∘ f) n <;> simp [Recognition.cut, hx]
  have one (u y : H.E) (hg : Graph (D.energy.mult (Complex.ofReal ∘ f)) u y) :
      Graph (D.energy.mult (Complex.ofReal ∘ f)) (S.mate u) (S.mate y) := by
    rw [graphCuts _ hm] at hg ⊢
    exact ((S.mate_continuous.tendsto _).comp hg).congr fun n =>
      a.mate_bounded (cutBB hm n) (hr n) u
  exact ⟨one v w, fun h => by simpa only [Function.comp_def, S.mate_sq v, S.mate_sq w] using one _ _ h⟩

end LetterSymmetries
end QG.Boson
