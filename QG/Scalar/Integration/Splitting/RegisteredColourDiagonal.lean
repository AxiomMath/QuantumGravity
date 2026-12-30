import QG.Scalar.Integration.Splitting.RegisteredColourSupport
import QG.Boson.Characteristics

/-! The two disjoint boundary compressions have a single diagonal Stone group. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields Scattering Recognition
open Scattering.RadialRegistration (base)
open private stone_add from QG.Scalar.Scattering.UpperClock.Operators.UpperGroupIntertwine
open private stoneOrbit_continuous from QG.Scalar.Fields.Returns.Gap.RareReturnGapRotationRemainder

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

private theorem colour_comp_apply_of_disjoint {H : Hilbert} (E : Spectrum H) {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hDisjoint : Disjoint A B)
    {U V : Unitary H H}
    (hFixU : ∀ v, E.P A v = 0 → U v = v)
    (hReduceU : ∀ v, E.P A (U v) = U (E.P A v))
    (hFixV : ∀ v, E.P B v = 0 → V v = v) (v : H.E) :
    V (U v) = U v + V v - v := by
  let P := E.P A
  have hIdem : P (P v) = P v := by
    change (E.P A * E.P A) v = E.P A v
    rw [← E.inter _ _ hA hA, inter_self]
  have hRest : U (v - P v) = v - P v :=
    hFixU _ (by change P (v - P v) = 0; rw [map_sub, hIdem, sub_self])
  have hSplit : P v + (v - P v) = v := by abel
  have hDelta : U v - v = P (U v - v) := by
    calc
      U v - v = U (P v + (v - P v)) - v := congrArg (fun w => U w - v) hSplit.symm
      _ = U (P v) - P v := by rw [map_add, hRest]; abel
      _ = P (U v - v) := by rw [map_sub, hReduceU]
  have hCross (w : H.E) : E.P B (P w) = 0 := by
    change (E.P B * E.P A) w = 0
    rw [← E.inter _ _ hB hA, Set.disjoint_iff_inter_eq_empty.mp hDisjoint.symm]
    exact (lawZero E MeasurableSet.empty w).mp measure_empty
  have hFixed := hFixV (U v - v) ((congrArg (E.P B) hDelta).trans (hCross _))
  rw [map_sub] at hFixed
  calc
    V (U v) = (V (U v) - V v) + V v := (sub_add_cancel _ _).symm
    _ = U v + V v - v := by rw [hFixed]; abel

/-- The pointwise product of two disjoint interval Stone groups is a
Stone group whose graph reads the sum on their common domain. -/
theorem colourStone_diagonal {c : Constants} {A₀ A₁ : Set ℝ}
    (hA₀ : MeasurableSet A₀) (hA₁ : MeasurableSet A₁) (hDisjoint : Disjoint A₀ A₁)
    {G₀ G₁ : Spectrum completedHilbert} {U₀ U₁ : ℝ → Unitary completedHilbert completedHilbert}
    (hU₀ : Stone G₀ U₀) (hU₁ : Stone G₁ U₁)
    (hKernel₀ : ∀ v : completedHilbert.E, (base c).F.energy.P A₀ v = 0 → Graph G₀.operator v 0)
    (hKernel₁ : ∀ v : completedHilbert.E, (base c).F.energy.P A₁ v = 0 → Graph G₁.operator v 0) :
    ∃ G : Spectrum completedHilbert, Stone G (fun t => (U₀ t).trans (U₁ t)) ∧
      ∀ v w₀ w₁ : completedHilbert.E, Graph G₀.operator v w₀ → Graph G₁.operator v w₁ →
        Graph G.operator v (w₀ + w₁) := by
  let E : Spectrum completedHilbert := (base c).F.energy
  obtain ⟨hFix₀, hReduce₀⟩ := colourStone_support_of_kernel hA₀ hU₀ hKernel₀
  obtain ⟨hFix₁, hReduce₁⟩ := colourStone_support_of_kernel hA₁ hU₁ hKernel₁
  have hRead (s t : ℝ) (v : completedHilbert.E) : U₁ t (U₀ s v) = U₀ s v + U₁ t v - v :=
    colour_comp_apply_of_disjoint E hA₀ hA₁ hDisjoint (hFix₀ s) (hReduce₀ s) (hFix₁ t) v
  have hComm (s t : ℝ) (v : completedHilbert.E) : U₀ s (U₁ t v) = U₁ t (U₀ s v) := by
    rw [hRead, colour_comp_apply_of_disjoint E hA₁ hA₀ hDisjoint.symm
      (hFix₁ t) (hReduce₁ t) (hFix₀ s), add_comm (U₁ t v) (U₀ s v)]
  let W (t : ℝ) := (U₀ t).trans (U₁ t)
  have hLaw (s t : ℝ) (v : completedHilbert.E) : W s (W t v) = W (s + t) v := by
    change U₁ s (U₀ s (U₁ t (U₀ t v))) = U₁ (s + t) (U₀ (s + t) v)
    rw [hComm s t, stone_add hU₀, stone_add hU₁]
  have hOrbit (v : completedHilbert.E) : (fun t => W t v) = fun t => U₀ t v + U₁ t v - v :=
    funext fun t => hRead t t v
  have hCont (v : completedHilbert.E) : Continuous fun t => W t v := by
    rw [hOrbit]
    exact ((stoneOrbit_continuous hU₀ v).add (stoneOrbit_continuous hU₁ v)).sub continuous_const
  obtain ⟨G, hG⟩ := stone_exists W hLaw hCont
  refine ⟨G, hG, fun v w₀ w₁ hw₀ hw₁ => (hG.2 v (w₀ + w₁)).mp ?_⟩
  rw [hOrbit, smul_add]
  exact (((hU₀.2 v w₀).mpr hw₀).add ((hU₁.2 v w₁).mpr hw₁)).sub_const v

end QG.Scalar.Integration.RegisteredSplitting
