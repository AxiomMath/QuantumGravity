import QG.Recognition.Transport
import QG.Recognition.Actions

/-! Recover bounded continuous functions of each of the fields and energy
under the same simultaneous identifications. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {hbar : ℝ} {A : Arrays hbar} {C : Continuum hbar}
    {J : ∀ i, Unitary (A.H i) C.H}

def asIso (J : ∀ i, Unitary (A.H i) C.H) : Identifications A C :=
  fun i => (J i).toLinearIsometry

theorem transportedInner {H K : Hilbert} (J : Unitary K H) (B : Unitary K K) (v : H.E) :
    ⟪v, conjugate J B v⟫_ℂ = ⟪J.symm v, B (J.symm v)⟫_ℂ :=
  by
    obtain ⟨w, rfl⟩ := J.surjective v
    rw [conjugate_apply, J.inner_map_map, J.symm_apply_apply]

theorem fieldCharLimits (hc : ColumnLimits A.net C.D.S J) (z : Label) :
    CharLimits (fun i => (A.osc i).dyn.field z) (C.D.field z) J A.grid.tail := by
  intro v t
  have ht := strongFixed hc (continuumTotal C) (waitContinuous C) (.disp (t • z)) v
  simp only [fieldLaw]
  apply ((tendsto_const_nhds (x := v)).inner (𝕜 := ℂ) ht).congr
  intro i
  exact transportedInner (J i) _ _

theorem energyCharLimits (hc : ColumnLimits A.net C.D.S J) :
    CharLimits (fun i => (A.osc i).dyn.energy) C.D.energy J A.grid.tail := by
  intro v t
  have ht := strongFixed hc (continuumTotal C) (waitContinuous C) (.wait (-t * hbar)) v
  simp only [energyLaw]
  apply ((tendsto_const_nhds (x := v)).inner (𝕜 := ℂ) ht).congr
  intro i
  exact transportedInner (J i) _ _

theorem energyLimits (hc : ColumnLimits A.net C.D.S J) {f : ℝ → ℂ}
    (hf : Continuous f) (hb : IsBoundedBorel f) (v : C.H.E) :
    Tendsto (fun i => carry (J i) ((A.osc i).dyn.energy.bounded f) v)
      A.grid.tail (𝓝 (C.D.energy.bounded f v)) :=
  let := gridCountable A.grid
  calculusLimits (energyCharLimits hc) hf hb v

theorem fieldLimits (hc : ColumnLimits A.net C.D.S J) (z : Label) {f : ℝ → ℂ}
    (hf : Continuous f) (hb : IsBoundedBorel f) (v : C.H.E) :
    Tendsto (fun i => carry (J i) (((A.osc i).dyn.field z).bounded f) v)
      A.grid.tail (𝓝 ((C.D.field z).bounded f v)) :=
  let := gridCountable A.grid
  calculusLimits (fieldCharLimits hc z) hf hb v

theorem energyMoving (hc : ColumnLimits A.net C.D.S J) {f : ℝ → ℂ}
    (hf : Continuous f) (hb : IsBoundedBorel f) {v : ∀ i, (A.H i).E} {w : C.H.E}
    (hv : Tendsto (fun i => J i (v i)) A.grid.tail (𝓝 w)) :
    Tendsto (fun i => J i ((A.osc i).dyn.energy.bounded f (v i)))
      A.grid.tail (𝓝 (C.D.energy.bounded f w)) := by
  obtain ⟨M, hm, h⟩ := bbBound hb
  apply (movingInput (c := M) _ (energyLimits hc hf hb) hv).congr
  · exact fun i => carryAt _ _ _
  exact fun i => (carryBound _ _).trans (boundedNorm _ hb hm h)

end QG.Recognition
