import QG.Canonical.BlackHoles.ClockEntry
import QG.Scalar.Integration.Placement.RegisteredBlockHalves

/-! Conjugate reflection and all measurable position cuts on the original
joined clock block. -/

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Witness Boson Recognition
open private reflectUpper from QG.Canonical.BlackHoles.ClockEntry

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem lineReflection_memLp (L : Line) (a : L.H.E) :
    MemLp (fun u : ℝ => conj (L.Y a (-u))) 2 volume :=
  ((L.inner a a).1.comp_measurePreserving
    (Measure.measurePreserving_neg (volume : Measure ℝ))).star

/-- The vector with conjugated coordinates at the reflected position. -/
def lineReflection (L : Line) (a : L.H.E) : L.H.E :=
  (L.complete _ (lineReflection_memLp L a)).choose

theorem lineReflection_ae (L : Line) (a : L.H.E) :
    L.Y (lineReflection L a) =ᵐ[volume] fun u => conj (L.Y a (-u)) :=
  (L.complete _ (lineReflection_memLp L a)).choose_spec

theorem lineReflection_unique (L : Line) (a b : L.H.E)
    (h : L.Y b =ᵐ[volume] fun u => conj (L.Y a (-u))) : b = lineReflection L a := by
  apply ext_inner_left ℂ
  intro z
  rw [(L.inner z b).2, (L.inner z (lineReflection L a)).2]
  apply integral_congr_ae
  filter_upwards [h, lineReflection_ae L a] with u hu hv
  rw [hu, hv]

/-- Line reflection pulls each position event back along negation. -/
theorem lineReflection_position (L : Line) (U : Set ℝ) (hU : MeasurableSet U) (a : L.H.E) :
    lineReflection L (L.X.P U a) = L.X.P ((fun u => -u) ⁻¹' U) (lineReflection L a) := by
  symm
  apply lineReflection_unique
  have hNeg := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  let V := (fun u : ℝ => -u) ⁻¹' U
  have hV : MeasurableSet V := measurable_neg hU
  filter_upwards [L.position V hV (lineReflection L a), lineReflection_ae L a,
    hNeg.ae_eq_comp (L.position U hU a)] with u hcut hreflect hcoord
  change L.Y (L.X.P U a) (-u) = U.indicator (L.Y a) (-u) at hcoord
  change L.Y (L.X.P V (lineReflection L a)) u = conj (L.Y (L.X.P U a) (-u))
  rw [hcut, hcoord]
  by_cases hu : -u ∈ U
  · rw [indicator_of_mem (show u ∈ V from hu), hreflect, indicator_of_mem hu]
  · rw [indicator_of_notMem (show u ∉ V from hu), indicator_of_notMem hu, map_zero]

variable (Z : RegisteredClockBlocks) (c : Constants) (j : ℕ)

private def blockMateMap : (Z.H j).E →SL[starRingEnd ℂ] (Z.H j).E :=
  (Z.put j).toContinuousLinearMap.adjoint.comp
    ((QG.Scalar.Binding.RowMate.mateOp (elementaryInputs c).witness.θ.boundary.symmetry).comp
      (Z.put j).toContinuousLinearMap)

private theorem anti_on_pairs {K : Hilbert}
    {F G : (Z.H j).E →SL[starRingEnd ℂ] K.E}
    (h : ∀ u a, F ((Z.join j).pair u a) = G ((Z.join j).pair u a)) : F = G := by
  apply ContinuousLinearMap.ext
  have he : ⇑F = ⇑G := (pairTotal (Z.join j)).equalizer F.continuous G.continuous (by
    funext z
    simp only [Function.comp_apply, Finsupp.linearCombination_apply, Finsupp.sum, map_sum,
      map_smulₛₗ, h])
  exact congrFun he

variable (hPair : ∀ u a,
  (elementaryInputs c).witness.θ.boundary.symmetry.mate (Z.put j ((Z.join j).pair u a)) =
    Z.put j ((Z.join j).pair ((elementaryInputs c).witness.θ.boundary.symmetry.mate u)
      (lineReflection Z.line a)))

include hPair

private theorem blockMate_pair (u : completedHilbert.E) (a : Z.line.H.E) :
    Z.blockMate c j ((Z.join j).pair u a) =
      (Z.join j).pair ((elementaryInputs c).witness.θ.boundary.symmetry.mate u)
        (lineReflection Z.line a) := by
  rw [blockMate, hPair u a, adjointIso]

/-- Block reversal pulls every measurable position cut back along negation. -/
theorem blockMate_position (U : Set ℝ) (hU : MeasurableSet U)
    (v : (Z.H j).E) :
    Z.blockMate c j ((Z.join j).right.pull (Z.line.X.P U) v) =
      (Z.join j).right.pull (Z.line.X.P ((fun u => -u) ⁻¹' U)) (Z.blockMate c j v) := by
  let F := (Z.join j).right.pull (Z.line.X.P U)
  let G := (Z.join j).right.pull (Z.line.X.P ((fun u => -u) ⁻¹' U))
  let M := blockMateMap Z c j
  have h (w : (Z.H j).E) : M w = Z.blockMate c j w := rfl
  have he : M.comp F = G.comp M := by
    apply anti_on_pairs Z j
    intro u a
    simp only [ContinuousLinearMap.comp_apply, F, G, h]
    rw [(Z.join j).second, blockMate_pair Z c j hPair, blockMate_pair Z c j hPair]
    let u' : completedHilbert.E := (elementaryInputs c).witness.θ.boundary.symmetry.mate u
    exact (congrArg ((Z.join j).pair u') (lineReflection_position Z.line U hU a)).trans
      ((Z.join j).second (Z.line.X.P ((fun y => -y) ⁻¹' U)) u' (lineReflection Z.line a)).symm
  exact DFunLike.congr_fun he v

/-- The pure-pair placement identity extends to the whole joined block and
reflects its positive line cut onto the negative one. -/
theorem lineReverses : Z.Reverses c j := by
  refine ⟨?_, ?_⟩
  · intro v
    let W := (Z.put j).toContinuousLinearMap
    let M := QG.Scalar.Binding.RowMate.mateOp (elementaryInputs c).witness.θ.boundary.symmetry
    have he : W.comp (blockMateMap Z c j) = M.comp W := by
      apply anti_on_pairs Z j
      intro u a
      change Z.put j (Z.blockMate c j ((Z.join j).pair u a)) =
        (elementaryInputs c).witness.θ.boundary.symmetry.mate (Z.put j ((Z.join j).pair u a))
      rw [blockMate_pair Z c j hPair, hPair]
    exact DFunLike.congr_fun he v
  · intro v
    have h := blockMate_position Z c j hPair (Ioi (3 * Δ Z.s j)) measurableSet_Ioi v
    rw [reflectUpper] at h
    exact h

end QG.Scalar.Integration.RegisteredClockBlocks
