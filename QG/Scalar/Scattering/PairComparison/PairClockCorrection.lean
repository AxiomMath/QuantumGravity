import QG.Scalar.Scattering.PairComparison.PairClockLimits
import QG.Scalar.Scattering.PairComparison.PairClockFlow
import QG.Scalar.Scattering.PairComparison.PairFieldGroup

/-! Bounded replacement of the total lower clock inside the physical gate.
The original bands and the removed compression have the same free limits. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass
open Canonical.LowerClock (gate cut low gateCore gate_finiteCount totalAction)
open private lowerClock_coreK lowerClock_insideTotal_compressed
  from QG.Scalar.Scattering.LowerClock.LowerClockGatedTotal
open private lowerClock_gate_in_low from QG.Scalar.Scattering.LowerClock.LowerClockInsertionGraph
open private gate_apply_energy from QG.Scalar.Scattering.LowerClock.LowerClockGate
open private lowerClock_cut_count from QG.Scalar.Scattering.LowerClock.LowerClockBandCompression
open private lowerClock_baseAction_count from QG.Scalar.Scattering.LowerClock.LowerClockTotalFlow
open private pairClock_totalAction_eq from QG.Scalar.Scattering.PairComparison.PairClockFlow

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {ϑ : Cutoff} {w : ℕ → Option ℝ} {d : ActiveBands.Data} {B : ℝ}

theorem PairClockBands.op_count (G : PairClockBands p A ϑ d B) {n : ℕ}
    {u : x.H.E} (hu : finiteCount x n u) : finiteCount x (n+1) (G.op u) := by
  let P := cut x B (n+1)
  let E := ContinuousLinearMap.apply ℂ x.H.E u
  let C := ContinuousLinearMap.mulLeftRight ℂ (Op x.H) P P
  have h : (P * G.op * P) u = G.op u :=
    (E.hasSum (C.hasSum G.hasSum)).unique
      ((E.hasSum G.hasSum).congr_fun (fun b => G.through b n u hu))
  rw [← h]
  exact lowerClock_cut_count B (n+1) _

structure PairClockCorrection (g : GeneratorLaw p A false) (T : Carrier x ϑ w)
    (d : ActiveBands.Data) (B : ℝ) where
  bands : PairClockBands p A ϑ d B
  V : Op x.H
  skew : V.adjoint = -V
  gated : gate x B * V * gate x B = V
  value : ∀ u : collisionCoreSubmodule x, V u = bands.op u - lowerClock_insideTotal g T B u
  free : ∀ out (u : collisionCoreSubmodule x),
    Tendsto (fun t => delayFreeConjugate x V t u) (times out) (𝓝 0)
  field : ∀ out, FieldAction out (fieldFamilies x) (fieldFamilies x) V

private theorem fieldPairInside (hA : A.ratio = ratio) (g : GeneratorLaw p A false)
    (T : Carrier x ϑ w) (hB : 0 ≤ B) {I : Op x.H}
    (hI : ∀ u : collisionCoreSubmodule x, I u = lowerClock_insideTotal g T B u) (out : Bool) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) I := by
  intro u hu
  obtain ⟨n, hn⟩ := fieldFamilies_count hu
  obtain ⟨D, hD, he⟩ := fieldPairLowerCore p A hA T hB out n
  have hP := fieldFamilies_gate x B out
  have eq : (fun t => I (u t)) = fun t => (gate x B * D * gate x B) (u t) := by
    funext t
    let y : collisionCoreSubmodule x := ⟨gate x B (u t), n, B,
      LowerClock.gate_boundedEnergy x B _, gate_finiteCount x B (hn t)⟩
    have hf : gateCore B y = y := Subtype.ext (DFunLike.congr_fun (LowerClock.gate_mul_self x B) (u t))
    have hi : I (u t) = I y := by
      have h := lowerClock_insideTotal_compressed g T hI
      have h' : I * gate x B = I := by
        calc
          _ = (gate x B * I * gate x B) * gate x B := by rw [h]
          _ = _ := by rw [mul_assoc (gate x B * I), LowerClock.gate_mul_self, h]
      exact (DFunLike.congr_fun h' (u t)).symm
    rw [hi, hI]
    change gate x B (totalAction g T B (gateCore B y)) = _
    rw [hf, pairClock_totalAction_eq p A hA, he y (gate_finiteCount x B (hn t))]
    rfl
  rw [eq]
  exact ((hP.mul hD).mul hP) u hu

theorem PairClockCorrection.count (hA : A.ratio = ratio) {g : GeneratorLaw p A false}
    {T : Carrier x ϑ w} (R : PairClockCorrection g T d B)
    {n : ℕ} (u : collisionCoreSubmodule x) (hu : finiteCount x n u) :
    finiteCount x (n+1) (R.V u) := by
  have ht : finiteCount x (n+1) (totalAction g T B (gateCore B u)) := by
    rw [pairClock_totalAction_eq p A hA]
    exact lowerClock_baseAction_count _ _ _ _ (gate_finiteCount x B hu)
  have hi : finiteCount x (n+1) (lowerClock_insideTotal g T B u) := gate_finiteCount x B ht
  unfold finiteCount
  rw [R.value, map_sub, R.bands.op_count hu, hi]

set_option maxHeartbeats 650000 in
theorem PairClockBands.correction (hA : A.ratio = ratio) (g : GeneratorLaw p A false)
    (T : Carrier x ϑ w) (hT : star T.op = -T.op)
    {δ C : ℝ} (hC : 0 ≤ C) (hsmall : LowerClockSmallGraph x δ C)
    (hB : B ∈ Ioc (0 : ℝ) (min δ 1)) (G : PairClockBands p A ϑ d B)
    (he : G.HasFreeEnds) (hf : ∀ out, FieldAction out (fieldFamilies x) (fieldFamilies x) G.op) :
    ∃ R : PairClockCorrection g T d B, R.bands = G := by
  obtain ⟨I, hI, hentry⟩ := exists_lowerClock_insideTotalOperator g T hT hC hsmall hB
  refine ⟨⟨G, G.op - I, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · change star (G.op - I) = -(G.op - I)
    rw [star_sub, show star G.op = -G.op from G.op_skew, show star I = -I from hI]
    abel
  · rw [mul_sub, sub_mul, G.op_gated, lowerClock_insideTotal_compressed g T hentry]
  · intro u
    rw [sub_apply, hentry]
  · intro out u
    let y := lowerClock_coreK g (gateCore B u)
    have hg := he out u y (lowerClock_coreK_graph g (gateCore B u))
    have hi := lowerClock_insideTotal_free_tendsto g T
      ⟨hB.1,hB.2.trans (min_le_left _ _)⟩ hsmall I hentry out u
    change Tendsto _ _ (𝓝 (_ • gate x B (low x B y))) at hi
    have hl : gate x B (low x B y) = gate x B y :=
      (gate_apply_energy x B _ measurableSet_Ioo y).trans (lowerClock_gate_in_low B y)
    rw [hl] at hi
    have ht := hg.sub hi
    rw [sub_self] at ht
    exact ht.congr fun t => by simp only [delayFreeConjugate_apply, sub_apply, map_sub]
  · exact fun out => (hf out).sub (fieldPairInside hA g T hB.1.le hentry out)

end QG.Scalar.Scattering
