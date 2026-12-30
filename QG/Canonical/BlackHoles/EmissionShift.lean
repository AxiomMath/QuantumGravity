import QG.Canonical.BlackHoles.EmissionCovariance
import QG.Canonical.BlackHoles.EmissionProfile

/-! Volume V · The two shifts completing the emission assignment and their action on the
complement. -/

noncomputable section

namespace QG.Canonical.EmissionShift

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null BindingRanges

/-- The two shifts completing the emission assignment. The source index
`(j, true)` denotes the clock enclosure and `(j, false)` the defect reserve. -/
structure Data {c : Constants} {x : Realized c} {f : Factors x}
    {D₀ second : ℕ → Op x.H} (L : LaterVacancies f D₀ second) (A : ℕ → Op x.H) where
  defectRules : ∀ j, EmissionCovariance.Data (x := x) (D₀ j)
  admittedRules : ∀ j, EmissionCovariance.Data (x := x) (A j)
  secondRules : ∀ j, EmissionCovariance.Data (x := x) (second j)
  IZ : Iso x.H x.H
  IB : Iso x.H x.H
  source : Chain x (ℕ × Bool) IZ
  target : Chain x ℕ IB
  defectHead : ∀ j, source.level 0 (j, false) = D₀ j * (D₀ j).adjoint
  clockHead : ∀ j, source.level 0 (j, true) * A j = A j
  across : ∀ k j l m side, source.level k (j, side) * target.level l m = 0
  targetHead : ∀ j, target.level 0 j =
    pullOp f.emission.symm (source.level 0 (j, true) + source.level 0 (j, false))
  patch : ∀ (output : Bool) (j : ℕ), ℕ →
    Vacancy x (Set.Ico (emissionPrice output j) (emissionPrice output j + 1))
  patchWithin : ∀ output j k, (patch output j k).five.shapes ⊆ (L.patch output j).five.shapes ∧
    (patch output j k).six.shapes ⊆ (L.patch output j).six.shapes
  patchApart : ∀ output j, Pairwise (fun k l => (patch output j k).apart (patch output j l))
  defectCopy : ∀ j k v, (patch false j k).reads (source.level k (j, false) v)
  targetCopy : ∀ j k v, (patch true j k).reads (target.level k j v)
  profiles : ∀ (output : Bool) (j : ℕ), ℕ →
    EmissionProfile.Pair (Set.Ico (emissionPrice output j) (emissionPrice output j + 1))
  defectRadial : ∀ j k v, (profiles false j k).reads x (source.level k (j, false) v)
  targetRadial : ∀ j k v, (profiles true j k).reads x (target.level k j v)
  earlier : ∀ U ∈ [f.placement, f.binding, f.occupied], ∀ k j v,
    (∀ side, U (source.level k (j, side) v) = source.level k (j, side) v) ∧
    U (target.level k j v) = target.level k j v
  completion : ∀ v, ∃ z,
    HasSum (fun j => source.level 0 (j, true) v + source.level 0 (j, false) v) z ∧
    f.emission v = f.emission z + IB (IZ.toContinuousLinearMap.adjoint v)

variable {c : Constants} {x : Realized c} {f : Factors x} {D₀ second A : ℕ → Op x.H}
  {L : LaterVacancies f D₀ second}

private theorem wave_mono {n : ℕ} {P Q : Patch n} {I : Set ℝ} {v : x.H.E}
    (h : P.shapes ⊆ Q.shapes) (hv : P.wave x I v) : Q.wave x I v := by
  filter_upwards [hv] with k hk
  intro σ hσ
  obtain ⟨he, hm, hs, hlegs⟩ := hk σ hσ
  exact ⟨he, hm, h hs, hlegs⟩

private theorem reads_mono {I : Set ℝ} {P Q : Vacancy x I} {v : x.H.E}
    (h : P.five.shapes ⊆ Q.five.shapes ∧ P.six.shapes ⊆ Q.six.shapes)
    (hv : P.reads v) : Q.reads v :=
  ⟨hv.1, wave_mono h.1 hv.2.1, wave_mono h.2 hv.2.2⟩

theorem Data.defectWave (D : Data L A) (j k : ℕ) (v : x.H.E) :
    (L.patch false j).reads (D.source.level k (j, false) v) :=
  reads_mono (D.patchWithin false j k) (D.defectCopy j k v)

theorem Data.targetWave (D : Data L A) (j k : ℕ) (v : x.H.E) :
    (L.patch true j).reads (D.target.level k j v) :=
  reads_mono (D.patchWithin true j k) (D.targetCopy j k v)

theorem Data.identityOutside (D : Data L A) {v : x.H.E}
    (hs : ∀ k i, D.source.level k i v = 0) (ht : ∀ k j, D.target.level k j v = 0) :
    f.emission v = v := by
  obtain ⟨z, hz, he⟩ := D.completion v
  have hz₀ : z = 0 := by
    have hz' : HasSum (fun _ : ℕ => (0 : x.H.E)) z := by
      simpa only [hs, zero_add] using hz
    exact hz'.unique hasSum_zero
  simpa only [hz₀, map_zero, zero_add, D.source.adjointFixed hs,
    D.target.identityOutside v ht] using he

end QG.Canonical.EmissionShift
