import QG.Scalar.Measurements.Stations.Readout.StationSharpPrefixReturn
import QG.Scalar.Measurements.Stations.Readout.StationSharpMoment
import QG.Scalar.Measurements.Stations.Writing.StationWeylProjection
import QG.Scalar.BlackHoles.Records.Memory.Prefixes

/-! Commutation with a returned sharp exchange and its number cuts. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness
open QG.Canonical.StationFlags
open QG.Scalar.Records (left_injective left_of_commute)
open private stationPull_commute stationPull_symm stationPull_equipment stationLeft_mul
  from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x}
  {ι Key : Type} {lab : Apparatus x} {T : OscFrame w ι}
  {R : Columns lab.equipment (StationNumberLabel ι Key)}
  {I : Finset ι} {key : Key} {F : Unitary lab.H lab.H}
  {G : ℝ → AxisIndex ↥I → Amp}

/-- Locality of the full exchange follows from the selected Weyl lines
and the equipment algebra, including a tune on its multiplicity. -/
theorem stationCopyUncut (D : Return lab T I G)
    (hF : ∀ C : Op x.H,
      (∀ i ∈ I, (∀ t : ℝ, Commute C (unitaryOp (w.W (t • T.q i)))) ∧
        (∀ t : ℝ, Commute C (unitaryOp (w.W (t • T.p i))))) →
      Commute (lab.split.left.pull C) (unitaryOp F))
    (e : lab.equipment.E) (he : ‖e‖ = 1)
    (B : Op lab.H) (hb : ∀ X, Commute B (lab.split.right.pull X))
    (hw : ∀ j (t : ℝ), Commute B (lab.split.left.pull (unitaryOp (x.F.D (t • G 0 j))))) :
    Commute B (pullOp D.identify (unitaryOp F)) := by
  let W := pullOp D.identify.symm B
  have hEquipment (X : Op lab.equipment) : Commute W (lab.split.right.pull X) := by
    simpa only [W, stationPull_equipment lab.split D.identify D.equipment X] using
      stationPull_commute D.identify.symm (hb X)
  let b := sandwich (pairWith lab.split e) W
  have hSlice : lab.split.left.pull b = W :=
    left_of_commute lab.split e he W hEquipment
  have hBack (X : Op lab.H) : pullOp D.identify.symm (pullOp D.identify X) = X := by
    simpa only [LinearIsometryEquiv.symm_symm] using stationPull_symm D.identify.symm X
  have hAxis (j : AxisIndex ↥I) (t : ℝ) :
      Commute W (lab.split.left.pull (unitaryOp (w.W (t • axis T (j.1.val,j.2))))) := by
    have h := stationPull_commute D.identify.symm (hw j t)
    rw [← D.axes j t] at h
    simpa only [W, hBack] using h
  have hDown (C : Op x.H) (h : Commute W (lab.split.left.pull C)) : Commute b C := by
    change b * C = C * b
    apply left_injective lab.split e he
    rw [← stationLeft_mul, ← stationLeft_mul, hSlice]
    exact h.eq
  have hField (i : ι) (hi : i ∈ I) :
      (∀ t : ℝ, Commute b (unitaryOp (w.W (t • T.q i)))) ∧
        (∀ t : ℝ, Commute b (unitaryOp (w.W (t • T.p i)))) :=
    ⟨fun t => hDown _ (hAxis (⟨i, hi⟩, false) t),
      fun t => hDown _ (hAxis (⟨i, hi⟩, true) t)⟩
  have hSharp := hF b hField
  rw [hSlice] at hSharp
  have hReturned := stationPull_commute D.identify hSharp
  change Commute (pullOp D.identify (pullOp D.identify.symm B))
    (pullOp D.identify (unitaryOp F)) at hReturned
  rwa [stationPull_symm] at hReturned

/-- A test commuting with the equipment algebra and the returned Weyl lines
commutes with the compressed returned exchange. -/
theorem stationCopySharp (D : Return lab T I G) (hF : Sharp lab T R I key F)
    (e : lab.equipment.E) (he : ‖e‖ = 1) (cap : ℕ) (A : Op lab.H)
    (ha : ∀ a b y u v, let z := lab.split.pair (T.V a u) (R.V (b,y) v)
      A z = if (∑ j ∈ I, a j) ≤ cap ∧ (∑ j ∈ I, b j) ≤ cap then F z else 0)
    (B : Op lab.H) (hb : ∀ X, Commute B (lab.split.right.pull X))
    (hw : ∀ j (t : ℝ), Commute B (lab.split.left.pull (unitaryOp (x.F.D (t • G 0 j))))) :
    Commute B (pullOp D.identify A) := by
  have hReturned := stationCopyUncut D (stationSharp_commutes_field hF) e he B hb hw
  rw [← stationPrefixReturned_op] at hReturned
  obtain ⟨_, _, hCompress⟩ := stationWeylProjection D hF cap A ha
  rw [hCompress]
  have hCut := hb (stationColumnProjection R {b | (∑ j ∈ I, b.1 j) ≤ cap})
  exact (hCut.mul_right hReturned).mul_right hCut

end QG.Scalar.Measurements.Stations
