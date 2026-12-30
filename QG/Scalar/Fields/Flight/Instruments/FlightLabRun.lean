import QG.Scalar.Fields.Flight.Instruments.FlightOrderedRun
import QG.Scalar.Measurements.Survey.Apparatus.NativeReceiverCompact
import QG.Scalar.Measurements.Stations.Writing.StationCopyBattery

/-! The ordered evolution in the laboratory frame split across field and equipment. -/

noncomputable section

open Set

namespace QG.Scalar.Fields

open QG.ScalarModel QG.ScalarModel.Null QG.Recognition
open QG.Scalar.Integration (apparatus_free_add apparatus_free_zero)
open QG.Scalar.Measurements.Stations
open private free_continuous from QG.Scalar.Measurements.Survey.Apparatus.NativeReceiverCompact

set_option autoImplicit false

/-- The field wait starts at the entrance while the equipment wait starts at the
segment boundary. Together they realize the full free wait of the ordered run. -/
theorem flight_lab_run {c : Constants} {x : Realized c} (w : Field x) (z : Label)
    (lab : Apparatus x) {l a b : ℝ} (hl : 0 < l) (hab : a ≤ b)
    (O : ℝ → Op lab.H) (U : ℝ → Unitary lab.H lab.H)
    (hc : ContinuousOn O (Icc (l*a) (l*b))) (h : Evolved lab O (l*a) (l*b) U) :
    let E := fun s => stationPrefixIdleLift lab.split ((entrance w z l).trans (x.wait (l*s)))
    let D := fun s => (stationCopyBattery lab l a s).trans (E s)
    let W := fun s => ((E a).trans (U (l*s))).trans (D s).symm
    let G := fun s => (-Complex.I/c.hbar * (l:ℂ)) •
      pullOp (stationCopyBattery lab l a s) (pullOp (E s) (O (l*s)))
    (∀ v, W a v = v) ∧ (∀ v, ContinuousOn (fun s => W s v) (Icc a b)) ∧
    ∀ s ∈ Ioo a b, ∀ v, HasDerivAt (fun t => W t v) (G s (W s v)) s := by
  intro E D W G
  have hInverse (s : ℝ) : (lab.free s).symm = lab.free (-s) := by
    apply LinearIsometryEquiv.ext
    intro v
    apply (lab.free s).injective
    rw [LinearIsometryEquiv.apply_symm_apply, apparatus_free_add, add_neg_cancel,
      apparatus_free_zero]
  have hField (s : ℝ) (u : x.H.E) (v : lab.equipment.E) :
      E s (lab.split.pair u v) = lab.split.pair (x.wait (l*s) (entrance w z l u)) v := by
    change unitaryOp (stationPrefixIdleLift lab.split ((entrance w z l).trans (x.wait (l*s))))
      (lab.split.pair u v) = _
    rw [stationPrefixIdleLift_op, lab.split.first]
    rfl
  have hEquipment (s : ℝ) (u : x.H.E) (v : lab.equipment.E) :
      stationCopyBattery lab l a s (lab.split.pair u v) =
        lab.split.pair u (lab.A.bounded (forward c.hbar (l*(s-a))) v) := by
    change unitaryOp (stationCopyBattery lab l a s) (lab.split.pair u v) = _
    rw [stationCopyBattery_op, lab.split.second]
    rfl
  have hFree (s : ℝ) : (E a).trans (lab.free (l*s-l*a)) = D s := by
    apply unitaryOnTotal (QG.Witness.pairTotal lab.split)
    rintro ⟨u, v⟩
    change lab.free (l*s-l*a) (E a (lab.split.pair u v)) =
      E s (stationCopyBattery lab l a s (lab.split.pair u v))
    rw [hField, lab.action, hEquipment, hField, mul_sub]
    have hWait :
        x.wait (l*s-l*a) (x.wait (l*a) (entrance w z l u)) =
          x.wait ((l*s-l*a)+l*a) (entrance w z l u) :=
      x.D.S.wait_add (l*s-l*a) (l*a) (entrance w z l u)
    rw [hWait, sub_add_cancel]
  have hPull (s : ℝ) : pullOp (D s) (O (l*s)) =
      pullOp (stationCopyBattery lab l a s) (pullOp (E s) (O (l*s))) :=
    ContinuousLinearMap.ext fun _ => rfl
  have hRun := flight_ordered_run c hl hab lab.free U O (free_continuous lab) hInverse hc h.2.2 (E a)
  simpa only [hFree, hPull] using hRun

end QG.Scalar.Fields
