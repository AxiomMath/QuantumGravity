import QG.Scalar.Measurements.Stations.Writing.StationMoveLimit
import QG.Scalar.Measurements.Stations.Writing.StationMoveTransport
import QG.Scalar.Measurements.Stations.Writing.StationCopyAxes

/-! Strong continuity for the actual returned matrix under any choice of identifications. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Recognition QG.Witness
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open Canonical.StationFlags Canonical.Stations
open private tendsto_unitary_symm_apply from QG.Scalar.Fields.Operators.StrongUnitaryComparison

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {w : Field x}
    {ι : Type} [Fintype ι] {lab : Apparatus x} {T : OscFrame w ι} {I : Finset ι}

/-- Move only the finite list, then use the commutant of the returned
matrix to remove the choice of moving complement. -/
theorem stationReturnLimit {α : Type} {l : Filter α}
    {f : AxisIndex ↥I → Amp} {g : α → AxisIndex ↥I → Amp}
    (D : Return lab T I (fun _ => f)) (R : ∀ i, Return lab T I (fun _ => g i))
    {A : Op lab.H} (ha : StationMatrixOn lab.split f (pullOp D.identify A))
    (hf : Shift (fun j => f (j,false)) (fun j => f (j,true)))
    (hg : ∀ᶠ i in l, Shift (fun j => g i (j,false)) (fun j => g i (j,true)))
    (hd : ∀ j, Tendsto (fun i => normAmp (g i j - f j)) l (𝓝 0)) (v : lab.H.E) :
    Tendsto (fun i => pullOp (R i).identify A v) l (𝓝 (pullOp D.identify A v)) := by
  obtain ⟨U,hU,hlim⟩ := stationMoveLimit x f g hf hg hd
  let V (i : α) := stationPrefixIdleLift lab.split (U i)
  let W : Unitary lab.H lab.H := LinearIsometryEquiv.refl ℂ _
  have hV (u : lab.H.E) : Tendsto (fun i => V i u) l (𝓝 (W u)) := by
    apply unitary_tendsto_of_total (pairTotal lab.split)
    rintro ⟨a,b⟩
    have h := (pairWith lab.split b).continuous.continuousAt.tendsto.comp (hlim a)
    exact h.congr fun i => (QG.Scalar.Integration.splitUnitary_pair lab.split (U i)
      (LinearIsometryEquiv.refl ℂ _) a b).symm
  let B := pullOp D.identify A
  have h := unitary_tendsto_apply hV
    (B.continuous.continuousAt.tendsto.comp (tendsto_unitary_symm_apply hV v))
  apply h.congr'
  filter_upwards [hU] with i hi
  exact DFunLike.congr_fun (stationMoveTransport D (R i) ha (U i) hi).symm v

/-- On the registered slab the actual unprojected matrix is strongly
continuous even when the return identifications themselves vary arbitrarily. -/
theorem stationReturnContinuous {F : Geometry.EinsteinFlow c} {S : History → Tangent}
    {e : Canonical.Background x} {χ : Test} {b L : ℝ} {H : Harmonics}
    {Q : Prior e χ b H} (hF : QG.Scalar.Integration.PilotBounds F e S) (β : Q.box) (hL : 0 < L)
    (t : ℝ) (T : OscFrame w ι) (I : Finset ι) (A : Op lab.H)
    (R : ∀ s, Return lab T I (fun _ => returnedGroup w S (Q.z β.val) L t T I (s-t)))
    (ha : ∀ s, StationMatrixOn lab.split (returnedGroup w S (Q.z β.val) L t T I (s-t))
      (pullOp (R s).identify A)) (v : lab.H.E) :
    ContinuousOn (fun s => pullOp (R s).identify A v) (Icc 0 Q.time) := by
  obtain ⟨hs,hd⟩ := stationCopyAxes hF β hL t T I
  intro u hu
  exact stationReturnLimit (R u) R (ha u) (hs u) (Eventually.of_forall hs) (hd u hu) v

end QG.Scalar.Measurements.Stations
