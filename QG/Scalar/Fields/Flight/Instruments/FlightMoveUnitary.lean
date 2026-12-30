import QG.Scalar.Measurements.Stations.Writing.StationCopyMotion
import QG.Scalar.Measurements.Stations.Writing.StationWeylSwitch

/-! Match a moving ordinary canonical frame to its limit with the
whole equipment leg fixed. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Fields
open ScalarModel Recognition Witness Boson
open Canonical.StationFlags QG.Scalar.Measurements.Stations
open private stationPull_apply from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

set_option autoImplicit false
set_option maxHeartbeats 1100000

/-- The implementing unitaries converge strongly to the identity and
intertwine *all* real parameters simultaneously at each late index. -/
theorem flight_move_unitary {c : Constants} {x : Realized c}
    {K Y : Hilbert} (J : Split x.H K Y) {ι : Type} [Fintype ι]
    (f : AxisIndex ι → Amp) (g : ℕ → AxisIndex ι → Amp)
    (hf : Shift (fun i => f (i,false)) (fun i => f (i,true)))
    (hg : ∀ n, Shift (fun i => g n (i,false)) (fun i => g n (i,true)))
    (hd : ∀ j, Tendsto (fun n => normAmp (g n j - f j)) atTop (𝓝 0)) :
    ∃ Z : ℕ → Unitary Y Y, (∀ v, Tendsto (fun n => Z n v) atTop (𝓝 v)) ∧
      (∀ n X, pullOp (Z n) (J.right.pull X) = J.right.pull X) ∧
      ∀ᶠ n in atTop, ∀ j (t : ℝ),
        pullOp (Z n) (J.left.pull (unitaryOp (x.F.D (t • g n j)))) =
          J.left.pull (unitaryOp (x.F.D (t • f j))) := by
  obtain ⟨U,hU,hlim⟩ := stationMoveLimit x f g hf (Eventually.of_forall hg) hd
  let Z (n : ℕ) := stationPrefixIdleLift J (U n)
  have hp (n : ℕ) (a : x.H.E) (b : K.E) : Z n (J.pair a b) = J.pair (U n a) b :=
    QG.Scalar.Integration.splitUnitary_pair J (U n) (LinearIsometryEquiv.refl ℂ _) a b
  refine ⟨Z,?_,?_,?_⟩
  · intro v
    apply unitary_tendsto_of_total (pairTotal J) Z (LinearIsometryEquiv.refl ℂ _) _ v
    rintro ⟨a,b⟩
    exact (((pairWith J b).continuous.tendsto a).comp (hlim a)).congr fun n => (hp n a b).symm
  · intro n X
    apply onTotal (pairTotal J)
    rintro ⟨a,b⟩
    rw [stationPull_apply]
    apply (Z n).symm_apply_eq.mpr
    rw [hp,J.second,J.second,hp]
  filter_upwards [hU] with n hn j t
  apply onTotal (pairTotal J)
  rintro ⟨a,b⟩
  rw [stationPull_apply]
  apply (Z n).symm_apply_eq.mpr
  rw [hp,J.first,J.first,hp]
  exact congrArg (fun v => J.pair v b) (hn j t a).symm

end QG.Scalar.Fields
