import QG.Scalar.Dynamics.Einstein.Transport.OrbitTangentJoint
import QG.Scalar.Dynamics.Einstein.Transport.OrbitTangentZero
import QG.Scalar.Dynamics.Einstein.Transport.OrbitMarkedSet
import QG.Scalar.Dynamics.Einstein.Transport.OrbitFlightEntry
import QG.Scalar.Dynamics.Einstein.MarkedWords.MarkedFaces
import QG.Scalar.Dynamics.Einstein.Rotations.RotationDirections
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftEnergyJoin

/-! On each fixed smooth test the exact step tends to signed free
transport at a vanishing restart. The observation date may move. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open Canonical.BH.RegularFlow (coordinates)
open QG.Scalar.Geometry (AmpCore TangentBound tangentId regularMark xNorm_zero x_zero)
open QG.Scalar.Geometry.DifferenceProof (mapValid normCongr)
open QG.Scalar.Geometry (lower_X)
open QG.Scalar.Fields.ReadingOrbit (OrbitStability)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1700000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {U : Set History} {F : Geometry.EinsteinFlow c} {r : ℝ}
    {d h : ℕ → History} {i : ℕ} {R : ℕ → Tangent}

open private amplitude_dist from QG.Scalar.Dynamics.Einstein.Rotations.RotationDirections
open private softEnergy_weight_flight from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftEnergyJoin

theorem orbit_direct_images (he : e.flow = F.flow) (hs : OrbitStability e)
    (hr : 0 < r) (hC : OrbitTangentControl F r)
    (hU : Canonical.GoodFamily e U) (hd : ∀ n, d n ∈ U) (hm : ∀ n, Mark (d n) (h n))
    (hi : ∀ n, (h n).length ≤ i → R n = tangentId)
    (hz : Tendsto (fun n => xNorm 6 (Canonical.restart e (h n) i)) atTop (𝓝 0))
    (v : Amp) (hv : AmpCore c v)
    (hDir : ∀ n, i < (h n).length → (R n).direct (toAmp c v) =ᵐ[volume]
      toAmp c (F.tangent (Canonical.restart e (h n) i) v (waitTime (h n) i))) :
    Tendsto (fun n => normAmp ((R n).direct (toAmp c v) -
      freeFlight (waitTime (h n) i) (toAmp c v))) atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := orbit_wait_bounded e hU i
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB _ (hd 0) _ (hm 0))
  let δ := min r (F.time / (B+1))
  have hδ : δ ∈ Ioc 0 r :=
    ⟨lt_min hr (div_pos F.sizes.2.1 (by positivity)),min_le_left ..⟩
  have hTime (n : ℕ) : |waitTime (h n) i| ≤ F.time / δ := by
    rw [le_div_iff₀ hδ.1, mul_comm]
    exact (mul_le_mul_of_nonneg_left ((hB _ (hd n) _ (hm n)).trans
      (le_add_of_nonneg_right zero_le_one)) hδ.1.le).trans
        ((le_div_iff₀ (by positivity : 0 < B+1)).mp (min_le_right ..))
  obtain ⟨hCompact,M,hM⟩ := orbit_marked_set hs hU δ
  obtain ⟨⟨K,hI⟩,_,hUniform⟩ := hC hδ (fun y hy => ⟨hy.1,hy.2.1⟩) hM hCompact hv
  have h0 : (0 : Amp) ∈ orbitMarkedSet e U δ :=
    ⟨x_zero,(xNorm_zero _).trans_le hδ.1.le,0,mem_insert _ _,EventuallyEq.rfl⟩
  apply tendsto_order.2
  refine ⟨fun a ha => .of_forall fun _ => ha.trans_le (Real.sqrt_nonneg _),?_⟩
  intro ε hε
  obtain ⟨η,hη,hClose⟩ := hUniform ε hε
  filter_upwards [hz.eventually_le_const hδ.1,hz.eventually_lt_const hη] with n hSize hNear
  by_cases hLive : i < (h n).length
  · let y := Canonical.restart e (h n) i
    let t := waitTime (h n) i
    have hReg := regular_of_goodFamily e hU (hd n)
    have hy : SmoothEnergy y := (regular_restart e (regularMark e hReg (hm n)) hLive).1
    obtain ⟨k,hk,hEq⟩ := marked_restart e hReg (hm n) i
    have hMember : y ∈ orbitMarkedSet e U δ :=
      ⟨hy,hSize,_,mem_insert_of_mem _ ⟨_,hd n,k,hk,rfl⟩,hEq⟩
    have hDist : xNorm 2 (y - 0) < η := by
      rw [sub_zero]
      exact (lower_X (by decide : 2 ≤ 6) (hy 6)).2.trans_lt hNear
    have hClose' := hClose y hMember 0 h0 hDist t (hTime n)
    have hFree : toAmp c (F.tangent 0 v t) =ᵐ[volume] freeFlight t (toAmp c v) := by
      have hEq' := orbit_tangent_zero e he (hI 0 h0) hv.1 (t := t) (hTime n)
      have hComm : toAmp c (freeFlight t v) = freeFlight t (toAmp c v) :=
        softEnergy_weight_flight t v _
      rw [← hComm]
      exact hEq'.mono fun _ hk => by simp only [toAmp,weightedAmp,hk]
    have hA := ((hI y hMember).physical hv).1 t (hTime n)
    have hZ := ((hI 0 h0).physical hv).1 t (hTime n)
    rw [normCongr ((hDir n hLive).sub hFree.symm)]
    exact (amplitude_dist hA.1.2 hZ.1.2).symm.trans_lt hClose'
  · have hEnd := Nat.le_of_not_gt hLive
    have ht : waitTime (h n) i = 0 := by simp only [waitTime,List.getElem?_eq_none hEnd,Option.getD_none]
    rw [hi n hEnd,ht,freeFlight_zero]
    simpa only [tangentId,id_eq,sub_self,normAmp_zero] using hε

end QG.Scalar.Dynamics.Einstein
