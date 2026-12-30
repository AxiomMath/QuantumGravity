import QG.Scalar.Scattering.LateTime.Angles.LateAxisChart
import QG.Scalar.Scattering.LateTime.Angles.LateAxisKernel
import QG.Scalar.Scattering.LateTime.Angles.LateFramePull
import QG.Scalar.Scattering.LateTime.Angles.LateRestRow

/-! The output direction is held fixed in the rotating rest frame.
The canonical angular weight then depends only on the fixed pair
of shapes. Only the log mass moves inside the narrow kernel. -/

noncomputable section
open Set Filter
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel QG.Scalar.Binding Canonical LogMass ActiveBands

open private timelike_pair_leg_ne_zero from QG.Scalar.Scattering.SoftLimits.Packets.SoftRecoil

variable {u v q : Shell 2} {A : CollisionData} {c : Constants} {d : Data}
    {k : ℕ} {R : Shell 2 → VacancyRotation} {δ e G B : ℝ}

theorem late_pair_total (T : VacancyRotation) (hu : total u = (1,0)) :
    total (T.val ∘ u) = (1,0) := by
  have h : total (T.val ∘ u) = ((total u).1,T.val (total u).2) := by
    apply Prod.ext
    · simp only [total, Prod.fst_sum, nullVec, Function.comp_apply, T.val.norm_map]
    · simp only [total, Prod.snd_sum, nullVec, Function.comp_apply, map_sum]
  rw [h,hu]
  simp

theorem late_pair_nonzero (hu : total u = (1,0)) : ∀ a, u a ≠ 0 :=
  timelike_pair_leg_ne_zero _ (hu.symm ▸ unitOccupationTotal_future)

def latePairShell (R : Shell 2 → VacancyRotation) (u : Shell 2) : Shell 2 → Shell 2 :=
  lateMovingShell (fun z => (R z).val ∘ u)

def latePairFrame (R : Shell 2 → VacancyRotation) (K : KernelRS 2 2)
    (u v z : Shell 2) (i j : Spins 2) : ℂ :=
  lateFramePull (fun y => lateAxisSpin (R y) u i) (fun y => lateAxisSpin (R y) v j)
    (fun y a b => lateRestCurve (m:=0) (l:=0) K u v a b (Real.log (invariantMass (total y)))) z

set_option maxHeartbeats 600000 in
theorem late_pair_frame_eq (A : CollisionData) (c : Constants) (d : Data) (k : ℕ)
    (hu : total u = (1,0)) (hv : total v = (1,0)) (ho : OffPairPoles 2 2 u v)
    (hq : total q ∈ futureCone) (hR : (R q).val ∘ v = restShape q) (i j : Spins 2) :
    let K := block d A c k 2 2
    K (latePairShell R u q) q i j =
      lateLabPull (latePairShell R u) (latePairFrame R K u v) i j q := by
  intro K
  let M := invariantMass (total q)
  have hm : 0 < M := invariantMass_pos_of_future _ hq
  have hu' := late_pair_total (R q) hu
  have hv' := late_pair_total (R q) hv
  have hp : total (latePairShell R u q) = total q := total_shellAt _ hu' _ hq
  have hout : shellAt ((R q).val ∘ v) M (total q) = q :=
    by rw [hR]; exact shellAt_restShape q hq
  have hb := late_rest_boost d A c k le_rfl le_rfl hu' hv'
    (late_pair_nonzero hu') (late_pair_nonzero hv') (late_axis_poles _ hu hv ho) hq i j
  change K (latePairShell R u q) (shellAt ((R q).val ∘ v) M (total q)) i j =
    ∑ a, ∑ b, lateRestSpin (total q) (shellAt ((R q).val ∘ v) M (total q)) j b *
      K (M • ((R q).val ∘ u)) (M • ((R q).val ∘ v)) a b *
      lateRestSpin (total q) (latePairShell R u q) i a at hb
  rw [hout] at hb
  refine hb.trans ?_
  simp only [lateLabPull, lateFramePull, hp]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have he : K (M • ((R q).val ∘ u)) (M • ((R q).val ∘ v)) a b =
      latePairFrame R K u v q a b := by
    refine (late_axis_kernel d A c k (R q) hm hu hv ho a b).trans ?_
    simp only [latePairFrame,lateFramePull,lateRestCurve,Real.exp_log hm,
      Nat.zero_add,pow_zero,Complex.ofReal_one,one_mul,K,M]
  rw [he]

theorem late_pair_frame_jet {K : KernelRS 2 2}
    (hB : 1 ≤ B) (hm : invariantMass (total q) ∈ Icc δ e)
    (hδ : 0 < δ) (hlog : LateMotion (fun z : Shell 2 => Real.log (invariantMass (total z))) q B)
    (hu : ∀ i a, LateLabJet (fun z => lateAxisSpin (R z) u i a) q B)
    (hv : ∀ j b, LateLabJet (fun z => lateAxisSpin (R z) v j b) q B)
    (hK : ∀ a b, LateRestJet δ e G (lateRestCurve (m:=0) (l:=0) K u v a b))
    (i j : Spins 2) :
    LateLabJet (fun z => latePairFrame R K u v z i j) q (latePullCost 2 2 * B^3 * G) := by
  let x := Real.log (invariantMass (total q))
  have hx : Real.exp x ∈ Icc δ e := by rwa [show Real.exp x = _ from Real.exp_log (hδ.trans_le hm.1)]
  have hj (a b : Spins 2) : LateLabJet (lateRestCurve (m:=0) (l:=0) K u v a b) x G := by
    obtain ⟨hs,hv,hd⟩ := hK a b x hx
    exact ⟨hs,hv,by rwa [← norm_deriv_eq_norm_fderiv]⟩
  refine LateLabJet.mono (B:=latePullCost 2 2*B*B*(G*B)) ?_ (le_of_eq (by ring))
  unfold latePairFrame
  apply late_frame_pull_jet (hu i) (hv j)
  exact fun a b => LateLabJet.comp hlog (hj a b) hB

end QG.Scalar.Scattering
