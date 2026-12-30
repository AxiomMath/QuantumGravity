import QG.Scalar.Laboratory.Newton.Probes.NewtonHitStable
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitPaths
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadLiftLower
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadLiftLimit

/-! Remove the spectator count cutoff on the transported local test. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Witness Boson Fields Scattering Recognition QG.Spectral
open QG.Scalar.Laboratory QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows Bump)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open private split from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.BandFockProduct

variable {c : Constants} {V : Set Space3}

theorem broad_lift_mul (hV : MeasurableSet V) (K M : Op (bandSpace c V)) :
    bandLift c hV (K*M) = bandLift c hV K * bandLift c hV M := by
  let J := split (x := base c) hV
  change J.right.pull (K*M) = J.right.pull K * J.right.pull M
  apply onTotal (QG.Witness.pairTotal J)
  rintro ⟨u,w⟩
  rw [mul_apply_eq_comp, J.second (K*M) u w, J.second M u w]
  exact (J.second K u (M w)).symm

theorem broad_lift_one (c : Constants) (hV : MeasurableSet V) :
    bandLift c hV 1 = 1 := (split (x := base c) hV).right.total

/-- A polynomial in supported modes agrees on an arbitrary finite input
cut with an operator on the inside factor. The intermediate count used
for a product can depend on the polynomial to its right. -/
theorem broad_lift_polynomial (c : Constants) (hV : MeasurableSet V)
    {A : ℕ → Op completedHilbert} (hA : A ∈ newtonHitAlgebra V) :
    ∀ n, ∃ K : Op (bandSpace c V), ∀ᶠ m in atTop,
      A m * newtonHitQ n = bandLift c hV K * newtonHitQ n := by
  have adj (S T : Op completedHilbert) : (S*T).adjoint = T.adjoint * S.adjoint :=
    ContinuousLinearMap.adjoint_comp _ _
  unfold newtonHitAlgebra at hA
  induction hA using Algebra.adjoin_induction with
  | mem A hA =>
    obtain ⟨f,hf,hs,rfl|rfl⟩ := hA
    · intro n
      obtain ⟨K,hK,_⟩ := broad_lift_lower c hV hf hs n
      exact ⟨K,(eventually_ge_atTop n).mono fun m hm => (newtonHitLower_right hm hf).trans hK.symm⟩
    · intro n
      obtain ⟨K,_,hK⟩ := broad_lift_lower c hV hf hs n
      refine ⟨K.adjoint,?_⟩
      filter_upwards [eventually_gt_atTop n] with m hm
      have eq := congrArg ContinuousLinearMap.adjoint ((newtonHitLower_left hm hf).trans hK.symm)
      simpa only [adj,newtonHitQ_adj,bandLift_adjoint] using eq
  | algebraMap z =>
    intro n
    refine ⟨z • 1,.of_forall fun m => ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    simp only [Pi.smul_apply,Pi.one_apply,bandLift_smul,broad_lift_one]
  | add _ _ _ _ ha hb =>
    intro n
    obtain ⟨K,hK⟩ := ha n
    obtain ⟨M,hM⟩ := hb n
    refine ⟨K+M,?_⟩
    filter_upwards [hK,hM] with m hK hM
    have add : bandLift c hV (K+M) = bandLift c hV K + bandLift c hV M :=
      map_add (split (x := base c) hV).right.pull K M
    rw [Pi.add_apply,add,add_mul,add_mul,hK,hM]
  | mul A B _ hb ha hB =>
    intro n
    obtain ⟨k,hk⟩ := (newtonHitAlgebra_sides (V := V) hb n).exists
    obtain ⟨K,hK⟩ := ha k
    obtain ⟨M,hM⟩ := hB n
    refine ⟨K*M,?_⟩
    filter_upwards [hk,hK,hM] with m hCut hK hM
    rw [Pi.mul_apply,broad_lift_mul,mul_assoc,mul_assoc]
    calc
      _ = A m * (newtonHitQ k * (B m * newtonHitQ n)) := by rw [hCut.1]
      _ = _ := by rw [← mul_assoc,hK,mul_assoc,hCut.1,hM]

/-- All square compressions being approximable in the same band
forces the full bounded operator to act trivially on spectators. -/
theorem broad_lift_space (c : Constants) (hV : MeasurableSet V) {A : Op completedHilbert}
    (hA : ∀ n, newtonHitQ n * A * newtonHitQ n ∈ newtonHitSpace V n) :
    ∃ K, A = bandLift c hV K := by
  apply broad_band_lift_limit c hV
  intro n ε hε
  obtain ⟨B,hB,hDist⟩ := Metric.mem_closure_iff.mp
    (show _ ∈ closure (newtonHitForms V n : Set (Op completedHilbert)) from hA n) ε hε
  obtain ⟨P,hP,hEq⟩ := hB
  obtain ⟨K,hK⟩ := broad_lift_polynomial c hV hP n
  obtain ⟨m,hEq,hK⟩ := (hEq.and hK).exists
  rw [dist_eq_norm,← hEq,mul_assoc _ (P m),hK,← mul_assoc] at hDist
  exact ⟨K,hDist.le⟩

end QG.Scalar.Dynamics.Radiation
