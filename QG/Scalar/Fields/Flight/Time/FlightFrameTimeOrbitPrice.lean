import QG.Scalar.Geometry.Dirichlet.SpatialWord
import QG.Scalar.Geometry.Flow.ReadingJetWords

/-! Uniform bounds for the translated spatial words of an operator family. -/

noncomputable section

open Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option maxHeartbeats 1000000

local notation "Phase" => Canonical.BH.RegularFlow.Phase

theorem flight_frame_time_orbit_price {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsCompact K) {N : ℕ}
    (L : E → Phase →L[ℝ] FourierLp)
    (U : E × Space3 → Phase →L[ℝ] FourierLp)
    (hu : ∀ q ∈ K, ContDiffAt ℝ N U (q,0))
    (he : ∀ q ∈ K, ∀ (v : Amp), SmoothEnergy v → ∀ x : Space3,
      L q (coordinates 2 (DS.translate x v)) = U (q,x) (coordinates 2 v)) :
    ∃ C ≥ (0:ℝ), ∀ q ∈ K, ∀ n ≤ N, ∀ a : Fin n → Axis, ∀ v, SmoothEnergy v →
      ‖L q (coordinates 2 (spatialWord a v))‖ ≤ C * xNorm 2 v := by
  classical
  have hCont (i : Fin (N+1)) :
      ContinuousOn (fun q : E => iteratedFDeriv ℝ (i : ℕ) U (q, 0)) K := by
    intro q hq
    have hPair : Continuous (fun x : E => (x, (0 : Space3))) := continuous_id.prodMk continuous_const
    exact (((hu q hq).continuousAt_iteratedFDeriv (by exact_mod_cast Nat.le_of_lt_succ i.isLt)).comp
      (f := fun x : E => (x, (0 : Space3))) hPair.continuousAt).continuousWithinAt
  choose B hB using fun i => hK.exists_bound_of_continuousOn (hCont i)
  let C : ℝ := ∑ i : Fin (N+1), max 0 (B i)
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => le_max_left 0 (B i)
  refine ⟨C, hC, ?_⟩
  intro q hq n hn a v hv
  let i : Fin (N+1) := ⟨n, Nat.lt_succ_of_le hn⟩
  have hJet : ‖iteratedFDeriv ℝ n U (q, 0)‖ ≤ C :=
    ((hB i q hq).trans (le_max_right 0 (B i))).trans
      (Finset.single_le_sum (fun j _ => le_max_left 0 (B j)) (Finset.mem_univ i))
  have hOrder : (n : ℕ∞ω) ≤ N := by exact_mod_cast hn
  let T := ContinuousLinearMap.inr ℝ E Space3
  let Uq (p : E × Space3) := U ((q, 0) + p)
  have hShift : ContDiffAt ℝ (n : ℕ∞ω) Uq 0 := by
    have hAdd : ContDiff ℝ (n : ℕ∞ω) (fun p : E × Space3 => (q, 0) + p) :=
      contDiff_const.add contDiff_id
    apply ContDiffAt.comp 0 _ hAdd.contDiffAt
    simpa only [add_zero] using (hu q hq).of_le hOrder
  have hSlice : ContDiffAt ℝ (n : ℕ∞ω) (Uq ∘ T) (0 : Space3) := by
    apply ContDiffAt.comp 0 _ T.contDiff.contDiffAt
    simpa only [map_zero] using hShift
  obtain ⟨s, hs, hUs⟩ := hShift.contDiffOn le_rfl (by simp)
  obtain ⟨o, hos, ho, h0⟩ := mem_nhds_iff.mp hs
  have hPre : IsOpen (T ⁻¹' o) := ho.preimage T.continuous
  have hT0 : T 0 ∈ o := by simpa only [map_zero] using h0
  have hDeriv := T.iteratedFDerivWithin_comp_right (hUs.mono hos) ho.uniqueDiffOn
    hPre.uniqueDiffOn hT0 (i := n) le_rfl
  rw [iteratedFDerivWithin_of_isOpen n hPre hT0, iteratedFDerivWithin_of_isOpen n ho hT0,
    show Uq = (fun p : E × Space3 => U ((q, 0) + p)) from rfl,
    iteratedFDeriv_comp_add_left, map_zero, add_zero] at hDeriv
  let F (x : Space3) := coordinates 2 (DS.translate x v)
  let z := coordinates 2 v
  let A := ContinuousLinearMap.apply ℝ FourierLp z
  have hF : ContDiff ℝ (n : ℕ∞ω) F := contDiff_coordinates_translate hv 2 n
  have hOrbit : (L q) ∘ F = A ∘ (Uq ∘ T) := by
    funext x
    change L q (coordinates 2 (DS.translate x v)) = U ((q + 0, 0 + x)) (coordinates 2 v)
    simpa only [add_zero, zero_add] using he q hq v hv x
  have hWord := (spatialWord_iteratedFDeriv (m := 2) hv a).2
  have hValue : L q (coordinates 2 (spatialWord a v)) =
      (iteratedFDeriv ℝ n U (q, 0) (fun j => T (axis (a j)))) z := by
    calc
      _ = iteratedFDeriv ℝ n ((L q) ∘ F) 0 (axis ∘ a) := by
        rw [(L q).iteratedFDeriv_comp_left hF.contDiffAt le_rfl,
          ContinuousLinearMap.compContinuousMultilinearMap_coe]
        exact congrArg (L q) hWord.symm
      _ = _ := by
        rw [hOrbit, A.iteratedFDeriv_comp_left hSlice le_rfl, hDeriv]
        simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
          ContinuousMultilinearMap.compContinuousLinearMap_apply, A, ContinuousLinearMap.apply_apply]
  have hAxis (j : Fin n) : ‖T (axis (a j))‖ = 1 := by
    simp [T, Prod.norm_def, axis, PiLp.norm_single]
  have hEval : ‖iteratedFDeriv ℝ n U (q, 0) (fun j => T (axis (a j)))‖ ≤ C := by
    simpa only [hAxis, Finset.prod_const_one, mul_one] using
      (iteratedFDeriv ℝ n U (q, 0)).le_of_opNorm_le hJet (fun j => T (axis (a j)))
  rw [hValue]
  exact ((iteratedFDeriv ℝ n U (q, 0) (fun j => T (axis (a j)))).le_opNorm z).trans
    (mul_le_mul hEval (coordinates_norm_le_xNorm (hv 2)) (norm_nonneg _) hC)

end QG.Scalar.Fields
