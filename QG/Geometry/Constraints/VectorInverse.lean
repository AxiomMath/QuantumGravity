import QG.Geometry.Constraints.LaplaceInverse

/-! Inversion of the Euclidean longitudinal divergence. On the source
space the multiplier grad div Δ⁻¹ is a projection. Prove its identity on
a dense family of flat Laplacians, with no inverse at a second weight. -/

noncomputable section
namespace QG.Geometry
open ScalarModel

abbrev SobVector (s d : ℕ) := Axis → Sob s d

def sobHess (s : ℕ) (i j : Axis) : Sob (s+2) 0 →L[ℝ] Sob s 2 :=
  sobDeriv s 1 i ∘L sobDeriv (s+1) 0 j

theorem sobHess_test (s : ℕ) (i j : Axis) (f : Test) :
    sobHess s i j (includeTest (s+2) 0 f) = includeTest s 2 (testD i (testD j f)) := by
  simp only [sobHess, ContinuousLinearMap.comp_apply, sobDeriv_test]

theorem sobHess_trace (s : ℕ) (u : Sob (s+2) 0) :
    ∑ i, sobHess s i i u = sobLap s 0 u := by
  rw [sobLap, sum_apply]
  rfl

private theorem swap_inverse (s : ℕ) (i j k : Axis) (u : Sob (s+2) 0) :
    sobHess s i k (lapInv s (sobHess s k j u)) =
      sobHess s i j (lapInv s (sobHess s k k u)) := by
  let H (v : Sob (s+2) 0) := sobHess s i k (lapInv s (sobHess s k j v))
  let G (v : Sob (s+2) 0) := sobHess s i j (lapInv s (sobHess s k k v))
  have hH : Continuous H := by unfold H; fun_prop
  have hG : Continuous G := by unfold G; fun_prop
  let w := forgetOrder (s+2) 2 (s+2) 0
  have hw (f : Test) : w (includeTest (s+2) 2 f) = includeTest (s+2) 0 f :=
    forgetOrder_test le_rfl (by decide) f
  have he (v : Sob (s+2) 2) : H (w v) = G (w v) := by
    refine (dense_lap (s+2)).induction_on v
      (isClosed_eq (hH.comp w.continuous) (hG.comp w.continuous)) ?_
    intro f
    have hd (a b : Axis) : testD a (testD b (testLap f)) = testLap (testD a (testD b f)) :=
      testLap_commutes [a,b] f
    simp only [H, G, hw, sobHess_test, hd, lapInv_test]
    rw [testD_comm f k j, testD_comm (testD k f) k j]
  refine (dense_tests (s+2) 0).induction_on u (isClosed_eq hH hG) ?_
  intro f
  simpa only [hw] using he (includeTest (s+2) 2 f)

def longitudinalProjection (s : ℕ) : SobVector s 2 →L[ℝ] SobVector s 2 :=
  .pi fun i => ∑ j, sobHess s i j ∘L lapInv s ∘L ContinuousLinearMap.proj j

theorem longitudinalProjection_apply (s : ℕ) (v : SobVector s 2) (i : Axis) :
    longitudinalProjection s v i = ∑ j, sobHess s i j (lapInv s (v j)) := by
  simp only [longitudinalProjection, ContinuousLinearMap.pi_apply, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]

theorem longitudinalProjection_idem (s : ℕ) (v : SobVector s 2) :
    longitudinalProjection s (longitudinalProjection s v) = longitudinalProjection s v := by
  funext i
  simp only [longitudinalProjection_apply, map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [swap_inverse s i j, ← map_sum, sobHess_trace, lapInv_sobLap]

def sobVectorLap (s : ℕ) : SobVector (s+2) 0 →L[ℝ] SobVector s 2 :=
  (.id ℝ _ + (1/3 : ℝ) • longitudinalProjection s) ∘L
    ContinuousLinearMap.piMap (fun _ => sobLap s 0)

theorem sobVectorLap_apply (s : ℕ) (u : SobVector (s+2) 0) (i : Axis) :
    sobVectorLap s u i = sobLap s 0 (u i) + (1/3 : ℝ) • ∑ j, sobHess s i j (u j) := by
  change sobLap s 0 (u i) +
    (1/3 : ℝ) • longitudinalProjection s (fun j => sobLap s 0 (u j)) i = _
  rw [longitudinalProjection_apply]
  simp only [lapInv_sobLap]

def vectorInv (s : ℕ) : SobVector s 2 →L[ℝ] SobVector (s+2) 0 :=
  ContinuousLinearMap.piMap (fun _ => lapInv s) ∘L
    (.id ℝ _ - (1/4 : ℝ) • longitudinalProjection s)

theorem vectorInv_apply (s : ℕ) (v : SobVector s 2) (i : Axis) :
    vectorInv s v i = lapInv s (v i - (1/4 : ℝ) • longitudinalProjection s v i) := rfl

private theorem add_sub_projection (s : ℕ) (v : SobVector s 2) :
    let P := longitudinalProjection s
    (v + (1/3 : ℝ) • P v) - (1/4 : ℝ) • P (v + (1/3 : ℝ) • P v) = v ∧
      (v - (1/4 : ℝ) • P v) + (1/3 : ℝ) • P (v - (1/4 : ℝ) • P v) = v := by
  simp only [map_add, map_sub, map_smul, longitudinalProjection_idem]
  constructor <;> module

theorem vectorInv_sobVectorLap (s : ℕ) (u : SobVector (s+2) 0) :
    vectorInv s (sobVectorLap s u) = u := by
  let v : SobVector s 2 := fun i => sobLap s 0 (u i)
  let P := longitudinalProjection s
  change (fun i => lapInv s ((v + (1/3 : ℝ) • P v -
    (1/4 : ℝ) • P (v + (1/3 : ℝ) • P v)) i)) = u
  rw [(add_sub_projection s v).1]
  exact funext fun i => lapInv_sobLap s (u i)

theorem sobVectorLap_vectorInv (s : ℕ) (v : SobVector s 2) :
    sobVectorLap s (vectorInv s v) = v := by
  let w := v - (1/4 : ℝ) • longitudinalProjection s v
  have he : (fun i => sobLap s 0 (vectorInv s v i)) = w :=
    funext fun i => sobLap_lapInv s (w i)
  change (fun i => sobLap s 0 (vectorInv s v i)) + (1/3 : ℝ) •
    longitudinalProjection s (fun i => sobLap s 0 (vectorInv s v i)) = v
  rw [he]
  exact (add_sub_projection s v).2

def vectorEquiv (s : ℕ) : SobVector (s+2) 0 ≃L[ℝ] SobVector s 2 :=
  ContinuousLinearEquiv.equivOfInverse (sobVectorLap s) (vectorInv s)
    (vectorInv_sobVectorLap s) (sobVectorLap_vectorInv s)

end QG.Geometry
