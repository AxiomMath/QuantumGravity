import QG.Scalar.Geometry.Radial.Evolution.RadialFlatEllipticTestPrice
import QG.Scalar.Geometry.Dirichlet.ScalarApproxCutoff
import QG.Geometry.Constraints.Hessian

/-! Position cutoff commutators for the flat scalar and longitudinal
operators. The second derivatives of the uncut field are not assumed L². -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Geometry

open private cutoffDefect cutoffDefect_mul_l2 cutoffDefect_mul_l6 scalarCutoffTest
  spatial_sub from QG.Scalar.Geometry.Dirichlet.ScalarApproxCutoff

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

private structure VanishesL2 (U : ℕ → Function3) : Prop where
  mem : ∀ n, MemLp (U n) 2 volume
  limit : Tendsto (fun n => lpNorm (U n) 2 volume) atTop (𝓝 0)

private theorem VanishesL2.add {U V : ℕ → Function3} (hU : VanishesL2 U) (hV : VanishesL2 V) :
    VanishesL2 (fun n => U n + V n) := by
  refine ⟨fun n => (hU.mem n).add (hV.mem n), ?_⟩
  have h := hU.limit.add hV.limit
  rw [zero_add] at h
  exact squeeze_zero (fun _ => lpNorm_nonneg)
    (fun n => lpNorm_add_le (g := V n) (hU.mem n) (by norm_num)) h

private theorem VanishesL2.scale {U : ℕ → Function3} (hU : VanishesL2 U) (c : ℝ) :
    VanishesL2 (fun n => c • U n) := by
  refine ⟨fun n => (hU.mem n).const_smul c, ?_⟩
  simpa only [lpNorm_const_smul, coe_nnnorm, mul_zero] using hU.limit.const_mul ‖c‖

private theorem VanishesL2.sum {ι : Type*} {U : ι → ℕ → Function3} (I : Finset ι)
    (hU : ∀ i ∈ I, VanishesL2 (U i)) : VanishesL2 (fun n x => ∑ i ∈ I, U i n x) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨fun _ => MemLp.zero, ?_⟩
    change Tendsto (fun _ : ℕ => lpNorm (0 : Function3) 2 volume) atTop (𝓝 0)
    simpa only [lpNorm_zero] using (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop))
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hU i (Finset.mem_insert_self i I)).add (ih (fun j hj => hU j (Finset.mem_insert_of_mem hj)))

private theorem cutoff_defect_l2 {f : Function3} (hf : MemLp f 2 volume) (l : List Axis) :
    VanishesL2 (fun n => f * spatialDerivative (cutoffDefect n) l) :=
  ⟨(cutoffDefect_mul_l2 hf l).1, (cutoffDefect_mul_l2 hf l).2⟩

private def radialCutoffHessianError (f : Function3) (n : ℕ) (i j : Axis) : Function3 :=
  partialD f j * partialD (cutoffDefect n) i + partialD f i * partialD (cutoffDefect n) j +
    f * partialD (partialD (cutoffDefect n) j) i

private theorem radial_cutoff_hessian_error_vanishes {f : Function3}
    (hbase : MemLp f 2 volume ∨ MemLp f 6 volume) (hgrad : ∀ i, MemLp (partialD f i) 2 volume)
    (i j : Axis) : VanishesL2 (fun n => radialCutoffHessianError f n i j) := by
  have ha := cutoff_defect_l2 (hgrad j) [i]
  have hb := cutoff_defect_l2 (hgrad i) [j]
  have hc : VanishesL2 (fun n => f * spatialDerivative (cutoffDefect n) [i,j]) := by
    rcases hbase with h₂ | h₆
    · exact cutoff_defect_l2 h₂ _
    · obtain ⟨hm, ht⟩ := cutoffDefect_mul_l6 h₆ [i,j] (by simp)
      exact ⟨hm, ht⟩
  exact (ha.add hb).add hc

private theorem radial_cutoff_test_hessian (f : Function3) (hf : ∀ n : ℕ, ContDiff ℝ n f)
    (n : ℕ) (i j : Axis) :
    partialD (partialD f j) i - partialD (partialD (scalarCutoffTest f hf n) j) i =
      (partialD (partialD f j) i * cutoffDefect n) + radialCutoffHessianError f n i j := by
  have he : f - (scalarCutoffTest f hf n : Function3) = f * cutoffDefect n := by
    funext x
    change f x - f x * sobolevCutoff n x = f x * (1 - sobolevCutoff n x)
    ring
  change spatialDerivative f [i,j] - spatialDerivative (scalarCutoffTest f hf n) [i,j] = _
  rw [← spatial_sub hf (fun m => (scalarCutoffTest f hf n).smooth m), he]
  change spatialDerivative (fun x => f x * cutoffDefect n x) [i,j] = _
  rw [spatial_product hf (fun m => by
    change ContDiff ℝ m (1 - (sobolevCutoff n : Function3))
    exact contDiff_const.sub (sobolevCutoff n).contDiff)]
  funext x
  simp only [productLists, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.sum_cons, List.sum_nil, spatialDerivative, List.foldr_cons, List.foldr_nil,
    Pi.add_apply, Pi.mul_apply, radialCutoffHessianError]
  ring

private theorem radial_vectorLap_words {Y : Vector3} (hY : ∀ i (n : ℕ), ContDiff ℝ n (Y i))
    (i : Axis) (x : Space3) :
    vectorLap Y i x =
      ∑ j, (partialD (partialD (Y i) j) j x + (1 / 3 : ℝ) * partialD (partialD (Y j) j) i x) := by
  have h := partialD_sum Finset.univ (f := fun j => partialD (Y j) j)
      (fun j _ => (partialD_smooth (m := 1) (hY j 2) j).differentiable one_ne_zero x) i
  have he : divergence Y = (fun y => ∑ j, partialD (Y j) j y) := rfl
  simp only [vectorLap, he, h, grad2, Finset.sum_add_distrib, ← Finset.mul_sum]

private theorem radial_vectorLapTest_eval (U : Axis → Test) (i : Axis) :
    ⇑(radialVectorLapTest U i) = vectorLap (fun j => ⇑(U j)) i := by
  have hD : (⇑(∑ j, testD j (U j)) : Function3) = divergence (fun j => ⇑(U j)) := by
    funext x
    simp only [divergence, _root_.sum_apply, testD_apply]
  funext x
  simp only [radialVectorLapTest, _root_.add_apply, _root_.smul_apply,
    smul_eq_mul, testD_apply, hD, testLap_apply, vectorLap]

/-- Sources of the position-cutoff vector tests converge in physical L².
The only uncut top-order input is the full vector Laplacian. -/
theorem radial_vectorLap_cutoff (Y : Vector3) (hY : ∀ i (m : ℕ), ContDiff ℝ m (Y i))
    (hbase : ∀ i, MemLp (Y i) 2 volume ∨ MemLp (Y i) 6 volume)
    (hgrad : ∀ i j, MemLp (partialD (Y i) j) 2 volume)
    (hsource : ∀ i, MemLp (vectorLap Y i) 2 volume) :
    ∃ U : ℕ → Axis → Test,
      (∀ i, Tendsto (fun n => lpNorm (vectorLap Y i - ⇑(radialVectorLapTest (U n) i)) 2 volume)
        atTop (𝓝 0)) ∧
      ∀ i x, ∀ᶠ n in atTop, (⇑(U n i)) =ᶠ[𝓝 x] Y i := by
  let U (n : ℕ) (i : Axis) := scalarCutoffTest (Y i) (hY i) n
  refine ⟨U, fun i => ?_, fun i x => ?_⟩
  · let E (n : ℕ) (j : Axis) :=
      radialCutoffHessianError (Y i) n j j +
        (1 / 3 : ℝ) • radialCutoffHessianError (Y j) n i j
    have hE (j : Axis) : VanishesL2 (fun n => E n j) :=
      (radial_cutoff_hessian_error_vanishes (hbase i) (hgrad i) j j).add
        ((radial_cutoff_hessian_error_vanishes (hbase j) (hgrad j) i j).scale (1 / 3))
    have hf := (cutoff_defect_l2 (hsource i) []).add (VanishesL2.sum Finset.univ (fun j _ => hE j))
    have he (n : ℕ) : vectorLap Y i - ⇑(radialVectorLapTest (U n) i) =
        (vectorLap Y i * cutoffDefect n) + fun x => ∑ j, E n j x := by
      rw [radial_vectorLapTest_eval]
      funext x
      rw [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, radial_vectorLap_words hY,
        radial_vectorLap_words (fun k m => (U n k).smooth m)]
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      have h₁ := congrFun (radial_cutoff_test_hessian (Y i) (hY i) n j j) x
      have h₂ := congrFun (radial_cutoff_test_hessian (Y j) (hY j) n i j) x
      simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, E, Pi.smul_apply, smul_eq_mul, U] at h₁ h₂ ⊢
      linear_combination h₁ + (1 / 3 : ℝ) * h₂
    simpa only [he, spatialDerivative, List.foldr_nil] using hf.limit
  · filter_upwards [eventually_in_sobolevBall x] with n hn
    filter_upwards [(sobolevCutoff n).eventuallyEq_one_of_mem_ball hn] with y hy
    change Y i y * sobolevCutoff n y = Y i y
    rw [show sobolevCutoff n y = 1 from hy, mul_one]

end QG.Scalar.Geometry.Dirichlet
