import QG.Scalar.Geometry.Radial.Evolution.RadialFlatCutoff

/-! Extension of the flat Schwartz estimates to smooth fields with a
Dirichlet gradient and square-integrable source, in spatial Lebesgue measure. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Geometry

open private cutoffDefect scalarCutoffTest from QG.Scalar.Geometry.Dirichlet.ScalarApproxCutoff
open private VanishesL2 VanishesL2.add VanishesL2.sum cutoff_defect_l2
  radialCutoffHessianError radial_cutoff_hessian_error_vanishes radial_cutoff_test_hessian
  from QG.Scalar.Geometry.Radial.Evolution.RadialFlatCutoff
open private partialD_congr_nhds from QG.Geometry.Constraints.CutoffApproximation

private theorem radial_scalarL2_norm (f : Test) :
    ‖scalarL2 f‖ = lpNorm (⇑f) 2 volume :=
  Lp.norm_toLp f (f.memLp 2 volume)

private theorem radial_cutoff_limit_price {f : Function3} {F : ℕ → Test} {C : ℝ}
    (hf : Continuous f) (hC : 0 ≤ C)
    (hlocal : ∀ x, ∀ᶠ n in atTop, F n x = f x)
    (hbound : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ‖scalarL2 (F n)‖ ≤ C + ε) :
    MemLp f 2 volume ∧ lpNorm f 2 volume ≤ C := by
  have hb (ε : ℝ) (he : 0 < ε) : eLpNorm f 2 volume ≤ ENNReal.ofReal (C + ε) := by
    refine Lp.eLpNorm_le_of_ae_tendsto (u := atTop (α := ℕ)) ?_
      (fun n => ((F n).memLp 2 volume).aestronglyMeasurable) hf.aestronglyMeasurable ?_
    · filter_upwards [hbound ε he] with n hn
      rw [← ofReal_lpNorm ((F n).memLp 2 volume), ← radial_scalarL2_norm]
      exact ENNReal.ofReal_le_ofReal hn
    · exact Eventually.of_forall fun x => tendsto_const_nhds.congr' ((hlocal x).mono fun _ h => h.symm)
  have hm : MemLp f 2 volume :=
    (hb 1 one_pos).trans_lt ENNReal.ofReal_lt_top
  refine ⟨hm, ?_⟩
  apply le_of_forall_pos_le_add
  intro ε he
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb ε he)
  rwa [ENNReal.toReal_ofReal (add_nonneg hC he.le), ← lpNorm] at h

private theorem radial_test_source_bound {s : Function3} {T : ℕ → Test}
    (hs : MemLp s 2 volume)
    (hd : Tendsto (fun n => lpNorm (s - ⇑(T n)) 2 volume) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ‖scalarL2 (T n)‖ ≤ lpNorm s 2 volume + ε := by
  filter_upwards [hd.eventually (eventually_lt_nhds hε)] with n hn
  have hEq : ⇑(T n) = s - (s - ⇑(T n)) := by abel
  calc
    ‖scalarL2 (T n)‖ = lpNorm (⇑(T n)) 2 volume := radial_scalarL2_norm _
    _ ≤ lpNorm s 2 volume + lpNorm (s - ⇑(T n)) 2 volume := by
      nth_rw 1 [hEq]
      exact lpNorm_sub_le (g := s - ⇑(T n)) hs (by norm_num)
    _ ≤ lpNorm s 2 volume + ε := add_le_add_right hn.le _

private theorem radial_test_hessian_local {f : Function3} {U : ℕ → Test}
    (hu : ∀ x, ∀ᶠ n in atTop, (⇑(U n)) =ᶠ[𝓝 x] f)
    (i j : Axis) (x : Space3) :
    ∀ᶠ n in atTop, testD i (testD j (U n)) x = partialD (partialD f j) i x := by
  filter_upwards [hu x] with n hn
  have h := (partialD_congr_nhds (partialD_congr_nhds hn j) i).eq_of_nhds
  simpa only [testD_apply] using h

private theorem radial_scalarLap_cutoff (f : Function3) (hf : ∀ m : ℕ, ContDiff ℝ m f)
    (hbase : MemLp f 2 volume ∨ MemLp f 6 volume)
    (hgrad : ∀ j, MemLp (partialD f j) 2 volume) (hsource : MemLp (grad2 f) 2 volume) :
    ∃ U : ℕ → Test,
      Tendsto (fun n => lpNorm (grad2 f - ⇑(testLap (U n))) 2 volume) atTop (𝓝 0) ∧
      ∀ x, ∀ᶠ n in atTop, (⇑(U n)) =ᶠ[𝓝 x] f := by
  let U := scalarCutoffTest f hf
  refine ⟨U, ?_, fun x => ?_⟩
  · have hE (j : Axis) :=
      radial_cutoff_hessian_error_vanishes hbase hgrad j j
    obtain ⟨_, h⟩ := VanishesL2.add (cutoff_defect_l2 hsource [])
      (VanishesL2.sum Finset.univ (fun j _ => hE j))
    have he (n : ℕ) : grad2 f - ⇑(testLap (U n)) =
        grad2 f * cutoffDefect n + (fun x => ∑ j, radialCutoffHessianError f n j j x) := by
      rw [testLap_apply]
      funext x
      simp only [grad2, Pi.sub_apply, Pi.add_apply, Pi.mul_apply,
        Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ =>
        congrFun (radial_cutoff_test_hessian f hf n j j) x
    simpa only [he, spatialDerivative, List.foldr_nil] using h
  · filter_upwards [eventually_in_sobolevBall x] with n hn
    filter_upwards [(sobolevCutoff n).eventuallyEq_one_of_mem_ball hn] with y hy
    change f y * sobolevCutoff n y = f y
    rw [show sobolevCutoff n y = 1 from hy, mul_one]

/-- An individual Hessian entry of a smooth scalar with Dirichlet
gradient has physical L² norm at most that of its full Laplacian. -/
theorem radial_scalar_hessian_price (f : Function3) (hf : ∀ m : ℕ, ContDiff ℝ m f)
    (hbase : MemLp f 2 volume ∨ MemLp f 6 volume)
    (hgrad : ∀ j, MemLp (partialD f j) 2 volume) (hsource : MemLp (grad2 f) 2 volume)
    (i j : Axis) :
    MemLp (partialD (partialD f j) i) 2 volume ∧
      lpNorm (partialD (partialD f j) i) 2 volume ≤ lpNorm (grad2 f) 2 volume := by
  obtain ⟨U, hU, hl⟩ := radial_scalarLap_cutoff f hf hbase hgrad hsource
  refine radial_cutoff_limit_price (F := fun n => testD i (testD j (U n)))
    (partialD_smooth (m := 0) (partialD_smooth (m := 1) (hf 2) j) i).continuous
    lpNorm_nonneg (radial_test_hessian_local hl i j) (fun ε hε => ?_)
  filter_upwards [radial_test_source_bound hsource hU ε hε] with n hn
  exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (radial_test_hessian_norm_sq_le (U n) i j)).trans hn

/-- The Schwartz vector Hessian estimate extends to the smooth Dirichlet
domain with the same square sum of source norms. -/
theorem radial_vector_hessian_norm_sq_le (Y : Vector3) (hY : ∀ i (m : ℕ), ContDiff ℝ m (Y i))
    (hbase : ∀ i, MemLp (Y i) 2 volume ∨ MemLp (Y i) 6 volume)
    (hgrad : ∀ i j, MemLp (partialD (Y i) j) 2 volume)
    (hsource : ∀ i, MemLp (vectorLap Y i) 2 volume) (i j k : Axis) :
    MemLp (partialD (partialD (Y k) j) i) 2 volume ∧
      lpNorm (partialD (partialD (Y k) j) i) 2 volume ^ 2 ≤
        ∑ l, lpNorm (vectorLap Y l) 2 volume ^ 2 := by
  obtain ⟨U, hU, hl⟩ := radial_vectorLap_cutoff Y hY hbase hgrad hsource
  let S (r : ℝ) := Real.sqrt (∑ a : Axis, (lpNorm (vectorLap Y a) 2 volume + r) ^ 2)
  have hS : Continuous S := by dsimp [S]; fun_prop
  have h (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ‖scalarL2 (testD i (testD j (U n k)))‖ ≤ S 0 + ε := by
    have hsmall := hS.continuousAt (x := 0) |>.eventually_lt continuousAt_const (lt_add_of_pos_right _ hε)
    obtain ⟨d, hd, hδ⟩ := Metric.eventually_nhds_iff.mp hsmall
    let r := d / 2
    have hr : 0 < r := by dsimp [r]; positivity
    have hrS : S r < S 0 + ε := hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos hr]; dsimp [r]; linarith)
    have he : ∀ᶠ n in atTop, ∀ a : Axis,
        ‖scalarL2 (radialVectorLapTest (U n) a)‖ ≤ lpNorm (vectorLap Y a) 2 volume + r :=
      eventually_all.mpr fun a => radial_test_source_bound (hsource a) (hU a) r hr
    filter_upwards [he] with n hn
    apply le_trans _ hrS.le
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact (radial_test_vector_hessian_norm_sq_le (U n) i j k).trans (Finset.sum_le_sum fun a _ =>
      (sq_le_sq₀ (norm_nonneg _) (add_nonneg lpNorm_nonneg hr.le)).mpr (hn a))
  have hlim := radial_cutoff_limit_price (F := fun n => testD i (testD j (U n k)))
    (partialD_smooth (m := 0) (partialD_smooth (m := 1) (hY k 2) j) i).continuous
    (Real.sqrt_nonneg _) (radial_test_hessian_local (hl k) i j) h
  refine ⟨hlim.1, ?_⟩
  have hs := (sq_le_sq₀ lpNorm_nonneg (Real.sqrt_nonneg _)).mpr hlim.2
  simpa only [S, add_zero, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] using hs

/-- Componentwise source bounds can also be summed directly. -/
theorem radial_vector_hessian_price (Y : Vector3) (hY : ∀ i (m : ℕ), ContDiff ℝ m (Y i))
    (hbase : ∀ i, MemLp (Y i) 2 volume ∨ MemLp (Y i) 6 volume)
    (hgrad : ∀ i j, MemLp (partialD (Y i) j) 2 volume)
    (hsource : ∀ i, MemLp (vectorLap Y i) 2 volume) (i j k : Axis) :
    MemLp (partialD (partialD (Y k) j) i) 2 volume ∧
      lpNorm (partialD (partialD (Y k) j) i) 2 volume ≤ ∑ l, lpNorm (vectorLap Y l) 2 volume := by
  obtain ⟨hm, hn⟩ := radial_vector_hessian_norm_sq_le Y hY hbase hgrad hsource i j k
  refine ⟨hm, le_of_sq_le_sq (hn.trans ?_) (Finset.sum_nonneg fun _ _ => lpNorm_nonneg)⟩
  exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => lpNorm_nonneg)

end QG.Scalar.Geometry.Dirichlet
