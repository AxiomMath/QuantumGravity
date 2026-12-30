import QG.Scalar.Fields.Returns.Laws.ScalarComplementaryWaves
import QG.Scalar.Geometry.Dirichlet.AuxSobolev
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A spatial TT tensor nonnegative on every scalar configuration stress vanishes. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Fields
open ScalarModel QG.Geometry QG.Approximation QG.Scalar.Geometry

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000

private theorem dyad_pairing (v : TensorL2) (u : Test) (ξ : Space3) :
    ⟪v, tensorL2 (scalarEnvelopeDyad u ξ)⟫_ℝ =
      ∑ i, ∑ j, (ξ i * ξ j) * ⟪v (i,j), scalarL2 (multiplyTest u u)⟫_ℝ := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [tensorL2_apply, scalarEnvelopeDyad, map_smul, real_inner_smul_right]

private theorem projection_pairing {v w : TensorL2} (hv : WeakTT v) :
    ⟪v, spatialTT.starProjection w⟫_ℝ = ⟪v, w⟫_ℝ := by
  rw [real_inner_comm, Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr hv, real_inner_comm v w]

private theorem dyad_nonnegative {c : Constants} {v : TensorL2} (hv : WeakTT v)
    (h : ∀ f : Test, 0 ≤ ⟪v, scalarForce c f⟫_ℝ) (u : Test)
    (hu : HasCompactSupport (u : Space3 → ℝ)) (ξ : Space3) :
    0 ≤ ⟪v, tensorL2 (scalarEnvelopeDyad u ξ)⟫_ℝ := by
  obtain ⟨f, g, hlim⟩ := complementary_scalarForce_tendsto c ξ u hu
  have hc : Continuous (fun w : TensorL2 => ⟪v, w⟫_ℝ) := continuous_const.inner continuous_id
  have ht := hc.continuousAt.tendsto.comp hlim
  have hp := ge_of_tendsto' ht (fun n => by
    change 0 ≤ ⟪v, scalarForce c (f n) + scalarForce c (g n)⟫_ℝ
    rw [inner_add_right]
    exact add_nonneg (h _) (h _))
  change 0 ≤ ⟪v, (c.kappa / 2) • spatialTT.starProjection
    (tensorL2 (scalarEnvelopeDyad u ξ))⟫_ℝ at hp
  rw [real_inner_smul_right, projection_pairing hv] at hp
  exact nonneg_of_mul_nonneg_right hp (half_pos (kappa_pos c))

private theorem axis_entry (i j : Axis) : (axis i) j = if j = i then 1 else 0 := by
  simp [axis]

private theorem dyad_axis_pair (v : TensorL2) (u : Test) (a b : Axis) (t : ℝ) :
    ⟪v, tensorL2 (scalarEnvelopeDyad u (axis a + t • axis b))⟫_ℝ =
      ⟪v (a,a), scalarL2 (multiplyTest u u)⟫_ℝ +
      t * ⟪v (a,b), scalarL2 (multiplyTest u u)⟫_ℝ +
      t * ⟪v (b,a), scalarL2 (multiplyTest u u)⟫_ℝ +
      t^2 * ⟪v (b,b), scalarL2 (multiplyTest u u)⟫_ℝ := by
  rw [dyad_pairing]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, axis_entry]
  simp only [add_mul, mul_add, Finset.sum_add_distrib, mul_ite, ite_mul,
    mul_zero, zero_mul, mul_one, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

private theorem square_pairing_zero {c : Constants} {v : TensorL2} (hv : WeakTT v)
    (h : ∀ f : Test, 0 ≤ ⟪v, scalarForce c f⟫_ℝ) (u : Test)
    (hu : HasCompactSupport (u : Space3 → ℝ)) (a b : Axis) :
    ⟪v (a,b), scalarL2 (multiplyTest u u)⟫_ℝ = 0 := by
  let J (i j : Axis) : ℝ := ⟪v (i,j), scalarL2 (multiplyTest u u)⟫_ℝ
  have hd (i : Axis) : 0 ≤ J i i := by
    have hh := dyad_nonnegative hv h u hu (axis i + (0 : ℝ) • axis i)
    rw [dyad_axis_pair] at hh
    simpa [J] using hh
  have hz : ∑ i, J i i = 0 := by
    simp only [J, ← sum_inner, hv.trace, inner_zero_left]
  have he (i : Axis) : J i i = 0 := by
    exact le_antisymm ((Finset.single_le_sum (fun j _ => hd j) (Finset.mem_univ i)).trans_eq hz) (hd i)
  have hplus := dyad_nonnegative hv h u hu (axis a + (1 : ℝ) • axis b)
  have hminus := dyad_nonnegative hv h u hu (axis a + (-1 : ℝ) • axis b)
  rw [dyad_axis_pair] at hplus hminus
  change 0 ≤ J a a + 1 * J a b + 1 * J b a + 1^2 * J b b at hplus
  change 0 ≤ J a a + (-1) * J a b + (-1) * J b a + (-1)^2 * J b b at hminus
  have hs : J b a = J a b := by simp only [J, hv.symm b a]
  change J a b = 0
  rw [he a, he b, hs] at hplus hminus
  linarith

private theorem product_pairing_zero {c : Constants} {v : TensorL2} (hv : WeakTT v)
    (h : ∀ f : Test, 0 ≤ ⟪v, scalarForce c f⟫_ℝ) (u w : Test)
    (hu : HasCompactSupport (u : Space3 → ℝ)) (hw : HasCompactSupport (w : Space3 → ℝ))
    (a b : Axis) : ⟪v (a,b), scalarL2 (multiplyTest u w)⟫_ℝ = 0 := by
  have hp : HasCompactSupport (⇑(u+w)) := hu.add hw
  have hm : HasCompactSupport (⇑(u-w)) := hu.sub hw
  have he : multiplyTest (u+w) (u+w) - multiplyTest (u-w) (u-w) =
      (4 : ℝ) • multiplyTest u w := by
    ext x
    simp only [multiplyTest_apply, add_apply, sub_apply, smul_apply, smul_eq_mul]
    ring
  have hh := congrArg (fun g : Test => ⟪v (a,b), scalarL2 g⟫_ℝ) he
  change ⟪v (a,b), scalarL2 (multiplyTest (u+w) (u+w) - multiplyTest (u-w) (u-w))⟫_ℝ =
    ⟪v (a,b), scalarL2 ((4 : ℝ) • multiplyTest u w)⟫_ℝ at hh
  rw [map_sub, map_smul, inner_sub_right, real_inner_smul_right,
    square_pairing_zero hv h _ hp, square_pairing_zero hv h _ hm] at hh
  linarith

private theorem inner_scalarL2_integral (v : RealL2) (g : Test) :
    ⟪v, scalarL2 g⟫_ℝ = ∫ x, v x * g x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [g.coeFn_toLp 2 volume] with x hx
  change ⟪v x, g.toLp 2 volume x⟫_ℝ = _
  simp [hx, mul_comm]

private theorem test_pairing_zero {c : Constants} {v : TensorL2} (hv : WeakTT v)
    (h : ∀ f : Test, 0 ≤ ⟪v, scalarForce c f⟫_ℝ) (g : Test) (a b : Axis) :
    ⟪v (a,b), scalarL2 g⟫_ℝ = 0 := by
  let bump (n : ℕ) : Test := (sobolevCutoff n).hasCompactSupport.toSchwartzMap
    (sobolevCutoff n).contDiff
  have hb (n : ℕ) : HasCompactSupport (⇑(bump n)) := (sobolevCutoff n).hasCompactSupport
  have hgb (n : ℕ) : HasCompactSupport (⇑(multiplyTest g (bump n))) := (hb n).mul_left
  let A (x : Space3) : ℝ := v (a,b) x * g x
  let F (n : ℕ) (x : Space3) : ℝ := (sobolevCutoff n x)^2 * A x
  have hA : Integrable A := by
    refine (L2.integrable_inner (𝕜 := ℝ) (v (a,b)) (scalarL2 g)).congr ?_
    filter_upwards [g.coeFn_toLp 2 volume] with x hx
    change ⟪v (a,b) x, g.toLp 2 volume x⟫_ℝ = _
    simp [hx, A, mul_comm]
  have hF (n : ℕ) : ∫ x, F n x = 0 := by
    rw [← product_pairing_zero hv h (multiplyTest g (bump n)) (bump n) (hgb n) (hb n) a b,
      inner_scalarL2_integral]
    congr 1
    funext x
    simp only [F, A, multiplyTest_apply]
    change sobolevCutoff n x ^ 2 * (v (a,b) x * g x) =
      v (a,b) x * (g x * sobolevCutoff n x * sobolevCutoff n x)
    ring
  have ht : Tendsto (fun n => ∫ x, F n x) atTop (𝓝 (∫ x, A x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖A x‖) ?_ hA.norm ?_ ?_
    · intro n
      exact ((sobolevCutoff n).contDiff (n := 0)).continuous.aestronglyMeasurable.pow 2 |>.mul
        hA.aestronglyMeasurable
    · intro n
      filter_upwards with x
      simp only [F, norm_mul, norm_pow, Real.norm_of_nonneg
        ((sobolevCutoff n).nonneg (x := x))]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀
        (sobolevCutoff n).nonneg (sobolevCutoff n).le_one)
    · filter_upwards with x
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [sobolevRadius_tendsto.eventually_ge_atTop ‖x‖] with n hn
      have hb : x ∈ Metric.closedBall (0 : Space3) (sobolevCutoff n).rIn := by
        rwa [Metric.mem_closedBall, dist_zero_right]
      simp only [F, (sobolevCutoff n).one_of_mem_closedBall hb, one_pow, one_mul]
  rw [inner_scalarL2_integral]
  have ht' : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (∫ x, A x)) :=
    ht.congr fun n => hF n
  exact (tendsto_nhds_unique tendsto_const_nhds ht').symm

/-- The positive dual of the actual scalar configuration stresses in the
spatial TT Hilbert space is trivial. -/
theorem scalarForce_spatialTT_dual {c : Constants} {v : TensorL2} (hv : WeakTT v)
    (h : ∀ f : Test, 0 ≤ ⟪v, scalarForce c f⟫_ℝ) : v = 0 := by
  apply hv.eq_zero
  intro q
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [tensorL2_apply, test_pairing_zero hv h, Finset.sum_const_zero]

end QG.Scalar.Fields
