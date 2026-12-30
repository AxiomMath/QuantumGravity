import QG.Geometry.Hamiltonian.RayVariation

/-! The spatial translation sign and the free vector field with the symplectic form. The
latter is the linear coefficient of the differentiated total germ on every test plane. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace QG.Geometry
open ScalarModel Approximation

def sliceDerivative (i : Axis) : Slice →ₗ[ℝ] Slice where
  toFun := sliceD i
  map_add' u v := by
    refine Prod.ext (Subtype.ext ?_) (map_add (testD i) _ _)
    funext a b
    exact map_add (testD i) _ _
  map_smul' t v := by
    refine Prod.ext (Subtype.ext ?_) (map_smul (testD i) _ _)
    funext a b
    exact map_smul (testD i) _ _

def sliceLap : Slice →ₗ[ℝ] Slice := ∑ i, (sliceDerivative i).comp (sliceDerivative i)

theorem sliceLap_apply (u : Slice) :
    (∀ i j, (sliceLap u).1.val i j = testLap (u.1.val i j)) ∧
      (sliceLap u).2 = testLap u.2 := by
  have he (a : Component) : component a (sliceLap u) = testLap (component a u) := by
    have h (i : Axis) (v : Slice) : component a (sliceDerivative i v) = testD i (component a v) := by
      rcases a with _ | ⟨j,k⟩ <;> rfl
    simp only [sliceLap, testLap, LinearMap.sum_apply, map_sum, LinearMap.comp_apply, h,
      sum_apply, ContinuousLinearMap.comp_apply]
  exact ⟨fun i j => he (some (i,j)), he none⟩

theorem flat_ibp (i : Axis) (u v : Slice) :
    flat u (sliceD i v) = -flat (sliceD i u) v := by
  have he (a : Component) (z : Slice) : inL2 (sliceD i z) a =
      scalarL2 (testD i (component a z)) := by
    rcases a with _ | ⟨j,k⟩ <;> rfl
  rw [flat_eq_inner, flat_eq_inner, PiLp.inner_apply, PiLp.inner_apply,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [he, he]; exact testL2_ibp ..

theorem flat_lap (u v : Slice) :
    flat (sliceLap u) v = -(∑ i, flat (sliceD i u) (sliceD i v)) := by
  rw [flat_eq_inner, sliceLap, LinearMap.sum_apply, map_sum,
    sum_inner, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← flat_eq_inner, flat_ibp, neg_neg]
  rfl

private theorem flat_symm (u v : Slice) : flat u v = flat v u := by
  rw [flat_eq_inner, flat_eq_inner, real_inner_comm]

private theorem flat_deriv (u w v y : Slice) :
    HasDerivAt (fun t : ℝ => flat (u + t • w) (v + t • y))
      (flat w v + flat u y) 0 := by
  rw [add_comm (flat w v)]
  simp only [flat_eq_inner, map_add, map_smul]
  simpa only [zero_smul, add_zero] using
    (pair_derivative (inL2 u) (inL2 w)).inner ℝ (pair_derivative (inL2 v) (inL2 y))

theorem translation_hamiltonian (z w : Label) (i : Axis) :
    HasDerivAt (fun t : ℝ => momentum3 (z + t • w) i)
      (ScalarModel.sigma (-sliceD i z.1, -sliceD i z.2) w) 0 := by
  have hd := (flat_deriv z.2 w.2 (sliceD i z.1) (sliceD i w.1)).neg
  have he (t : ℝ) : sliceD i (z.1 + t • w.1) = sliceD i z.1 + t • sliceD i w.1 := by
    change sliceDerivative i _ = _
    rw [map_add, map_smul]
    rfl
  simp only [momentum_flat, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, he]
  convert hd using 1
  rw [ScalarModel.sigma, flat_symm w.2, flat_ibp i z.2, flat_eq_inner, flat_eq_inner,
    flat_eq_inner, flat_eq_inner, map_neg, map_neg, inner_neg_left, inner_neg_left]
  ring

theorem freeEnergy_flat (z : Label) :
    freeEnergy z = (flat z.2 z.2 - flat (sliceLap z.1) z.1) / 2 := by
  rw [flat_lap, sub_neg_eq_add]
  let a (v : Slice) (x : Space3) := v.2 x * v.2 x + ∑ i, ∑ j, v.1.val i j x * v.1.val i j x
  have hi (v : Slice) : Integrable (a v) := flat_integrable v v
  change (∫ x, freeDensity z x) =
    ((∫ x, a z.2 x) + ∑ i, ∫ x, a (sliceD i z.1) x) / 2
  rw [← integral_finsetSum _ (fun i _ => hi (sliceD i z.1)), ← integral_add (hi _)
    (integrable_finsetSum _ (fun i _ => hi (sliceD i z.1))), ← integral_div]
  congr 1
  funext x
  have he : (∑ k, ∑ i, ∑ j, partialD (z.1.1.val i j) k x ^ 2) = tensorGradient z.1.1 x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  simp only [a, sliceD, ttD, testD_apply, ← pow_two, Finset.sum_add_distrib, he,
    freeDensity, tensorSquare, gradientSquare]
  ring

def waveVector (z : Label) : Label := (z.2, sliceLap z.1)

theorem free_hamiltonian (z w : Label) :
    HasDerivAt (fun t : ℝ => freeEnergy (z + t • w)) (ScalarModel.sigma (waveVector z) w) 0 := by
  have he : flat (sliceLap w.1) z.1 = flat (sliceLap z.1) w.1 := by
    rw [flat_lap, flat_lap]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ => flat_symm _ _)
  have hd := ((flat_deriv z.2 w.2 z.2 w.2).sub
    (flat_deriv (sliceLap z.1) (sliceLap w.1) z.1 w.1)).div_const 2
  simp only [freeEnergy_flat, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    map_add, map_smul]
  convert hd using 1
  simp only [ScalarModel.sigma, waveVector, he, flat_symm w.2 z.2]
  ring

theorem free_force {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {c : Constants} (C : Chart c) (b : Series) {d : ℕ} (hd : 4 ≤ d)
    (L : E →ₗ[ℝ] Label) (u v : E) :
    rayCoeff 1 (forceRay (fun y => b.germ C d (L y)) u v) =
      -ScalarModel.sigma (waveVector (L v)) (L u) := by
  have H := plane_bounds C L
  have h := H.restriction b d
  have he (w : E) : rayCoeff (1+1) (fun r : ℝ => b.germ C d (L (r • w))) = freeEnergy (L w) := by
    rw [rayCoeff, iteratedDeriv_ray h, H.protected_coeff b (by decide) (by omega),
      ← iteratedDeriv_ray H.energy]
    simp only [map_smul]
    exact energy_ray_coeff C (L w) (by decide : 1 + 1 < 3)
  have hv := rayCoeff_variation h 1 u v
  simp_rw [he, map_add, map_smul] at hv
  exact neg_eq_iff_eq_neg.mp (hv.unique (free_hamiltonian _ _))

end QG.Geometry
