import QG.Scalar.Scattering.Radial.RadialCollisionJump
import QG.Scalar.Scattering.UpperClock.Operators.UpperFrozenSum

/-! Number-slice jump bounds for the full physical signed collision generator. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Recognition

open private adjustedPairBlock_liftIntegrable originalMarkBlock_liftIntegrable
  from QG.Scalar.Scattering.Collision.Generators.AdjustedCollisionBlocks

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}

private theorem weighted_degree_tail_le {U θ : ℝ} (hU : 0 ≤ U) (hθ : 0 ≤ θ) (δ : ℝ) :
    (∑' d, ordinaryDegreeBudget U 0 {k | δ ≤ (k : ℝ)} d) ≤
      (∑' d, ordinaryDegreeBudget U θ univ d) * Real.exp (-θ * δ) := by
  let S : Set ℕ := {k | δ ≤ (k : ℝ)}
  rw [← tsum_mul_right]
  refine (summable_ordinaryDegreeBudget hU 0 S).tsum_le_tsum (fun d => ?_)
    ((summable_ordinaryDegreeBudget hU θ univ).mul_right _)
  by_cases hd : 5 ≤ d ∧ d ∈ S
  · have hδ : δ ≤ (d : ℝ) := hd.2
    have hExp : 1 ≤ Real.exp (θ * d + -θ * δ) :=
      Real.one_le_exp (by nlinarith [mul_nonneg hθ (sub_nonneg.mpr hδ)])
    rw [show ordinaryDegreeBudget U 0 S d =
      Real.exp (-(d : ℝ)^3) * U^((d : ℝ)-2-1/4) by simp [ordinaryDegreeBudget, hd]]
    simp only [ordinaryDegreeBudget, mem_univ, and_true, hd.1, ite_true, mul_assoc,
      ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (Real.rpow_nonneg hU _) hExp) (Real.exp_nonneg _)
  · rw [show ordinaryDegreeBudget U 0 S d = 0 from ite_eq_right hd]
    exact mul_nonneg (ordinaryDegreeBudget_nonneg hU _ _ _) (Real.exp_nonneg _)

/-- The ordinary part pays any nonnegative exponential weight in the jump
size using the same degree reserve. -/
theorem RadialJump.ordinary_weighted {δ D θ : ℝ} {v w : collisionCoreSubmodule x}
    (h : RadialJump p δ v w) (hD : 0 ≤ D) (hθ : 0 ≤ θ)
    (hB : RadialOrdinaryBound p A D v w) :
    ‖collisionCoreElement p (higherOrdinaryBlock A c univ) v w‖ ≤
      (∑' d, ordinaryDegreeBudget (c.vertex * D) θ univ d) *
        Real.exp (-θ * δ) * ‖v‖ * ‖w‖ := by
  let S : Set ℕ := {k | δ ≤ (k : ℝ)}
  have he (r s n : ℕ) :
      lifted p (higherOrdinaryBlock A c univ) r s n v w =
        lifted p (higherOrdinaryBlock A c S) r s n v w := by
    by_cases hd : r+s ∈ S
    · simp only [lifted, higherOrdinaryBlock, mem_univ, hd]
    · have hlt : ((r+s : ℕ) : ℝ) < δ := lt_of_not_ge hd
      rw [h _ r s n hlt, h _ r s n hlt]
  simp only [collisionCoreElement, liftElement, he]
  exact (hB S _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (weighted_degree_tail_le
      (mul_nonneg (vertex_pos c).le hD) hθ δ) (norm_nonneg _)) (norm_nonneg _))

private theorem wave_zero_off_number_slice {k a : ℕ} {v : x.H.E}
    (hv : x.F.number.P {(k : ℝ)} v = v) (h : a ≠ k) :
    x.F.wave a v =ᵐ[volume] 0 := by
  filter_upwards [x.F.count _ (measurableSet_singleton (k : ℝ)) a v] with z hz
  simpa only [hv, mem_singleton_iff, Nat.cast_inj, h, ite_false, Pi.zero_apply] using hz

private theorem coreElement_zero_of_number_slices (M : BlockLaw)
    (v w : collisionCoreSubmodule x) (i j : ℕ)
    (hi : x.F.number.P {(i : ℝ)} v = v) (hj : x.F.number.P {(j : ℝ)} w = w)
    (hM : ∀ r s n : ℕ, r+n = i → s+n = j → M r s = 0) :
    collisionCoreElement p M v w = 0 := by
  unfold collisionCoreElement liftElement
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
    Finset.sum_eq_zero fun n _ => ?_
  generalize a-n = r
  generalize b-n = s
  by_cases hr : r+n = i
  · by_cases hs : s+n = j
    · exact lifted_zero_block p M _ _ _ _ _ (hM r s n hr hs)
    · exact lifted_zero_wave p M _ _ (.inr (wave_zero_off_number_slice hj hs))
  · exact lifted_zero_wave p M _ _ (.inl (wave_zero_off_number_slice hi hr))

private theorem pair_core_zero_ne (v w : collisionCoreSubmodule x) (i j : ℕ)
    (hij : i ≠ j) (hi : x.F.number.P {(i : ℝ)} v = v) (hj : x.F.number.P {(j : ℝ)} w = w) :
    collisionCoreElement p (pairOnlyBlock (pairKernel A c true)) v w = 0 := by
  apply coreElement_zero_of_number_slices _ v w i j hi hj
  intro r s n hr hs
  have h₂₂ : (r,s) ≠ (2,2) := by
    rintro h
    obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp h
    exact hij (hr.symm.trans hs)
  simp [pairOnlyBlock, h₂₂]

private theorem base_core_zero_of_one_lt (v w : collisionCoreSubmodule x) (i j : ℕ)
    (hi : x.F.number.P {(i : ℝ)} v = v) (hj : x.F.number.P {(j : ℝ)} w = w)
    (hd : 1 < |(i : ℝ) - j|) :
    collisionCoreElement p (adjustedPairAndMarksBlock A c) v w = 0 := by
  apply coreElement_zero_of_number_slices _ v w i j hi hj
  intro r s n hr hs
  have h₂₂ : (r,s) ≠ (2,2) := by
    rintro h
    obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp h
    have hij : i = j := hr.symm.trans hs
    exact hd.not_ge (by simp [hij])
  have h₂₃ : (r,s) ≠ (2,3) := by
    rintro h
    obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp h
    have he : (j : ℝ) = (i : ℝ) + 1 := by exact_mod_cast (show j = i+1 by omega)
    exact hd.not_ge (abs_le.mpr ⟨by linarith, by linarith⟩)
  have h₃₂ : (r,s) ≠ (3,2) := by
    rintro h
    obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp h
    have he : (i : ℝ) = (j : ℝ) + 1 := by exact_mod_cast (show i = j+1 by omega)
    exact hd.not_ge (abs_le.mpr ⟨by linarith, by linarith⟩)
  simp [adjustedPairAndMarksBlock, pairOnlyBlock, originalMarkBlock, addedMarkBlock, h₂₂, h₂₃, h₃₂]

/-- At fixed lab energy, every off-diagonal matrix entry of the actual
full signed generator has a square-root occupation price and any fixed
exponential decay rate in the number jump. -/
theorem exists_collision_number_jump_bound (h : FullCollisionCoreBounds p A)
    (g : GeneratorLaw p A true) (hreserve : OrdinaryBandReserve p A)
    {D θ : ℝ} (hD : 0 ≤ D) (hθ : 0 ≤ θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i j : ℕ), i ≠ j → ∀ (u v y : x.H.E),
      boundedEnergy x D u → boundedEnergy x D v →
      x.F.number.P {(i : ℝ)} u = u → x.F.number.P {(j : ℝ)} v = v →
      Graph x.K.operator v y →
      ‖⟪u,y⟫_ℂ‖ ≤ C * Real.sqrt ((i : ℝ)+1) * Real.exp (-θ * |(i : ℝ)-j|) * ‖u‖ * ‖v‖ := by
  obtain ⟨L,hL,hmarks⟩ := exists_radialMarks_core_bound p A h.ratio_eq h.mark_radius
  let B := L * D^2
  let T := ∑' d, ordinaryDegreeBudget (c.vertex * D) θ univ d
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hT : 0 ≤ T := tsum_nonneg
    (ordinaryDegreeBudget_nonneg (mul_nonneg (vertex_pos c).le hD) _ _)
  refine ⟨B * Real.exp θ + T, add_nonneg (by positivity) hT, ?_⟩
  intro i j hij u v y hu hv hi hj hy
  have hNu : finiteCount x i u := by
    have hf := (radialNumber_singleton_support x i hu).2
    rwa [radialNumber_singleton x i, hi] at hf
  have hNv : finiteCount x j v := by
    have hf := (radialNumber_singleton_support x j hv).2
    rwa [radialNumber_singleton x j, hj] at hf
  let a : collisionCoreSubmodule x := ⟨u,i,D,hu,hNu⟩
  let b : collisionCoreSubmodule x := ⟨v,j,D,hv,hNv⟩
  have hNa := finiteCount_mono (le_max_left i j) hNu
  have hNb := finiteCount_mono (le_max_right i j) hNv
  rw [g.2.1 (max i j) D v u y hv hu hNb hNa hy, ← collisionCoreElement_eq p _ b a hNb hNa,
    prescribedBlock_true_collisionCoreElement_add p A h.ratio_eq h.mark_radius h.integrable_ordinary]
  let δ := |(i : ℝ)-j|
  let W := Real.sqrt ((i : ℝ)+1)
  have hW : 1 ≤ W := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (Nat.cast_nonneg i))
  have hb : ‖collisionCoreElement p (adjustedPairAndMarksBlock A c) b a‖ ≤
      B * Real.exp θ * W * Real.exp (-θ * δ) * ‖u‖ * ‖v‖ := by
    rw [collisionCoreElement_adjoint p (symmetric_adjustedPairAndMarksBlock A c) a b, Complex.norm_conj]
    by_cases hd : δ ≤ 1
    · rw [adjustedPairAndMarksBlock, add_assoc,
        collisionCoreElement_add_blocks (adjustedPairBlock_liftIntegrable p A)
          (collisionLiftIntegrable_add (originalMarkBlock_liftIntegrable p A h.ratio_eq)
            (addedMarkBlock_lift_integrable p A h.mark_radius)),
        pair_core_zero_ne a b i j hij hi hj, zero_add]
      have hp : 1 ≤ Real.exp θ * Real.exp (-θ * δ) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith [mul_nonneg hθ (sub_nonneg.mpr hd)])
      change _ ≤ B * Real.exp θ * W * Real.exp (-θ * δ) * ‖a‖ * ‖b‖
      calc
        _ ≤ B * W * ‖a‖ * ‖b‖ := hmarks D hD i a b hu hv hNu
        _ ≤ (B * W) * (Real.exp θ * Real.exp (-θ * δ)) * ‖a‖ * ‖b‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_right (by positivity) hp) (norm_nonneg _)) (norm_nonneg _)
        _ = _ := by ring
    · rw [base_core_zero_of_one_lt a b i j hi hj (lt_of_not_ge hd), norm_zero]
      positivity
  have hJump := radialJump_number p v u j i
  rw [hj,hi, abs_sub_comm (j : ℝ) (i : ℝ)] at hJump
  have hord : RadialOrdinaryBound p A D b a :=
    fun S N => hreserve S N D v u hD hv hu
  have ho := hJump.ordinary_weighted (p := p) (v := b) (w := a) hD hθ hord
  refine (norm_add_le _ _).trans ((add_le_add hb ho).trans ?_)
  have hOrdCost : T * Real.exp (-θ * δ) * ‖b‖ * ‖a‖ ≤
      T * W * Real.exp (-θ * δ) * ‖u‖ * ‖v‖ := by
    change T * Real.exp (-θ * δ) * ‖v‖ * ‖u‖ ≤ _
    rw [mul_right_comm (T * Real.exp (-θ * δ))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hT hW)
        (Real.exp_nonneg _)) (norm_nonneg _)) (norm_nonneg _)
  simpa only [add_mul] using add_le_add le_rfl hOrdCost

end QG.Scalar.Scattering
