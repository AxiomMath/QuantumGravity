import QG.Scalar.Scattering.Radial.RadialOrdinaryJump
import QG.Scalar.Scattering.Radial.RadialClip
import QG.Scalar.Scattering.UpperClock.Operators.UpperCellCompression

/-! Off-diagonal bounds for the actual signed generator. The reference
energy for the ordinary budget can be far below the energy of the vectors.
For the high cells a single constant suffices for every endpoint. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical.UpperClock

open private energy_number_commute from QG.Scalar.Scattering.UpperClock.Operators.UpperCellCompression

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}

/-- The resolution used for a bounded power on a collision band. The
off-diagonal price is in terms of the incoming count with plateau K. -/
structure RadialEntries (x : Realized c) (F : Spectral x.H ℕ) (K : ℕ) (D C : ℝ) : Prop where
  cut : ∀ N v, finiteCount x N v → F.P (Iic N) v = v
  domain : ∀ i v, boundedEnergy x D v → F.P {i} v ∈ x.K.operator.domain
  bound : ∀ i j : ℕ, i ≠ j → ∀ v w, boundedEnergy x D v → boundedEnergy x D w →
    ∀ y, Graph x.K.operator (F.P {i} v) y →
      ‖⟪F.P {j} w,y⟫_ℂ‖ ≤ C * ((1+max K i : ℕ) : ℝ) * Real.exp (-|(i:ℝ)-j|) *
        ‖F.P {i} v‖ * ‖F.P {j} w‖

private def jumpCost (c : Constants) (B E : ℝ) : ℝ :=
  2 * B * Real.exp 5 + ∑' d, ordinaryDegreeBudget (c.vertex*E) 1 univ d

private theorem jumpCost_nonneg (c : Constants) {B E : ℝ} (hB : 0 ≤ B) (hE : 0 ≤ E) :
    0 ≤ jumpCost c B E := add_nonneg (by positivity)
  (tsum_nonneg (ordinaryDegreeBudget_nonneg (mul_nonneg (vertex_pos c).le hE) _ _))

private theorem core_jump_bound (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    {B D E : ℝ} (hB : 0 ≤ B) (hE : 0 ≤ E) (K i j : ℕ)
    (v w : collisionCoreSubmodule x) (hv : boundedEnergy x D v) (hw : boundedEnergy x D w)
    (hj : RadialJump p |(i:ℝ)-j| v w) (hOrd : RadialOrdinaryBound p A E v w)
    (hbase : ‖collisionCoreElement p (adjustedPairAndMarksBlock A c) v w‖ ≤
      B * (((i+K : ℕ) : ℝ)+1) * ‖v‖ * ‖w‖)
    (y : x.H.E) (hy : Graph x.K.operator v y) :
    ‖⟪(w : x.H.E),y⟫_ℂ‖ ≤ jumpCost c B E * ((1+max K i : ℕ) : ℝ) *
      Real.exp (-|(i:ℝ)-j|) * ‖v‖ * ‖w‖ := by
  let N := max v.property.choose w.property.choose
  have hN := finiteCount_mono (le_max_left v.property.choose w.property.choose)
    v.property.choose_spec.choose_spec.2
  have hM := finiteCount_mono (le_max_right v.property.choose w.property.choose)
    w.property.choose_spec.choose_spec.2
  rw [g.2.1 N D v w y hv hw hN hM hy, ← collisionCoreElement_eq p _ v w hN hM,
    prescribedBlock_true_collisionCoreElement_add p A h.ratio_eq h.mark_radius h.integrable_ordinary]
  let δ := |(i:ℝ)-j|
  let m := ((1+max K i : ℕ) : ℝ)
  let T := ∑' d, ordinaryDegreeBudget (c.vertex*E) 1 univ d
  have hm : 1 ≤ m := by simp [m]
  have hT : 0 ≤ T := tsum_nonneg
    (ordinaryDegreeBudget_nonneg (mul_nonneg (vertex_pos c).le hE) _ _)
  have hb : ‖collisionCoreElement p (adjustedPairAndMarksBlock A c) v w‖ ≤
      2 * B * Real.exp 5 * m * Real.exp (-δ) * ‖v‖ * ‖w‖ := by
    by_cases hd : δ ≤ 5
    · have hp : 1 ≤ Real.exp 5 * Real.exp (-δ) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by linarith)
      have hc : ((i+K : ℕ) : ℝ)+1 ≤ 2 * m := by
        dsimp [m]
        exact_mod_cast (show i+K+1 ≤ 2 * (1+max K i) by omega)
      refine hbase.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
        (norm_nonneg _)) (norm_nonneg _))
      calc
        _ ≤ B * (2*m) * 1 := by rw [mul_one]; gcongr
        _ ≤ B * (2*m) * (Real.exp 5 * Real.exp (-δ)) :=
          mul_le_mul_of_nonneg_left hp (by positivity)
        _ = _ := by ring
    · rw [hj.base_zero A (lt_of_not_ge hd),norm_zero]
      positivity
  have ho := hj.ordinary hE hOrd
  refine (norm_add_le _ _).trans ((add_le_add hb ho).trans ?_)
  change _ + T * Real.exp (-δ) * ‖v‖ * ‖w‖ ≤
    (2 * B * Real.exp 5 + T) * m * Real.exp (-δ) * ‖v‖ * ‖w‖
  simp only [add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hT hm) (Real.exp_nonneg _))
    (norm_nonneg _)) (norm_nonneg _))

private theorem radialEntries_of_slices (h : FullCollisionCoreBounds p A)
    (g : GeneratorLaw p A true) (F : Spectral x.H ℕ) (K : ℕ)
    {B D E : ℝ} (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hcut : ∀ N v, finiteCount x N v → F.P (Iic N) v = v)
    (hs : ∀ i v, boundedEnergy x D v →
      boundedEnergy x D (F.P {i} v) ∧ finiteCount x (i+K) (F.P {i} v))
    (hstep : ∀ i j : ℕ, i ≠ j → ∀ v w : collisionCoreSubmodule x,
      boundedEnergy x D v → boundedEnergy x D w → finiteCount x (i+K) v →
      F.P {i} v = v → F.P {j} w = w →
      RadialJump p |(i:ℝ)-j| v w ∧ RadialOrdinaryBound p A E v w ∧
      ‖collisionCoreElement p (adjustedPairAndMarksBlock A c) v w‖ ≤
        B * (((i+K : ℕ) : ℝ)+1) * ‖v‖ * ‖w‖) :
    RadialEntries x F K D (jumpCost c B E) := by
  refine ⟨hcut,fun i v hv => g.1 ⟨i+K,D,hs i v hv⟩,?_⟩
  intro i j hij v w hv hw y hy
  let a : collisionCoreSubmodule x := ⟨F.P {i} v,i+K,D,hs i v hv⟩
  let b : collisionCoreSubmodule x := ⟨F.P {j} w,j+K,D,hs j w hw⟩
  have hid (k : ℕ) (z : x.H.E) : F.P {k} (F.P {k} z) = F.P {k} z := by
    change (F.P {k} * F.P {k}) z = _
    rw [← F.inter _ _ (measurableSet_singleton k) (measurableSet_singleton k), inter_self]
  obtain ⟨hJump,hOrd,hBase⟩ := hstep i j hij a b (hs i v hv).1 (hs j w hw).1 (hs i v hv).2
    (hid i v) (hid j w)
  exact core_jump_bound h g hB hE K i j a b (hs i v hv).1 (hs j w hw).1 hJump hOrd hBase y hy

theorem radialNumber_singleton (x : Realized c) (i : ℕ) :
    (radialNumber x).P {i} = x.F.number.P {(i : ℝ)} := by
  rw [radialNumber_P_eq, Set.image_singleton]

theorem radialNumber_singleton_support (x : Realized c) (i : ℕ) {D : ℝ} {v : x.H.E}
    (hv : boundedEnergy x D v) :
    boundedEnergy x D ((radialNumber x).P {i} v) ∧ finiteCount x i ((radialNumber x).P {i} v) := by
  rw [radialNumber_singleton]
  refine ⟨?_,?_⟩
  · change (x.F.energy.P (Iic D) * x.F.number.P {(i : ℝ)}) v = _
    rw [(energy_number_commute x measurableSet_Iic (measurableSet_singleton (i : ℝ))).eq,
      mul_apply_eq_comp, hv]
  · change (x.F.number.P (Iic (i : ℝ)) * x.F.number.P {(i : ℝ)}) v = _
    rw [← x.F.number.inter _ _ measurableSet_Iic (measurableSet_singleton (i : ℝ)),
      Set.inter_eq_right.mpr (singleton_subset_iff.mpr (mem_Iic.mpr le_rfl))]

/-- The physical number resolution gives a fixed-band estimate without
any additional small-mass assumptions. -/
theorem radialEntries_number (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (hr : OrdinaryBandReserve p A) {D : ℝ} (hD : 0 ≤ D) :
    ∃ C ≥ (0 : ℝ), RadialEntries x (radialNumber x) 0 D C := by
  obtain ⟨B,hB,hBase⟩ := adjustedPairAndMarks_count_bound p A h.ratio_eq h.mark_radius D
  refine ⟨_,jumpCost_nonneg c hB hD,radialEntries_of_slices h g _ 0 hB hD ?_ ?_ ?_⟩
  · intro N v hv
    rw [radialNumber_P_Iic]
    exact hv
  · exact fun i v hv => radialNumber_singleton_support x i hv
  · intro i j _ v w hv hw hn hi hj
    rw [radialNumber_singleton] at hi hj
    have hJump := radialJump_number p (v : x.H.E) (w : x.H.E) i j
    rw [hi,hj] at hJump
    exact ⟨hJump, fun S N => hr S N D v w hD hv hw,hBase _ v w hv hw hn⟩

end QG.Scalar.Scattering
