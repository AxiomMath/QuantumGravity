import QG.Scalar.Scattering.UpperClock.Operators.UpperFrozenJump

/-! Radial entry bounds for the pair kernel and the original mark with its adjoint. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Recognition

open private lifted_signed_split from QG.Scalar.Scattering.Collision.Occupation.PairEnergyCountBound
open private radialMarked_core_bound from QG.Scalar.Scattering.UpperClock.Operators.UpperFrozenSum
open private marked_allowance from QG.Scalar.Scattering.UpperClock.Operators.UpperFrozenJump

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}

private theorem pairRadial_core_split (p : Packets x) (A : CollisionData)
    (v w : collisionCoreSubmodule x) :
    collisionCoreElement p (prescribedBlock A c false) v w =
      collisionCoreElement p (pairOnlyBlock (pairKernel A c false)) v w +
        collisionCoreElement p (originalMarkBlock A c) v w := by
  simp only [collisionCoreElement, liftElement, lifted_signed_split, Finset.sum_add_distrib]

private theorem pairRadial_core_zero {δ : ℝ} {v w : collisionCoreSubmodule x}
    (h : RadialJump p δ v w) (hd : 5 < δ) :
    collisionCoreElement p (prescribedBlock A c false) v w = 0 := by
  unfold collisionCoreElement liftElement
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
    Finset.sum_eq_zero fun n _ => ?_
  generalize a - n = r
  generalize b - n = s
  by_cases hrs : r + s ≤ 5
  · exact h _ r s n (lt_of_le_of_lt (by exact_mod_cast hrs) hd)
  · have h22 : (r, s) ≠ (2, 2) := by rintro he; cases he; omega
    have h23 : (r, s) ≠ (2, 3) := by rintro he; cases he; omega
    have h32 : (r, s) ≠ (3, 2) := by rintro he; cases he; omega
    rw [lifted_signed_split,
      lifted_zero_block p (pairOnlyBlock (pairKernel A c false)) r s n v w (by simp [pairOnlyBlock, h22]),
      lifted_zero_block p (originalMarkBlock A c) r s n v w (by simp [originalMarkBlock, h23, h32]),
      add_zero]

private theorem pairRadialEntries_of_slices (g : GeneratorLaw p A false)
    (F : Spectral x.H ℕ) (K : ℕ) {D B : ℝ} (hB : 0 ≤ B)
    (hcut : ∀ N v, finiteCount x N v → F.P (Iic N) v = v)
    (hs : ∀ i v, boundedEnergy x D v →
      boundedEnergy x D (F.P {i} v) ∧ finiteCount x (i + K) (F.P {i} v))
    (hstep : ∀ i j : ℕ, i ≠ j → ∀ v w : collisionCoreSubmodule x,
      boundedEnergy x D v → boundedEnergy x D w → finiteCount x (i + K) v →
      F.P {i} v = v → F.P {j} w = w →
      RadialJump p |(i : ℝ) - j| v w ∧
        ‖collisionCoreElement p (prescribedBlock A c false) v w‖ ≤
          B * (((i + K : ℕ) : ℝ) + 1) * ‖v‖ * ‖w‖) :
    RadialEntries x F K D (2 * B * Real.exp 5) := by
  refine ⟨hcut, fun i v hv => g.1 ⟨i + K, D, hs i v hv⟩, ?_⟩
  intro i j hij v w hv hw y hy
  let a : collisionCoreSubmodule x := ⟨F.P {i} v, i + K, D, hs i v hv⟩
  let b : collisionCoreSubmodule x := ⟨F.P {j} w, j + K, D, hs j w hw⟩
  have hid (k : ℕ) (z : x.H.E) : F.P {k} (F.P {k} z) = F.P {k} z := by
    change (F.P {k} * F.P {k}) z = _
    rw [← F.inter _ _ (measurableSet_singleton k) (measurableSet_singleton k), inter_self]
  obtain ⟨hJump, hBase⟩ := hstep i j hij a b (hs i v hv).1 (hs j w hw).1 (hs i v hv).2
    (hid i v) (hid j w)
  let N := max (i + K) (j + K)
  have haN := finiteCount_mono (le_max_left (i + K) (j + K)) (hs i v hv).2
  have hbN := finiteCount_mono (le_max_right (i + K) (j + K)) (hs j w hw).2
  change ‖⟪(b : x.H.E), y⟫_ℂ‖ ≤
    2 * B * Real.exp 5 * ((1 + max K i : ℕ) : ℝ) * Real.exp (-|(i : ℝ) - j|) * ‖a‖ * ‖b‖
  rw [g.2.1 N D a b y (hs i v hv).1 (hs j w hw).1 haN hbN hy,
    ← collisionCoreElement_eq p _ a b haN hbN]
  let δ := |(i : ℝ) - j|
  let m := ((1 + max K i : ℕ) : ℝ)
  by_cases hd : δ ≤ 5
  · have hp : 1 ≤ Real.exp 5 * Real.exp (-δ) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    have hc : ((i + K : ℕ) : ℝ) + 1 ≤ 2 * m := by
      dsimp only [m]
      exact_mod_cast (show i + K + 1 ≤ 2 * (1 + max K i) by omega)
    refine hBase.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
      (norm_nonneg _)) (norm_nonneg _))
    calc
      _ ≤ B * (2 * m) * 1 := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hc hB
      _ ≤ B * (2 * m) * (Real.exp 5 * Real.exp (-δ)) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by ring
  · rw [pairRadial_core_zero hJump (lt_of_not_ge hd), norm_zero]
    positivity

/-- The number resolution has the pair radial-entry bound at each fixed energy. -/
theorem pairRadialEntries_number (g : GeneratorLaw p A false) (hA : A.ratio = ratio)
    {D : ℝ} (hD : 0 ≤ D) : ∃ C ≥ (0 : ℝ), RadialEntries x (radialNumber x) 0 D C := by
  obtain ⟨Q, hQ, hpair⟩ := pairOnlyBlock_count_bound p _ (measurable_pairKernel A c false)
    (pairFibreSchurBound_energyNormalized A c false) D
  obtain ⟨L, hL, hmark⟩ := originalMarkBlock_count_bound_quadratic p A hA
  have hm : CollisionLiftBoundAt p (originalMarkBlock A c) D (L * D^2) := by
    simpa only [max_eq_left hD] using hmark D
  have hBase := signed_count_bound_add p A hpair hm
  have hB : 0 ≤ Q + L * D^2 := by positivity
  refine ⟨_, by positivity, pairRadialEntries_of_slices g _ 0 hB ?_ ?_ ?_⟩
  · intro N v hv
    rw [radialNumber_P_Iic]
    exact hv
  · exact fun i _ hv => radialNumber_singleton_support x i hv
  · intro i j _ v w hv hw hn hi hj
    rw [radialNumber_singleton] at hi hj
    have hJump := radialJump_number p (v : x.H.E) (w : x.H.E) i j
    rw [hi, hj] at hJump
    exact ⟨hJump, hBase (i + 0) v w hv hw hn⟩

/-- The frozen-count resolution has one pair radial-entry constant on the upper tail. -/
theorem pairRadialEntries_frozen (g : GeneratorLaw p A false) (hA : A.ratio = ratio) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ u : ℝ in atTop,
      RadialEntries x (upperFrozenSpectral x u) ⌈(1+u)^66⌉₊ (c.mass*u) C := by
  obtain ⟨Q, hQ, hpair⟩ := exists_upperFrozenPair_core_bound p A
  obtain ⟨L, hL, hmark⟩ := exists_originalMark_fixed_spectator_bound p A hA
  let B := Q + 2 * L * c.mass^2
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨2 * B * Real.exp 5, by positivity, ?_⟩
  filter_upwards [hpair, eventually_ge_atTop (1 : ℝ)] with u hpair' hu
  let K := ⌈(1+u)^66⌉₊
  have hD : 0 ≤ c.mass * u := mul_nonneg (planck_pos c).le (zero_le_one.trans hu)
  refine pairRadialEntries_of_slices g _ K hB
    (fun _ _ hv => upperFrozenSpectral_Iic_apply_of_finiteCount u hv)
    (fun i _ hv => ⟨upperFrozenSpectral_boundedEnergy u {i} hv,
      upperFrozenSpectral_singleton_finiteCount hu hv i⟩) ?_
  intro i j hij v w hv hw hn hi hj
  refine ⟨radialJump_frozen p hv hw hi hj hij, ?_⟩
  rw [pairRadial_core_split p A, upperFrozenPair_core p A false hu v w hv hw hi hj hij]
  have hp := hpair' false (i + K) v w hv hw hn
  have ho := radialMarked_core_bound p (originalMarkBlock A c) (symmetric_originalMarkBlock A c)
    (fun r s h23 h32 => by simp [originalMarkBlock, h23, h32]) (B := L * (c.mass * u)^2) (by positivity)
    (fun n a b ha hb => hmark _ (originalMarkBlock_two_three A c) n a b _ hD ha hb)
    (i + K) v w hv hw hn
  have hcost : 2 * (L * (c.mass * u)^2) * Real.sqrt (((i + K : ℕ) : ℝ) + 1) ≤
      2 * L * c.mass^2 * (((i + K : ℕ) : ℝ) + 1) := calc
    _ = (2 * L * c.mass^2) * (u^2 * Real.sqrt (((i + K : ℕ) : ℝ) + 1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (marked_allowance hu i) (by positivity)
  refine (norm_add_le _ _).trans ?_
  dsimp only [B]
  rw [add_mul, add_mul, add_mul]
  exact add_le_add hp (ho.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcost (norm_nonneg _)) (norm_nonneg _)))

end QG.Scalar.Scattering
