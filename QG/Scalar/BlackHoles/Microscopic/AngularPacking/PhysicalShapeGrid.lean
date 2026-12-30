import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalShapeDilation

/-! Four-radius lattice spacing for the finite physical shape packets. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel.BH (r)
open QG.ScalarModel.BH.IdleLaw (Shape41)
open scoped Classical

namespace QG.Scalar.Microscopic.PhysicalShapeGrid

/-- A finite family of centres, with one radius for every label, in the
sup metric of the physical shape coordinates. -/
structure Grid (U : Set Shape41) (ρ : ℝ) (ι : Type*) where
  center : ι → Shape41
  radius_pos : 0 < ρ
  inside : ∀ i, Metric.closedBall (center i) ρ ⊆ U
  separated : Pairwise (fun i j => 4 * ρ ≤ dist (center i) (center j))

namespace Grid

variable {U : Set Shape41} {ρ : ℝ} {ι : Type*} (G : Grid U ρ ι)

/-- The closed balls themselves are disjoint. -/
theorem disjoint_closedBalls : Pairwise (fun i j =>
    Disjoint (Metric.closedBall (G.center i) ρ) (Metric.closedBall (G.center j) ρ)) := by
  intro i j hij
  refine disjoint_left.mpr fun y hi hj => ?_
  have hs := G.separated hij
  have ht := dist_triangle_left (G.center i) (G.center j) y
  have hi' := Metric.mem_closedBall.mp hi
  have hj' := Metric.mem_closedBall.mp hj
  linarith [G.radius_pos]

/-- Use the fixed normalized profile at each prescribed centre. -/
def digit (i : ι) : PackedShapeDigits.Packet ℂ (Metric.closedBall (G.center i) ρ) :=
  PackedShapeDigits.ofReal (PhysicalShapeDilation.packet (G.center i) ρ G.radius_pos)

theorem digit_support (i : ι) : tsupport (G.digit i).wave ⊆ U :=
  (G.digit i).supported.trans (G.inside i)

theorem digit_disjoint : Pairwise (fun i j => Disjoint (tsupport (G.digit i).wave)
    (tsupport (G.digit j).wave)) :=
  fun _ _ h => (G.disjoint_closedBalls h).mono (G.digit _).supported (G.digit _).supported

/-- The literal `Packed.boxes` field for the dependent bin and digit indices.
Each witness is the grid centre of the same, smaller common-radius ball. -/
theorem boxes {s : QG.ScalarModel.BH.IdleLaw.Setting} {bins : ℕ} {size : Fin bins → ℕ}
    (G : Grid U ρ (Σ j, Fin (size j))) (hρ : ρ < r s.1 ^ (-1 / 2 : ℝ)) :
    let digit := fun j l => (G.digit ⟨j, l⟩).wave
    ∀ j l, (∀ n : ℕ, ContDiff ℝ n (digit j l)) ∧
      (∫ y, ‖digit j l y‖ ^ 2) = 1 ∧
      (∃ y, tsupport (digit j l) ⊆ Metric.ball y (r s.1 ^ (-1 / 2 : ℝ))) ∧
      ∀ k m, (Sigma.mk j l : Σ j, Fin (size j)) ≠ ⟨k, m⟩ →
        Disjoint (tsupport (digit j l)) (tsupport (digit k m)) := by
  dsimp only
  intro j l
  exact ⟨(G.digit ⟨j, l⟩).smooth, (G.digit ⟨j, l⟩).unit,
    ⟨G.center ⟨j, l⟩, (G.digit ⟨j, l⟩).supported.trans (Metric.closedBall_subset_ball hρ)⟩,
    fun k m h => G.digit_disjoint h⟩

end Grid

private def latticeCenter {n : ℕ} (x : Shape41) (ρ : ℝ) (v : Fin 41 → Fin n) : Shape41 :=
  fun q => x q + 4 * ρ * (v q).val

private theorem one_le_abs_nat_sub {a b : ℕ} (h : a ≠ b) : 1 ≤ |(a : ℝ) - (b : ℝ)| := by
  obtain hab | hba := lt_or_gt_of_ne h
  · have hh : (a : ℝ) + 1 ≤ b := by exact_mod_cast (Nat.succ_le_of_lt hab)
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hh : (b : ℝ) + 1 ≤ a := by exact_mod_cast (Nat.succ_le_of_lt hba)
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- A box with `n` indices in each coordinate has `n ^ 41` possible
packet centres. The supplied interior ball contains their closed supports. -/
def of_card_le {ι : Type*} [Fintype ι] {U : Set Shape41} {ρ ε : ℝ} {n : ℕ}
    (x : Shape41) (hρ : 0 < ρ) (hU : Metric.ball x ε ⊆ U)
    (hroom : 4 * ρ * n + ρ < ε) (hcard : Fintype.card ι ≤ n ^ 41) : Grid U ρ ι := by
  have hc : Fintype.card ι ≤ Fintype.card (Fin 41 → Fin n) := by simpa using hcard
  let e : ι ↪ (Fin 41 → Fin n) := (Fintype.equivFin ι).toEmbedding.trans
    ((Fin.castLEEmb hc).trans (Fintype.equivFin _).symm.toEmbedding)
  let center (i : ι) := latticeCenter x ρ (e i)
  refine ⟨center, hρ, ?_, ?_⟩
  · intro i y hy
    have hcx : dist (center i) x ≤ 4 * ρ * n := by
      apply (dist_pi_le_iff (by positivity)).mpr
      intro q
      have hq : (((e i q).val : ℕ) : ℝ) ≤ n := by exact_mod_cast (e i q).isLt.le
      change dist (x q + 4 * ρ * (e i q).val) (x q) ≤ _
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hq (by positivity)
    apply hU
    have ht := (dist_triangle y (center i) x).trans
      (add_le_add (Metric.mem_closedBall.mp hy) hcx)
    exact Metric.mem_ball.mpr (ht.trans_lt (by linarith))
  · intro i j hij
    obtain ⟨q, hq⟩ := Function.ne_iff.mp (e.injective.ne hij)
    have hval : (e i q).val ≠ (e j q).val := fun he => hq (Fin.ext he)
    refine le_trans ?_ (dist_le_pi_dist (center i) (center j) q)
    change 4 * ρ ≤ dist (x q + 4 * ρ * (e i q).val) (x q + 4 * ρ * (e j q).val)
    rw [Real.dist_eq, add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 4 * ρ)]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (one_le_abs_nat_sub hval) (by positivity : 0 ≤ 4 * ρ)

/-- Number of mesh locations per coordinate. -/
def sideCount (j : ℕ) : ℕ := ⌊r j ^ (1 / 2 : ℝ)⌋₊

private theorem dyad_pos (j : ℕ) : 0 < r j := by unfold r; positivity

/-- The full lattice can hold the required number of labels uniformly on
late dyads. The lower bound on its cardinality has exponent `41 / 2`. -/
theorem eventually_card_le (C : ℝ) :
    ∀ᶠ j : ℕ in atTop, C * r j ^ (21 / 2 : ℝ) ≤ (sideCount j : ℝ) ^ 41 := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [hr.eventually_ge_atTop (max 4 ((2 : ℝ) ^ 41 * C))] with j hj
  have hR : 0 < r j := dyad_pos j
  have h4 : (4 : ℝ) ≤ r j := (le_max_left _ _).trans hj
  have hR1 : 1 ≤ r j := (by norm_num : (1 : ℝ) ≤ 4).trans h4
  have htwo : (2 : ℝ) ≤ r j ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    have hsqrt : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact hsqrt.ge.trans (Real.sqrt_le_sqrt h4)
  have hside : r j ^ (1 / 2 : ℝ) / 2 ≤ (sideCount j : ℝ) := by
    have h := Nat.lt_floor_add_one (r j ^ (1 / 2 : ℝ))
    change r j ^ (1 / 2 : ℝ) < (sideCount j : ℝ) + 1 at h
    linarith
  have hR10 : (2 : ℝ) ^ 41 * C ≤ r j ^ (10 : ℝ) :=
    ((le_max_right _ _).trans hj).trans (by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num : (1 : ℝ) ≤ 10))
  have hC : C ≤ r j ^ (10 : ℝ) / (2 : ℝ) ^ 41 := by
    apply (le_div_iff₀ (by positivity)).mpr
    simpa only [mul_comm] using hR10
  calc
    _ ≤ (r j ^ (10 : ℝ) / (2 : ℝ) ^ 41) * r j ^ (21 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right hC (by positivity)
    _ = (r j ^ (1 / 2 : ℝ) / 2) ^ 41 := by
      rw [div_mul_eq_mul_div, ← Real.rpow_add hR, div_pow, ← Real.rpow_mul_natCast hR.le]
      norm_num
    _ ≤ (sideCount j : ℝ) ^ 41 := pow_le_pow_left₀ (by positivity) hside _

/-- Fix the radius prefactor using one interior ball of the patch.
For every fixed label-count constant, all sufficiently late dyads then
have a grid at that common radius for every admissible finite label type. -/
theorem eventually_exists {U : Set Shape41} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ δ₀ ∈ Ioo (0 : ℝ) 1, ∀ C : ℝ, ∀ᶠ j : ℕ in atTop,
      ∀ (ι : Type*) [Fintype ι], (Fintype.card ι : ℝ) ≤ C * r j ^ (21 / 2 : ℝ) →
        Nonempty (Grid U (δ₀ * r j ^ (-1 / 2 : ℝ)) ι) := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  let δ₀ := min (ε / 10) (1 / 2)
  have hδ : 0 < δ₀ := lt_min (by positivity) (by norm_num)
  refine ⟨δ₀, ⟨hδ, (min_le_right _ _).trans_lt (by norm_num)⟩, ?_⟩
  intro C
  filter_upwards [eventually_card_le C] with j hj ι hι hcard
  let ρ := δ₀ * r j ^ (-1 / 2 : ℝ)
  have hR := dyad_pos j
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hab : r j ^ (-1 / 2 : ℝ) * r j ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hR]
    norm_num
  have hside : (sideCount j : ℝ) ≤ r j ^ (1 / 2 : ℝ) := Nat.floor_le (by positivity)
  have hfit : 4 * ρ * (sideCount j : ℝ) ≤ 4 * δ₀ := by
    calc
      _ ≤ 4 * ρ * r j ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hside (by positivity)
      _ = _ := by rw [show 4 * ρ * r j ^ (1 / 2 : ℝ) = 4 * δ₀ *
        (r j ^ (-1 / 2 : ℝ) * r j ^ (1 / 2 : ℝ)) by dsimp [ρ]; ring, hab, mul_one]
  have hR1 : 1 ≤ r j := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hρle : ρ ≤ δ₀ := mul_le_of_le_one_right hδ.le
    (Real.rpow_le_one_of_one_le_of_nonpos hR1 (by norm_num))
  have hroom : 4 * ρ * (sideCount j : ℝ) + ρ < ε := by
    linarith [min_le_left (ε / 10) (1 / 2 : ℝ)]
  have hnat : Fintype.card ι ≤ sideCount j ^ 41 := by exact_mod_cast hcard.trans hj
  exact ⟨of_card_le x hρ hball hroom hnat⟩

/-- Compare the common radius with the open radius in `Packed.boxes`. -/
theorem radius_lt {δ₀ : ℝ} (hδ : δ₀ < 1) (j : ℕ) :
    δ₀ * r j ^ (-1 / 2 : ℝ) < r j ^ (-1 / 2 : ℝ) := by
  simpa only [one_mul] using mul_lt_mul_of_pos_right hδ (Real.rpow_pos_of_pos (dyad_pos j) _)

end QG.Scalar.Microscopic.PhysicalShapeGrid
