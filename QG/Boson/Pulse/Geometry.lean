import QG.Boson.Pulse.Algebra
import QG.Boson.Dyadic

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Boson.Pulse
open ScalarModel

private def transverseA (k : Space3) : Axis → ℝ := ![-k 1, k 0, 0]
private def transverseB (k : Space3) : Axis → ℝ := ![-k 2, 0, k 0]

private def lengthSq (a : Axis → ℝ) : ℝ := ∑ i, a i ^ 2

/-- A real, even transverse-traceless polynomial on momentum space. -/
def polarization (k : Space3) (i j : Axis) : ℝ :=
  lengthSq (transverseB k) * transverseA k i * transverseA k j -
    lengthSq (transverseA k) * transverseB k i * transverseB k j

theorem polarization_symm (k : Space3) (i j : Axis) :
    polarization k i j = polarization k j i := by
  unfold polarization
  ring

theorem polarization_trace (k : Space3) : ∑ i, polarization k i i = 0 := by
  simp [polarization, lengthSq, transverseA, transverseB, Fin.sum_univ_three]
  ring

theorem polarization_transverse (k : Space3) (j : Axis) :
    ∑ i, k i * polarization k i j = 0 := by
  simp [polarization, transverseA, transverseB, Fin.sum_univ_three]
  ring

theorem polarization_neg (k : Space3) (i j : Axis) :
    polarization (-k) i j = polarization k i j := by
  have ha : transverseA (-k) = -transverseA k := by
    funext i
    fin_cases i <;> simp [transverseA]
  have hb : transverseB (-k) = -transverseB k := by
    funext i
    fin_cases i <;> simp [transverseB]
  simp [polarization, ha, hb, lengthSq]

theorem continuous_polarization (i j : Axis) :
    Continuous (fun k => polarization k i j) := by
  have h (a : Axis) : Continuous (fun k : Space3 => k a) :=
    PiLp.continuous_apply 2 _ a
  have hA (j : Axis) : Continuous (fun k => transverseA k j) := by
    fin_cases j
    · exact (h 1).neg
    · exact h 0
    · exact continuous_const
  have hB (j : Axis) : Continuous (fun k => transverseB k j) := by
    fin_cases j
    · exact (h 2).neg
    · exact continuous_const
    · exact h 0
  have hQ (v : Space3 → Axis → ℝ) (hv : ∀ j, Continuous (fun k => v k j)) :
      Continuous (fun k => lengthSq (v k)) :=
    continuous_finsetSum _ fun j _ => (hv j).pow 2
  exact (((hQ transverseB hB).mul (hA i)).mul (hA j)).sub
    (((hQ transverseA hA).mul (hB i)).mul (hB j))

theorem continuous_coord (i : Axis) : Continuous (fun k : Space3 => k i) :=
  PiLp.continuous_apply 2 _ i

def center (r : ℝ) (i : Axis) : Space3 := r • axis i

theorem center_apply (r : ℝ) (i j : Axis) :
    center r i j = if j = i then r else 0 := by
  simp [center, PiLp.smul_apply, axis, mul_ite]

theorem axis_norm (i : Axis) : ‖axis i‖ = 1 := by
  simp [axis]

theorem center_norm {r : ℝ} (hr : 0 ≤ r) (i : Axis) : ‖center r i‖ = r := by
  simp [center, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, axis_norm]

private theorem center_pairing (r : ℝ) :
    tensorPairing polarization (center r 0) (center r 1) (center r 1) = r ^ 6 := by
  simp [tensorPairing, polarization, lengthSq, transverseA, transverseB, center_apply,
    Fin.sum_univ_three]
  ring

private theorem pairing_neg_left (x y : Space3) :
    tensorPairing polarization (-x) y y = tensorPairing polarization x y y := by
  simp [tensorPairing, polarization_neg]

private theorem pairing_neg_right (x y : Space3) :
    tensorPairing polarization x (-y) (-y) = tensorPairing polarization x y y := by
  simp [tensorPairing]

private theorem continuous_pairing_sq :
    Continuous (fun p : Space3 × Space3 => tensorPairing polarization p.1 p.2 p.2) := by
  unfold tensorPairing
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((continuous_polarization i j).comp continuous_fst).mul
      (((continuous_coord i).comp continuous_snd).mul ((continuous_coord j).comp continuous_snd))

theorem dist_neg_swap (x y : Space3) : dist (-x) y = dist x (-y) := by
  simpa only [neg_neg] using (dist_neg_neg (-x) y).symm

theorem positive_polarization_near {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x y : Space3,
      (dist x (center r 0) < ε ∨ dist x (-center r 0) < ε) →
      (dist y (center r 1) < ε ∨ dist y (-center r 1) < ε) →
      0 < tensorPairing polarization x y y := by
  have h : ∀ᶠ p : Space3 × Space3 in 𝓝 (center r 0, center r 1),
      0 < tensorPairing polarization p.1 p.2 p.2 :=
    continuousAt_const.eventually_lt continuous_pairing_sq.continuousAt (by
      rw [center_pairing]; positivity)
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨ε, hε, fun x y hx hy => ?_⟩
  have hxy (a b : Space3) (ha : dist a (center r 0) < ε) (hb : dist b (center r 1) < ε) :
      0 < tensorPairing polarization a b b :=
    @he (a, b) (by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨ha, hb⟩)
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact hxy x y hx hy
  · simpa only [pairing_neg_right] using hxy x (-y) hx (by rwa [dist_neg_swap])
  · simpa only [pairing_neg_left] using hxy (-x) y (by rwa [dist_neg_swap]) hy
  · simpa only [pairing_neg_left, pairing_neg_right] using
      hxy (-x) (-y) (by rwa [dist_neg_swap]) (by rwa [dist_neg_swap])

theorem pairing_symmetric (x y z : Space3) :
    tensorPairing polarization x y z = tensorPairing polarization x z y := by
  unfold tensorPairing
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [polarization_symm x j i, mul_comm (y j) (z i)]

theorem pairing_transverse (x y : Space3) :
    tensorPairing polarization x y x = 0 := by
  unfold tensorPairing
  have h (i : Axis) : ∑ j, polarization x i j * (y i * x j) =
      y i * (∑ j, x j * polarization x j i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [polarization_symm x i j]
    ring
  simp_rw [h, polarization_transverse, mul_zero, Finset.sum_const_zero]

theorem pairing_closed (x y : Space3) :
    tensorPairing polarization x y (-x - y) = -tensorPairing polarization x y y := by
  have h : tensorPairing polarization x y (-x - y) =
      -tensorPairing polarization x y x - tensorPairing polarization x y y := by
    unfold tensorPairing
    simp only [PiLp.sub_apply, PiLp.neg_apply, mul_sub, mul_neg, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib]
  rw [h, pairing_transverse, neg_zero, zero_sub]

def pulseRadius (cut : ShearCut) : ℝ := ((2 : ℝ) ^ cut.first)⁻¹ / 4

theorem pulseRadius_pos (cut : ShearCut) : 0 < pulseRadius cut := by
  unfold pulseRadius
  positivity

def pulseCenter (cut : ShearCut) : Space3 × Space3 :=
  (center (pulseRadius cut) 0, center (pulseRadius cut) 1)

def radialSize (p : Space3 × Space3) : ℝ := Real.sqrt (∑ j, ‖triple p j‖ ^ 2)

private theorem center_third_sq {r : ℝ} :
    ‖-center r 0 - center r 1‖ ^ 2 = 2 * r ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, PiLp.neg_apply, center_apply,
    Fin.sum_univ_three]
  norm_num
  ring

private theorem radialSize_center (cut : ShearCut) :
    radialSize (pulseCenter cut) = 2 * pulseRadius cut := by
  let r := pulseRadius cut
  have hr := (pulseRadius_pos cut).le
  simp only [radialSize, Fin.sum_univ_three, triple_zero, triple_one, triple_two, pulseCenter,
    center_norm hr, center_third_sq]
  rw [show r ^ 2 + r ^ 2 + 2 * r ^ 2 = (2 * r) ^ 2 by ring, Real.sqrt_sq (by positivity)]

theorem plateau_near (cut : ShearCut) (hn : 300 ≤ cut.first) :
    ∀ᶠ p in 𝓝 (pulseCenter cut), cut.weight (triple p) = 1 ∧ ∀ j, triple p j ≠ 0 := by
  let r := pulseRadius cut
  have hr : 0 < r := pulseRadius_pos cut
  have hcoord (j : Fin 3) : Continuous (fun p : Space3 × Space3 => triple p j) := by
    fin_cases j
    · exact continuous_fst
    · exact continuous_snd
    · exact continuous_fst.neg.sub continuous_snd
  have hR : Continuous radialSize :=
    Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => (hcoord i).norm.pow 2)
  have hpos : ∀ᶠ p in 𝓝 (pulseCenter cut), 0 < radialSize p :=
    continuousAt_const.eventually_lt hR.continuousAt (by rw [radialSize_center]; positivity)
  have hscale : (2 : ℝ) ^ cut.first * radialSize (pulseCenter cut) < 1 := by
    rw [radialSize_center, pulseRadius]
    have htwo : (2 : ℝ) ^ cut.first ≠ 0 := by positivity
    field_simp
    linarith
  have hsmall : ∀ᶠ p in 𝓝 (pulseCenter cut), (2 : ℝ) ^ cut.first * radialSize p < 1 :=
    (continuous_const.mul hR).continuousAt.eventually_lt continuousAt_const hscale
  have hcentral (j : Fin 3) :
      radialSize (pulseCenter cut) < 3 * ‖triple (pulseCenter cut) j‖ := by
    rw [radialSize_center]
    fin_cases j
    · change 2 * r < 3 * ‖center r 0‖
      rw [center_norm hr.le]
      linarith
    · change 2 * r < 3 * ‖center r 1‖
      rw [center_norm hr.le]
      linarith
    · change 2 * r < 3 * ‖-center r 0 - center r 1‖
      have hnorm := norm_nonneg (-center r 0 - center r 1)
      have hs : r ≤ ‖-center r 0 - center r 1‖ := by
        apply (sq_le_sq₀ hr.le hnorm).mp
        rw [center_third_sq]
        nlinarith [sq_nonneg r]
      linarith
  have hcomp : ∀ᶠ p in 𝓝 (pulseCenter cut), ∀ j,
      radialSize p < 3 * ‖triple p j‖ :=
    Filter.eventually_all.mpr fun j =>
      hR.continuousAt.eventually_lt ((continuous_const.mul (hcoord j).norm).continuousAt) (hcentral j)
  filter_upwards [hpos, hsmall, hcomp] with p hp hs hc
  refine ⟨weight_plateau cut (triple p) hn hp hs.le (fun j => (hc j).le), fun j hz => ?_⟩
  have hj := hc j
  rw [hz, norm_zero, mul_zero] at hj
  exact hp.not_gt hj

end QG.Boson.Pulse
