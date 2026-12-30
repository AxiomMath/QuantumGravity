import QG.Canonical.ActiveBands
import QG.Scalar.Scattering.Collision.Angular.AngularDeflectionBound
import QG.Scalar.Scattering.Collision.Angular.Edge
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalPairInvariantAngle
import QG.Scalar.Scattering.Trees.Vertices.TreeScale

/-! Uniform infrared charge convergence and the exact factor in a fixed conversion band. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson Canonical.ActiveBands

open private hStar_pos' from QG.Scalar.Scattering.Collision.Angular.AngularDeflectionBound

/-- The running charge tends to one uniformly at any positive angular separation. -/
theorem fastConversion_uniform (A : CollisionData) {δ : ℝ} (hδ : 0 < δ)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ b : ℝ, δ ≤ 1 - b^2 →
      |pairChargeMultiplier A t b - 1| ≤ ε := by
  have hnear : ∀ᶠ y in 𝓝[>] (0 : ℝ), |A.u y / y - 1| ≤ ε :=
    ((Metric.tendsto_nhds.mp A.positive.2.2.2.2.1) ε hε).mono fun y hy => by
      simpa only [Real.dist_eq] using hy.le
  obtain ⟨Y, hY, hcharge⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hnear
  obtain ⟨W, hW, hwindow⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (edgeQ_uniform A (δ / 4) (div_pos hδ (by norm_num)))
  filter_upwards [Ioc_mem_nhdsGT (half_pos A.small.2.1), Ioc_mem_nhdsGT hW,
    Ioc_mem_nhdsGT (div_pos hY hStar_pos')] with t htEdge htW htCharge b hb
  let r := (1 - b) / 2
  let d := r * (1-r)
  let w := t * Real.sqrt (1-d)
  let v := d / (1-d) ^ (3/2 : ℝ)
  let y := hStar * w
  have hδd : δ / 4 ≤ d := by
    have hd : d = (1 - b^2) / 4 := by dsimp only [d, r]; ring
    rw [hd]
    exact div_le_div_of_nonneg_right hb (by norm_num)
  have hd₀ : 0 < d := (div_pos hδ (by norm_num)).trans_le hδd
  have hd₁ : d ≤ 1 / 4 := by dsimp only [d]; nlinarith [sq_nonneg (r - 1/2)]
  have hbase : 0 < 1 - d := by linarith
  have hv : δ / 4 ≤ v := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hbase _)).mpr
    exact (mul_le_of_le_one_right (div_nonneg hδ.le (by norm_num))
      (Real.rpow_le_one hbase.le (sub_le_self _ hd₀.le) (by norm_num))).trans hδd
  have hw₀ : 0 < w := mul_pos htEdge.1 (Real.sqrt_pos.mpr hbase)
  have hwt : w ≤ t :=
    mul_le_of_le_one_right htEdge.1.le (Real.sqrt_le_one.mpr (sub_le_self _ hd₀.le))
  have hwEdge : w ≤ A.edge := hwt.trans (htEdge.2.trans (half_le_self A.small.2.1.le))
  have hα : A.zeta (w / A.edge) = 1 := by
    have hcut : 2 * (w / A.edge) ≤ 1 := by
      rw [← mul_div_assoc]
      exact (div_le_one A.small.2.1).mpr (by linarith [hwt, htEdge.2])
    rw [CollisionData.zeta, A.step.2.1 _ hcut, sub_zero]
  have hQ : edgeQ A.χ w v = 1 := hwindow ⟨hw₀, hwt.trans htW.2⟩ v hv
  have hy : y ∈ Ioc 0 Y := by
    refine ⟨mul_pos hStar_pos' hw₀, ?_⟩
    exact (mul_comm hStar w).le.trans ((le_div_iff₀ hStar_pos').mp (hwt.trans htCharge.2))
  have he : pairChargeMultiplier A t b = A.u y / y := by
    unfold pairChargeMultiplier
    change A.zeta (w / A.edge) * (if w ≤ A.edge then edgeQ A.χ w v else 0) *
      (A.u y / y) + (1 - A.zeta (w / A.edge)) * _ = _
    simp only [hα, ite_eq_left hwEdge, hQ, one_mul, sub_self, zero_mul, add_zero]
  rw [he]
  exact hcharge hy

/-- For scalar-to-tensor conversion the divided entry is exactly the band
weight times the half tree times the charge multiplier at the dilated mass. -/
theorem fastConversion_factor (c : Constants) (A : CollisionData)
    (d : Data) (j₀ : ℕ) (p q : Shell 2) (hPQ : total p = total q) (hp : massShell p)
    (i j : Spins 2) (hi : allScalar i) (hj : ∀ l, j l ≠ sc) {a : ℝ} (ha : 0 < a) :
    block d A c (2*j₀+1) 2 2 (a • p) (a • q) i j / ((a : ℂ)^2) =
      (d.angular j₀ (pairDistance p q i j) : ℂ) * (treeEntry c p q i j / 2) *
        (pairChargeMultiplier A (a^2 * (c.G * invariantMass (total p)^2 / c.hbar))
          (pairCos p q i j) : ℂ) := by
  have hP : total p ∈ futureCone := ordinary_total_future_of_mass_pos p hp.2
  have hangle : pairCos (a • p) (a • q) i j = pairCos p q i j :=
    pairCos_momentumMap_smul identityBoost ha p q hP hPQ i j
  have hdilate : pairDistance (a • p) (a • q) i j = pairDistance p q i j := by
    unfold pairDistance
    rw [hangle]
  have hns : ¬(allScalar i ∧ allScalar j) := fun h => hj 0 (h.2 0)
  have hnm : ¬mixedPair i := fun h => h.elim (fun hs => hs.2 (hi 1)) (fun hs => hs.1 (hi 0))
  have hkernel :
      pairKernel A c true (a • p) (a • q) i j = (treeEntry c (a • p) (a • q) i j / 2) *
        (pairChargeMultiplier A (c.G * invariantMass (total (a • p))^2 / c.hbar)
          (pairCos (a • p) (a • q) i j) : ℂ) := by
    simp [pairKernel, pairChargeMultiplier, hns, hnm]
  have hmass : c.G * invariantMass (total (a • p))^2 / c.hbar =
      a^2 * (c.G * invariantMass (total p)^2 / c.hbar) := by
    rw [total_smul a ha.le, invariantMass_smul a ha.le]
    ring
  have haC : (a : ℂ)^2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ha.ne')
  simp only [block_original, originalLaw, hdilate, hkernel, hmass, hangle,
    treeEntry_dilate c a ha, Complex.real_smul, Complex.ofReal_pow]
  let w : ℂ := d.angular j₀ (pairDistance p q i j)
  let T := treeEntry c p q i j / 2
  let M : ℂ := pairChargeMultiplier A (a^2 * (c.G * invariantMass (total p)^2 / c.hbar))
    (pairCos p q i j)
  calc
    _ = (a : ℂ)^2 * (w * T * M) / ((a : ℂ)^2) := by dsimp only [w, T, M]; ring
    _ = _ := mul_div_cancel_left₀ _ haC

end QG.Scalar.Scattering
