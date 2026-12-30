import QG.Canonical.Evolution
import QG.Geometry.Hamiltonian.FreeNorm
import QG.Scalar.Geometry.Flow.CutLimit
import QG.Scalar.Geometry.Flow.LabelHessianEnergy
import QG.Scalar.Geometry.Dirichlet.SolvedCurve
import QG.Scalar.Geometry.Flow.WordNorm

/-! Linear upper and lower bounds on a short signed segment of a nonzero label ray. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Canonical.BH.RegularFlow
open QG.Scalar.Geometry (coordinates_norm_le_xNorm coordinates_smul energyData_smul
  lower_X xNorm_le_coordinates xNorm_nonneg xNorm_smul)
open QG.Scalar.Geometry.Dirichlet (freeEnergy_eq_normAmp_sq
  solves_coordinates_hasDerivAt vectorField_X0 vectorField_amplitude_bound xNorm_zero_eq_normAmp)

set_option autoImplicit false

/-- Each nonzero ray has a common neighbourhood of positive strength and
duration on which the whole signed segment stays smooth, has order-two
size at most linear in the strength, and retains a linear norm floor. -/
theorem newton_short_ray {c : Constants} {C : Chart c}
    (e : Canonical.Evolution C) {z : Label} (hz : z ≠ 0) :
    ∃ K > (0 : ℝ), ∃ b > (0 : ℝ),
      ∀ᶠ y : ℝ × ℝ in (𝓝[>] 0) ×ˢ (𝓝[>] 0),
        ∀ s ∈ Set.Icc (-y.2) y.2,
          let u := e.flow (energyData c (y.1 • z)) s
          SmoothEnergy u ∧ xNorm 2 u ≤ K * y.1 ∧ b * y.1 ≤ normAmp u := by
  let w := energyData c z
  have hw : SmoothEnergy w := Canonical.CarrierLabels.smoothLabels c z
  let N := ‖coordinates 0 w‖
  have hN : 0 < N := by
    apply norm_pos_iff.mpr
    intro hZero
    have hBound := xNorm_le_coordinates (hw 0)
    rw [xNorm_zero_eq_normAmp, hZero, norm_zero, mul_zero] at hBound
    have hAmpZero : normAmp w = 0 := le_antisymm hBound (Real.sqrt_nonneg _)
    apply hz
    apply (QG.Geometry.freeEnergy_eq_zero_iff z).mp
    rw [freeEnergy_eq_normAmp_sq c]
    change normAmp w ^ 2 = 0
    simp [hAmpZero]
  let D := xNorm 6 w + 1
  have hD : 0 < D := add_pos_of_nonneg_of_pos (xNorm_nonneg 6 w) zero_lt_one
  have hB : 0 < e.bound := zero_lt_one.trans_le e.positive.2.2.2.1
  let K := e.bound * D
  have hK : 0 < K := mul_pos hB hD
  let M := e.bound * K
  have hM : 0 < M := mul_pos hB hK
  let b := N / 2
  have hb : 0 < b := half_pos hN
  have hPos : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  have hStrength : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ D * a < min e.small e.time := by
    have hCont : ContinuousAt (fun a : ℝ => D * a) 0 :=
      (continuous_const.mul continuous_id).continuousAt
    exact hPos.and (hCont.continuousWithinAt.eventually_lt_const (by
      simpa only [mul_zero] using lt_min e.positive.2.1 e.positive.2.2.1))
  have hTime : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < min 1 (b / M) :=
    hPos.and ((gt_mem_nhds (lt_min zero_lt_one (div_pos hb hM))).filter_mono nhdsWithin_le_nhds)
  refine ⟨K, hK, b, hb, ?_⟩
  filter_upwards [hStrength.prod_mk hTime] with y hy
  obtain ⟨⟨ha, hSize⟩, ht, hTimeSize⟩ := hy
  let δ := D * y.1
  have hδ : δ ∈ Ioc 0 e.small :=
    ⟨mul_pos hD ha, hSize.le.trans (min_le_left _ _)⟩
  let v := energyData c (y.1 • z)
  have hv : SmoothEnergy v := Canonical.CarrierLabels.smoothLabels c (y.1 • z)
  have hvSize : xNorm 6 v ≤ δ := by
    change xNorm 6 (energyData c (y.1 • z)) ≤ D * y.1
    rw [energyData_smul, xNorm_smul y.1 (hw 6), abs_of_pos ha, mul_comm D y.1]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ha.le
  let u := e.flow v
  have hFlow := e.evolution v δ hv hvSize hδ
  have hHorizon : y.2 ≤ e.time / δ := by
    apply (le_div_iff₀ hδ.1).mpr
    calc
      y.2 * δ ≤ 1 * δ :=
        mul_le_mul_of_nonneg_right (hTimeSize.le.trans (min_le_left _ _)) hδ.1.le
      _ ≤ e.time := by simpa only [one_mul] using hSize.le.trans (min_le_right _ _)
  let I := Icc (-y.2) y.2
  have hDate (s : ℝ) (hs : s ∈ I) : |s| ≤ e.time / δ := (abs_le.mpr hs).trans hHorizon
  have hSolved (s : ℝ) (hs : s ∈ I) := hFlow.1.2 s (abs_le.mp (hDate s hs))
  have hUpper (s : ℝ) (hs : s ∈ I) : xNorm 2 (u s) ≤ K * y.1 := by
    refine (lower_X (show 2 ≤ (6 : ℕ) by decide) ((hSolved s hs).2.1 6)).2.trans ?_
    simpa only [K, δ, mul_assoc] using (hFlow.2.2 s (hDate s hs)).1
  have hDeriv (s : ℝ) (hs : s ∈ I) :
      HasDerivWithinAt (fun t => coordinates 0 (u t))
        (coordinates 0 (vectorField (e.grad (u s)))) I s :=
    (solves_coordinates_hasDerivAt hFlow.1 0 s (abs_le.mp (hDate s hs))).hasDerivWithinAt
  have hRate (s : ℝ) (hs : s ∈ I) :
      ‖coordinates 0 (vectorField (e.grad (u s)))‖ ≤ M * y.1 := by
    have h := e.analytic (u s) (hSolved s hs).1
    calc
      _ ≤ xNorm 0 (vectorField (e.grad (u s))) :=
        coordinates_norm_le_xNorm (vectorField_X0 h.1)
      _ ≤ xNorm 2 (e.grad (u s)) := by
        rw [xNorm_zero_eq_normAmp]
        exact (vectorField_amplitude_bound h.1).2
      _ ≤ e.bound * xNorm 2 (u s) :=
        (le_add_of_nonneg_left (abs_nonneg _)).trans h.2.1
      _ ≤ M * y.1 := by
        change _ ≤ (e.bound * K) * y.1
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hUpper s hs) hB.le
  have hZero : (0 : ℝ) ∈ I := ⟨neg_nonpos.mpr ht.le, ht.le⟩
  have hStart : ‖coordinates 0 (u 0)‖ = y.1 * N := by
    rw [Canonical.SmallBranch.coordinates_congr ((hSolved 0 hZero).2.1 0) (hv 0) hFlow.1.1]
    change ‖coordinates 0 (energyData c (y.1 • z))‖ = _
    rw [energyData_smul, coordinates_smul y.1 (hw 0), norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  intro s hs
  refine ⟨(hSolved s hs).2.1, hUpper s hs, ?_⟩
  have hDiff : ‖coordinates 0 (u s) - coordinates 0 (u 0)‖ ≤ M * y.1 * |s| := by
    simpa only [Real.norm_eq_abs, sub_zero] using
      (convex_Icc (-y.2) y.2).norm_image_sub_le_of_norm_hasDerivWithin_le hDeriv hRate hZero hs
  have hChange : M * y.1 * |s| ≤ b * y.1 := by
    have hsM : |s| * M ≤ b :=
      (le_div_iff₀ hM).mp ((abs_le.mpr hs).trans (hTimeSize.le.trans (min_le_right _ _)))
    calc
      _ = (|s| * M) * y.1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsM ha.le
  have hReverse := norm_sub_norm_le (coordinates 0 (u 0)) (coordinates 0 (u s))
  rw [norm_sub_rev, hStart] at hReverse
  have hFloor : b * y.1 ≤ ‖coordinates 0 (u s)‖ := by
    have hInit : y.1 * N = 2 * (b * y.1) := by dsimp only [b]; ring
    linarith only [hReverse, hDiff.trans hChange, hInit]
  exact hFloor.trans (by
    rw [← xNorm_zero_eq_normAmp]
    exact coordinates_norm_le_xNorm ((hSolved s hs).2.1 0))

end QG.Scalar.Laboratory
