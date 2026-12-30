import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxReducedCoefficients

/-! The pointwise real symmetric time block and its near-flat bounds. -/

noncomputable section
open QG.ScalarModel Matrix Filter
open scoped Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- The time and physical spatial rates of a single field component. -/
abbrev WaveRates := ℝ × (Axis → ℝ)

/-- The time matrix retained when the velocity equation is divided by
the inverse metric's time coefficient. -/
def reducedTimePair (B : Tensor) (u v : WaveRates) : ℝ :=
  -B 0 0 * u.1 * v.1 + ∑ a, ∑ b, B a.succ b.succ * u.2 a * v.2 b

/-- The principal matrix in the modulated spatial direction `a`. -/
def reducedSpaceAction (z : ReducedComponent → ℝ) (a : Axis) (v : WaveRates) : WaveRates :=
  (∑ b, reducedPrincipal z a b * Fin.cases v.1 v.2 b, fun b => if b = a then v.1 else 0)

theorem reducedTimePair_spaceAction (z : ReducedComponent → ℝ)
    (hB : (reducedInverse z).IsSymm) (ht : reducedInverse z 0 0 ≠ 0)
    (a : Axis) (u v : WaveRates) :
    reducedTimePair (reducedInverse z) u (reducedSpaceAction z a v) =
      (reducedInverse z a.succ 0 + reducedInverse z 0 a.succ) * (u.1 * v.1) +
        ∑ b : Axis, reducedInverse z a.succ b.succ * (u.1 * v.2 b + u.2 b * v.1) := by
  let B := reducedInverse z
  have htime (r y : ℝ) : -B 0 0 * u.1 * (-r / B 0 0 * y) = r * (u.1 * y) := by
    field_simp [show B 0 0 ≠ 0 from ht]
  have hspatial (b : Axis) :
      (∑ i : Axis, B b.succ i.succ * u.2 b * (if i = a then v.1 else 0)) =
        B a.succ b.succ * u.2 b * v.1 := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [show B b.succ a.succ = B a.succ b.succ from hB.apply _ _]
  unfold reducedTimePair reducedSpaceAction
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ, mul_add, Finset.mul_sum]
  change (-B 0 0 * u.1 * (-(B a.succ 0 + B 0 a.succ) / B 0 0 * v.1) +
    ∑ b : Axis, -B 0 0 * u.1 * (-B a.succ b.succ / B 0 0 * v.2 b)) +
    ∑ b : Axis, ∑ i : Axis, B b.succ i.succ * u.2 b * (if i = a then v.1 else 0) = _
  simp_rw [hspatial, htime]
  simp only [Finset.sum_add_distrib, mul_assoc, B]
  ring

/-- The time matrix symmetrizes every physical derivative, and therefore
also the lifted angular derivative with its real carrier factor. -/
theorem reducedTimePair_space_symm (z : ReducedComponent → ℝ)
    (hB : (reducedInverse z).IsSymm) (ht : reducedInverse z 0 0 ≠ 0)
    (a : Axis) (u v : WaveRates) :
    reducedTimePair (reducedInverse z) u (reducedSpaceAction z a v) =
      reducedTimePair (reducedInverse z) v (reducedSpaceAction z a u) := by
  rw [reducedTimePair_spaceAction z hB ht, reducedTimePair_spaceAction z hB ht]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun b _ => by ring

/-- The reference squared Euclidean energy on the velocity and gradient. -/
def waveRatesSq (u : WaveRates) : ℝ := u.1 ^ 2 + ∑ a, u.2 a ^ 2

private theorem reducedSpatialPair_bounds (B : Tensor)
    (hB : ∀ a b : Axis, |B a.succ b.succ - (if a = b then 1 else 0)| ≤ 1 / 6)
    (v : Axis → ℝ) :
    (1 / 2 : ℝ) * (∑ a, v a ^ 2) ≤ (∑ a : Axis, ∑ b : Axis, B a.succ b.succ * v a * v b) ∧
      (∑ a : Axis, ∑ b : Axis, B a.succ b.succ * v a * v b) ≤
        (3 / 2 : ℝ) * (∑ a, v a ^ 2) := by
  let δ (a b : Axis) : ℝ := if a = b then 1 else 0
  let E (a b : Axis) := (B a.succ b.succ - δ a b) * v a * v b
  let M (a b : Axis) := (1 / 6 : ℝ) * ((v a ^ 2 + v b ^ 2) / 2)
  have hE (a b : Axis) : |E a b| ≤ M a b := by
    have hv : |v a| * |v b| ≤ (v a ^ 2 + v b ^ 2) / 2 := by
      nlinarith [sq_nonneg (|v a| - |v b|), sq_abs (v a), sq_abs (v b)]
    simp only [E, abs_mul, mul_assoc]
    exact mul_le_mul (hB a b) hv (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
  have hlo (a b : Axis) : -M a b ≤ E a b := by linarith [neg_abs_le (E a b), hE a b]
  have hhi (a b : Axis) : E a b ≤ M a b := (le_abs_self _).trans (hE a b)
  have hlo' : -(∑ a, ∑ b, M a b) ≤ ∑ a, ∑ b, E a b := by
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hlo a b
  have hhi' : (∑ a, ∑ b, E a b) ≤ ∑ a, ∑ b, M a b :=
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hhi a b
  have hM : (∑ a, ∑ b, M a b) = (1 / 2 : ℝ) * ∑ a, v a ^ 2 := by
    unfold M
    simp only [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [Nat.cast_ofNat]
    ring
  have hδ (a : Axis) : (∑ b, δ a b * v a * v b) = v a ^ 2 := by
    simp [δ, ite_mul, Finset.sum_ite_eq, pow_two]
  have hdecompose : (∑ a : Axis, ∑ b : Axis, B a.succ b.succ * v a * v b) =
      (∑ a, v a ^ 2) + ∑ a, ∑ b, E a b := by
    rw [← Finset.sum_congr rfl (fun a (_ : a ∈ Finset.univ) => hδ a)]
    simp only [← Finset.sum_add_distrib, E]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [hM] at hlo' hhi'
  rw [hdecompose]
  constructor <;> linarith

theorem reducedTimePair_bounds (B : Tensor) (h₀ : |B 0 0 + 1| ≤ 1 / 2)
    (hB : ∀ a b : Axis, |B a.succ b.succ - (if a = b then 1 else 0)| ≤ 1 / 6)
    (u : WaveRates) :
    (1 / 2 : ℝ) * waveRatesSq u ≤ reducedTimePair B u u ∧
      reducedTimePair B u u ≤ (3 / 2 : ℝ) * waveRatesSq u := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp h₀
  obtain ⟨h₃, h₄⟩ := reducedSpatialPair_bounds B hB u.2
  have hl := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ -B 0 0 by linarith) (sq_nonneg u.1)
  have hu := mul_le_mul_of_nonneg_right (show -B 0 0 ≤ (3 / 2 : ℝ) by linarith) (sq_nonneg u.1)
  unfold waveRatesSq reducedTimePair
  simp only [pow_two] at *
  constructor <;> nlinarith only [hl, hu, h₃, h₄]

/-- Uniform pointwise comparison with the flat time matrix in one
neighborhood of the flat configuration, independent of carrier and cutoff. -/
theorem eventually_reducedTimePair_bounds :
    ∀ᶠ z in 𝓝 (0 : ReducedComponent → ℝ), ∀ u : WaveRates,
      (1 / 2 : ℝ) * waveRatesSq u ≤ reducedTimePair (reducedInverse z) u u ∧
        reducedTimePair (reducedInverse z) u u ≤ (3 / 2 : ℝ) * waveRatesSq u := by
  have he₀ : ∀ᶠ z in 𝓝 (0 : ReducedComponent → ℝ), |reducedInverse z 0 0 + 1| ≤ 1 / 2 := by
    have hc : ContinuousAt (fun z => |reducedInverse z 0 0 + 1|) 0 :=
      ((analyticAt_reducedInverse 0 0).continuousAt.add continuousAt_const).abs
    have hv : |reducedInverse 0 0 0 + 1| < 1 / 2 := by rw [reducedInverse_zero]; norm_num
    exact (hc.eventually (gt_mem_nhds hv)).mono fun _ h => h.le
  have he (a b : Axis) : ∀ᶠ z in 𝓝 (0 : ReducedComponent → ℝ),
      |reducedInverse z a.succ b.succ - (if a = b then 1 else 0)| ≤ 1 / 6 := by
    have hc : ContinuousAt (fun z => |reducedInverse z a.succ b.succ - (if a = b then 1 else 0)|) 0 :=
      ((analyticAt_reducedInverse a.succ b.succ).continuousAt.sub continuousAt_const).abs
    have hv : |reducedInverse 0 a.succ b.succ - (if a = b then 1 else 0)| < 1 / 6 := by
      rw [reducedInverse_zero]
      by_cases h : a = b <;> simp [h]
    exact (hc.eventually (gt_mem_nhds hv)).mono fun _ h => h.le
  filter_upwards [he₀, eventually_all.mpr (fun a => eventually_all.mpr (he a))] with z h₀ h
  exact reducedTimePair_bounds _ h₀ h

end QG.Scalar.Geometry.AuxiliaryPrice
