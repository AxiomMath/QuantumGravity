import QG.Scalar.Measurements.Stations.Writing.StationWeylCost
import QG.Scalar.Measurements.Stations.Writing.StationMoveSplit
import QG.Scalar.Fields.Operators.Continuity

/-! Finite square sums of the paired Weyl differences and of their limits on laboratory slices. -/

noncomputable section

open Filter QG.ScalarModel QG.Boson QG.Recognition QG.Witness
open scoped Classical Topology InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open private splitSlice_hasSum from QG.Scalar.Measurements.Stations.Writing.StationMoveSplit

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {H K Y : Hilbert} {S : Sectors H} {J : Split H K Y}
  {A : Op Y} {C : ℝ}

/-- The derivative at zero of this paired difference is the normalized
annihilation column. Both differences use the same real step. -/
def stationCountQuotient (S : Sectors H) (J : Split H K Y) (f : Amp) (v : Y.E) (t : ℝ) :=
  t⁻¹ • ((-1/2:ℂ) • ((stationWeyl S J (t • f) v - v) +
    Complex.I • (stationWeyl S J (t • (Complex.I • f)) v - v)))

theorem StationWeylCost.row (h : StationWeylCost S J A C)
    {ι : Type} [Fintype ι] (f : ι → Amp) (v : Y.E) {t : ℝ} (ht : t ≠ 0)
    (hf : StationWeylTest (fun i => t • f i) |t|) :
    (∑ i, ‖stationCountQuotient S J (f i) (A v) t - A (stationCountQuotient S J (f i) v t)‖^2)
      ≤ (C*‖v‖)^2 := by
  let d (g : Amp) := stationWeyl S J g (A v) - A (stationWeyl S J g v)
  let x (i : ι) := d (t • f i)
  let y (i : ι) := Complex.I • d (t • (Complex.I • f i))
  have hy : (∑ i, ‖y i‖^2) ≤ (C * |t| * ‖v‖)^2 := by
    simp only [y,norm_smul,Complex.norm_I,one_mul,smul_comm t Complex.I]
    exact h.2 _ hf.vertical v
  have hb := mul_nonneg (mul_nonneg h.1 (abs_nonneg t)) (norm_nonneg v)
  have hSum := stationSumSquareAdd x y hb hb (h.2 _ hf v) hy
  have he (i : ι) : stationCountQuotient S J (f i) (A v) t -
      A (stationCountQuotient S J (f i) v t) =
      t⁻¹ • ((-1/2:ℂ) • (x i + y i)) := by
    simp only [stationCountQuotient,x,y,d,← Complex.coe_smul,map_smul,map_add,map_sub]
    module
  simp only [he,norm_smul,norm_inv,Real.norm_eq_abs,norm_div,norm_neg,
    norm_one,Complex.norm_two,mul_pow]
  rw [← Finset.mul_sum,← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSum (sq_nonneg _))
    (sq_nonneg _)).trans_eq ?_
  field_simp [abs_pos.mpr ht]
  ring

/-- The finite rectangle is taken before the strong derivative limit.
This avoids a summability hypothesis on the reached vector. -/
theorem stationCountRectangleLimit (J : Split H K Y) {ι κ : Type}
    (E : HilbertBasis κ ℂ K.E) (q : ι → ℝ → Y.E) (a : ι → κ → H.E)
    (ha : ∀ i j, Tendsto (fun t => (pairWith J (E j)).adjoint (q i t))
      (𝓝[≠] 0) (𝓝 (a i j)))
    (hq : ∀ s : Finset ι, ∀ t : ℝ, t ≠ 0 → (∑ i : ↥s, ‖q i.val t‖^2) ≤ C^2)
    (s : Finset ι) (u : Finset κ) :
    (∑ i ∈ s, ∑ j ∈ u, ‖a i j‖^2) ≤ C^2 := by
  apply le_of_tendsto (tendsto_finsetSum s fun i _ =>
    tendsto_finsetSum u fun j _ => (ha i j).norm.pow 2)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h := hq s t ht
  rw [Finset.sum_coe_sort s (fun i => ‖q i t‖^2)] at h
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) h
  have hsum := splitSlice_hasSum J E (q i t)
  exact (hsum.summable.sum_le_tsum u (fun _ _ => sq_nonneg _)).trans_eq hsum.tsum_eq

end QG.Scalar.Measurements.Stations
