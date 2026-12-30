import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicCutoffOscillation
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicEnergyPartition
import QG.Spectral.Powers

/-! Recover the shifted energy form from the homogeneous cut forms. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Recognition Fields QG.Spectral
open private wickVertexDyadic_bounded_finsetSum
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicEnergyPartition
open private boundedSmul from QG.Spectral.Continuous

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The binomial form at twice the order pays exactly the squared
shifted power norm at the original order. -/
theorem broad_binomial {H : Hilbert} {E : Spectrum H} (hE : E.nonnegative)
    {v w y z : H.E} {n M : ℝ} (hn : 0 ≤ n) (hv : E.P (Iic n) v = v) {p : ℕ}
    (hy : Graph (E.power p) v y) (hz : Graph (E.power ((p : ℝ) + p)) v z)
    (h : ∀ q : ℝ, 0 ≤ q → q ≤ (p : ℝ) → ∀ d : ℝ, 0 < d →
      let G := E.bounded (wickVertexDyadic_homogeneousCut q d)
      |(⟪G v, G w⟫_ℂ).im| ≤ M * ‖G v‖ ^ 2) :
    |(⟪z, w⟫_ℂ).im| ≤ M * ‖y‖ ^ 2 := by
  let m := p + p
  let I := Finset.range (m + 1)
  let q (k : ℕ) := (k : ℝ) / 2
  let d (k : ℕ) := (1 + n) ^ (q k)
  let f (k : ℕ) := wickVertexDyadic_homogeneousCut (q k) (d k)
  let a (k : ℕ) : ℝ := Nat.choose m k
  let G (k : ℕ) := E.bounded (f k)
  let b (k : ℕ) : ℝ → ℂ := (a k : ℂ) • (f k * f k)
  have hq (k : ℕ) : 0 ≤ q k := by dsimp [q]; positivity
  have hd (k : ℕ) : 0 < d k := Real.rpow_pos_of_pos (by positivity) _
  have hf (k : ℕ) : IsBoundedBorel (f k) := by
    simpa only [max_eq_right (hd k).le] using
      wickVertexDyadic_homogeneousCut_borel (hq k) (d k)
  have hb (k : ℕ) : IsBoundedBorel (b k) := bbSmul _ (bbMul (hf k) (hf k))
  have hSupport : ∀ᵐ e ∂E.law v, e ∈ Iic n := by
    rw [← hv, projLaw E measurableSet_Iic]
    exact ae_restrict_mem measurableSet_Iic
  have hSquare {e : ℝ} (he : 0 ≤ e) (he' : e ≤ n) (k : ℕ) :
      (f k * f k) e = ((e ^ k : ℝ) : ℂ) := by
    have hCut : e ^ (q k) ≤ d k :=
      Real.rpow_le_rpow he (he'.trans (le_add_of_nonneg_left zero_le_one)) (hq k)
    simp only [Pi.mul_apply, f, wickVertexDyadic_homogeneousCut, abs_of_nonneg he,
      min_eq_left hCut, ← Complex.ofReal_mul]
    rw [← Real.rpow_add_of_nonneg he (hq k) (hq k),
      show q k + q k = (k : ℝ) by dsimp [q]; ring, Real.rpow_natCast]
  have hSymbol : powerSymbol ((p : ℝ) + p) =ᵐ[E.law v] ∑ k ∈ I, b k := by
    filter_upwards [positiveAE hE v, hSupport] with e he hlo
    calc
      _ = (((e + 1) ^ m : ℝ) : ℂ) := by
        rw [powerSymbol, ← Nat.cast_add, Real.rpow_natCast, add_comm]
      _ = _ := by
        simp only [Finset.sum_apply, b, Pi.smul_apply, smul_eq_mul, hSquare he hlo,
          ← Complex.ofReal_mul, ← Complex.ofReal_sum]
        congr 1
        rw [add_pow]
        exact Finset.sum_congr rfl fun k _ => by rw [one_pow, mul_one, mul_comm]
  have hSelf (k : ℕ) : (G k).adjoint = G k :=
    (boundedAdj E (hf k)).trans (congrArg E.bounded (by
      funext e
      exact Complex.conj_ofReal _))
  have hRead (x : H.E) : ⟪z, x⟫_ℂ = ∑ k ∈ I, (a k : ℂ) * ⟪G k v, G k x⟫_ℂ := by
    obtain ⟨hBorel, hSum⟩ := wickVertexDyadic_bounded_finsetSum E I b hb
    have hGraph := (graphCongr E (powerMeas _) hBorel.1 hSymbol).mp hz
    rw [graphUnique hGraph (graphBounded E hBorel v), hSum v, sum_inner]
    apply Finset.sum_congr rfl
    intro k _
    have hPair : ⟪E.bounded (f k * f k) v, x⟫_ℂ = ⟪G k v, G k x⟫_ℂ := by
      rw [show E.bounded (f k * f k) v = (G k).adjoint (G k v) by
        rw [hSelf k]; exact (boundedMul E (hf k) (hf k) v).symm,
        ContinuousLinearMap.adjoint_inner_left]
    rw [show b k = (a k : ℂ) • (f k * f k) from rfl, boundedSmul E _ (bbMul (hf k) (hf k)),
      inner_smul_left, Complex.conj_ofReal, hPair]
  have hReal : (⟪z, v⟫_ℂ).re = ‖y‖ ^ 2 := by
    have hyz := (powerProduct hE hy (p : ℝ) z).mpr hz
    rw [symmetricPair (symmetricOfSelfAdjoint (powerSelfAdjoint E p)) hyz hy]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) y
  have hNorm : (∑ k ∈ I, a k * ‖G k v‖ ^ 2) = ‖y‖ ^ 2 := by
    have hRe := congrArg Complex.re (hRead v)
    rw [hReal] at hRe
    have hSq (u : H.E) : (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) u
    simpa only [Complex.re_sum, Complex.re_ofReal_mul, hSq] using hRe.symm
  rw [hRead w, Complex.im_sum]
  simp only [Complex.im_ofReal_mul]
  calc
    _ ≤ ∑ k ∈ I, |a k * (⟪G k v, G k w⟫_ℂ).im| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ I, a k * (M * ‖G k v‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' : k ≤ p + p := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hkR : (k : ℝ) ≤ (p : ℝ) + p := by exact_mod_cast hk'
      have hqUpper : q k ≤ p := by dsimp [q]; linarith
      have hNonneg : 0 ≤ a k := Nat.cast_nonneg _
      rw [abs_mul, abs_of_nonneg hNonneg]
      exact mul_le_mul_of_nonneg_left (h (q k) (hq k) hqUpper (d k) (hd k)) hNonneg
    _ = M * (∑ k ∈ I, a k * ‖G k v‖ ^ 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    _ = _ := by rw [hNorm]

end QG.Scalar.Dynamics.Radiation
