import QG.Scalar.Measurements.Stations.Cells.StationCellLinear
import QG.Scalar.Measurements.Stations.Cells.StationCellWave

/-! Linearity of the scaled recurrence moments in their input profiles. -/

open scoped BigOperators

namespace QG.Scalar.Measurements.Stations.StationCellWave

set_option autoImplicit false

private theorem load_linear_at {ι : Type} [Fintype ι]
    (W : StationCellWave) (a : ι → ℝ) (f : ι → ℝ → ℝ) (j k : ℕ) (x : ℝ)
    (hJ : ∀ (m : Fin (j + 1)) p,
      W.jet (fun z => ∑ i, a i * f i z) m.val p x = ∑ i, a i * W.jet (f i) m.val p x) :
    W.load (fun z => ∑ i, a i * f i z) j k x = ∑ i, a i * W.load (f i) j k x := by
  have hProd (m : Fin (j + 1)) :
      stationCellProduct (W.potential (j - m.val) false x) (W.potential (j - m.val) true x)
        (fun p => W.jet (fun z => ∑ i, a i * f i z) m.val p x) k =
      ∑ i, a i * stationCellProduct
        (W.potential (j - m.val) false x) (W.potential (j - m.val) true x)
        (fun p => W.jet (f i) m.val p x) k := by
    have hShift :
        (if k = 0 then 0 else W.jet (fun z => ∑ i, a i * f i z) m.val (k - 1) x) =
        ∑ i, a i * (if k = 0 then 0 else W.jet (f i) m.val (k - 1) x) := by
      by_cases hk : k = 0 <;> simp [hk, hJ m]
    simp only [stationCellProduct]
    rw [hShift, hJ m k]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [load, source, hProd, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => by ring

/-- Linearity of the load moments under differentiability of the input jets and continuity
of the individual loads on the closed cell. -/
theorem moment_linear {ι : Type} [Fintype ι]
    (W : StationCellWave) (a : ι → ℝ) (f : ι → ℝ → ℝ) (j k : ℕ)
    (hD : ∀ l, l < j → ∀ k x, x ∈ Set.Icc (-(1/2:ℝ)) (1/2) →
      DifferentiableAt ℝ (W.jet (fun z => ∑ i, a i * f i z) l k) x)
    (hD' : ∀ i l, l < j → ∀ k x, x ∈ Set.Icc (-(1/2:ℝ)) (1/2) →
      DifferentiableAt ℝ (W.jet (f i) l k) x)
    (hC : ∀ i l, l ≤ j → ∀ k, ContinuousOn (W.load (f i) l k) (Set.Icc (-(1/2:ℝ)) (1/2))) :
    W.moment (fun z => ∑ i, a i * f i z) j k = ∑ i, a i * W.moment (f i) j k := by
  let F := fun z => ∑ i, a i * f i z
  have hJet : ∀ l ≤ j, ∀ p x, x ∈ Set.Icc (-(1/2:ℝ)) (1/2) →
      W.jet F l p x = ∑ i, a i * W.jet (f i) l p x := by
    intro l
    induction l using Nat.strong_induction_on with
    | h l ih =>
      intro hl p x hx
      cases l with
      | zero =>
        by_cases hp : p = 0 <;> simp [jet_zero, hp, F]
      | succ l =>
        have hPrev : l < j := Nat.lt_of_succ_le hl
        have hDeriv := stationCellLinear_deriv a hx
          (hD l hPrev p x hx) (fun i => hD' i l hPrev p x hx)
          (ih l (Nat.lt_succ_self l) hPrev.le p)
        have hIntegral := stationCellLinear_integral a hx (fun i => hC i l hPrev.le p)
          (fun z hz => W.load_linear_at a f l p z
            (fun m q => ih m.val m.isLt (m.isLt.le.trans hl) q z hz))
        change W.jet (fun z => ∑ i, a i * f i z) (l + 1) p x =
          ∑ i, a i * W.jet (f i) (l + 1) p x
        simp only [jet_succ, hDeriv, hIntegral]
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
  exact stationCellLinear_integral a (Set.right_mem_Icc.mpr (by norm_num))
    (fun i => hC i j le_rfl k) (fun z hz => W.load_linear_at a f j k z
      (fun m p => hJet m.val (Nat.le_of_lt_succ m.isLt) p z hz))

end QG.Scalar.Measurements.Stations.StationCellWave
