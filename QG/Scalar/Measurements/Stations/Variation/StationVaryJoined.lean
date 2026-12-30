import QG.Scalar.Measurements.Stations.Variation.StationVaryJoin

/-! Value and derivative variation bounds for finite joins of moving profiles. -/

open MeasureTheory Set
open scoped BigOperators ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationVary_joined {ι : Type} [Fintype ι] (f g : ι → ℝ → ℝ)
    {l r s t q : ι → ℝ} {H K N D : ℝ} (hH : 0 ≤ H) (hN : 0 < N) (hq : ∀ i, 0 ≤ q i)
    (hF : ∀ i, ContDiff ℝ ∞ (f i) ∧ tsupport (f i) ⊆ Ioo (l i) (r i))
    (hG : ∀ i, ContDiff ℝ ∞ (g i) ∧ tsupport (g i) ⊆ Ioo (s i) (t i))
    (hw : ∀ i, r i - l i ≤ H/N ∧ t i - s i ≤ H/N)
    (hP : Pairwise fun i j => Disjoint (Ioo (l i) (r i)) (Ioo (l j) (r j)))
    (hQ : Pairwise fun i j => Disjoint (Ioo (s i) (t i)) (Ioo (s j) (t j)))
    (h : ∀ i x, |f i x - g i x| ≤ K*N*D*Real.sqrt (q i) ∧
        |deriv (f i) x - deriv (g i) x| ≤ K*N^2*D*Real.sqrt (q i)) :
    let F := fun x => (∑ i, f i x) - (∑ i, g i x)
    Integrable (fun x => (F x)^2) ∧
      (∫ x, (F x)^2) ≤ 4*H*K^2*N*D^2 * ∑ i, q i ∧
    Integrable (fun x => (deriv F x)^2) ∧
      (∫ x, (deriv F x)^2) ≤ 4*H*K^2*N^3*D^2 * ∑ i, q i := by
  intro F
  obtain ⟨hValueInt, hValueBound⟩ :=
    stationVary_join f g (div_nonneg hH hN.le) hq
      (fun i => ⟨(hF i).1.continuous, (hF i).2, (hw i).1⟩)
      (fun i => ⟨(hG i).1.continuous, (hG i).2, (hw i).2⟩)
      hP hQ (fun i x => (h i x).1)
  obtain ⟨hDerivInt, hDerivBound⟩ :=
    stationVary_join (fun i => deriv (f i)) (fun i => deriv (g i)) (div_nonneg hH hN.le) hq
      (fun i => ⟨(hF i).1.continuous_deriv (by simp), tsupport_deriv_subset.trans (hF i).2, (hw i).1⟩)
      (fun i => ⟨(hG i).1.continuous_deriv (by simp), tsupport_deriv_subset.trans (hG i).2, (hw i).2⟩)
      hP hQ (fun i x => (h i x).2)
  have hDeriv (x : ℝ) : deriv F x = (∑ i, deriv (f i) x) - (∑ i, deriv (g i) x) := by
    have hf : HasDerivAt (fun y => ∑ i, f i y) (∑ i, deriv (f i) x) x :=
      HasDerivAt.fun_sum fun i _ => ((hF i).1.differentiable (by simp) x).hasDerivAt
    have hg : HasDerivAt (fun y => ∑ i, g i y) (∑ i, deriv (g i) x) x :=
      HasDerivAt.fun_sum fun i _ => ((hG i).1.differentiable (by simp) x).hasDerivAt
    exact (hf.sub hg).deriv
  have hValueScale : 4*(H/N)*(K*N*D)^2 = 4*H*K^2*N*D^2 := by
    field_simp
  have hDerivScale : 4*(H/N)*(K*N^2*D)^2 = 4*H*K^2*N^3*D^2 := by
    field_simp
  refine ⟨hValueInt, ?_, ?_, ?_⟩
  · simpa only [hValueScale] using hValueBound
  · simpa only [hDeriv] using hDerivInt
  · simpa only [hDeriv, hDerivScale] using hDerivBound

end QG.Scalar.Measurements.Stations
