import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledRadiusPrice

/-! The implicit derivative price on the installed regular-solve tube. -/

noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Canonical.BH.FractionSymbol
open QG.Scalar.Geometry NativeAperture NativeRadialRatio OuterSixSphereDifferential

/-- The literal greatest root has the implicit derivative profile with
transverse floor one half on an open installed coefficient chart. The
joint derivatives being priced are those of the areal-radius equation. -/
theorem regularHeatScheduled_radius_price {s : Schedule} {j : ℕ} (S : Stage s j)
    {U : Set (Coeff S)} {O : Set (Coeff S × ℝ)} (hU : IsOpen U) (hO : IsOpen O) (k : ℕ)
    (hValid : S.valid) (hTube : ∀ p ∈ U, amplitude S p ∈ S.tube)
    (hM : ContinuousOn (adm S) U)
    (hGraph : MapsTo (fun p => (p, radius S p)) U O)
    (hF : ContDiffOn ℝ (k + 1 : ℕ) (equation (conformalTrace S)) O)
    {C : ℝ} (hC : 0 ≤ C)
    (hFPrice : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ p ∈ U,
      ‖iteratedFDeriv ℝ i (equation (conformalTrace S)) (p, radius S p)‖ ≤ C) :
    ContDiffOn ℝ (k + 1 : ℕ) (radius S) U ∧
      ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ p ∈ U,
        ‖iteratedFDeriv ℝ i (radius S) p‖ ≤ regularHeatScheduledImplicitBase (1 / 2) C (k + 1) ^ i := by
  obtain ⟨_, δ, hδ, _, _, hLaw⟩ := hValid
  have hSolve (p : Coeff S) (hp : p ∈ U) :
      regularSolve (datum S p) (S.solve (datum S p)) (conformalTrace S p) ∧ 0 < adm S p := by
    have hpLaw := hLaw (amplitude S p) (hTube p hp)
    exact ⟨hpLaw.2.2.2.2.1, hδ.trans_le hpLaw.2.2.2.2.2.1⟩
  have hFAt (p : Coeff S) (hp : p ∈ U) :
      ContDiffAt ℝ (k + 1 : ℕ) (equation (conformalTrace S)) (p, radius S p) :=
    (hF _ (hGraph hp)).contDiffAt (hO.mem_nhds (hGraph hp))
  have hρ : ContDiffOn ℝ (k + 1 : ℕ) (radius S) U := by
    intro p hp
    have hGerm : ∀ᶠ q in 𝓝 p, ∃ z a, regularSolve z a (conformalTrace S q) ∧
        0 < mass (conformalTrace S q) := by
      filter_upwards [hU.mem_nhds hp] with q hq
      exact ⟨datum S q, S.solve (datum S q), hSolve q hq⟩
    have h := root_contDiffAt_and_norm_fderiv (k := k) hGerm
      ((hM p hp).continuousAt (hU.mem_nhds hp))
      (by simpa only [Nat.cast_succ, NativeRadialRatio.radius] using hFAt p hp)
    change ContDiffWithinAt ℝ (↑(k + 1 : ℕ)) (root (conformalTrace S)) U p
    rw [Nat.cast_succ]
    exact h.1.contDiffWithinAt
  have hRoot (p : Coeff S) (hp : p ∈ U) :=
    regularSolve_outerSixSphere (hSolve p hp).1 (hSolve p hp).2
  have hEquation (p : Coeff S) (hp : p ∈ U) :
      equation (conformalTrace S) (p, radius S p) = 0 :=
    sub_eq_zero.mpr (hRoot p hp).1.1.2
  have hFloor (p : Coeff S) (hp : p ∈ U) :
      (1 / 2 : ℝ) ≤ fderiv ℝ (equation (conformalTrace S)) (p, radius S p) (0, 1) := by
    have hn : (↑(k + 1 : ℕ) : ℕ∞ω) ≠ 0 := by positivity
    have hDeriv := (((hFAt p hp).differentiableAt hn).hasFDerivAt.comp (radius S p)
      (hasFDerivAt_prodMk_right p (radius S p))).hasDerivAt.deriv
    change deriv (fun r => areaRadius (conformalTrace S p) r - 6 * mass (conformalTrace S p))
      (radius S p) = fderiv ℝ (equation (conformalTrace S)) (p, radius S p) (0, 1) at hDeriv
    rw [deriv_sub_const] at hDeriv
    exact hDeriv ▸ (hRoot p hp).2
  exact ⟨hρ, regularHeatScheduled_implicit_profile hU hO hF hρ hGraph hEquation
    (by norm_num) hC hFloor hFPrice⟩

end QG.Scalar.Fields
