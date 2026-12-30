import QG.Scalar.Fields.Peierls.WaitLegendreCarrier

/-! Exact stabilization of the Hamiltonian gauge pairing on a compact causal slice. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel QG.Geometry QG.Geometry.Hamiltonian QG.Scalar.Geometry
open private compactGaugeDirection_eq_of_ball from QG.Scalar.Fields.Peierls.PeierlsGaugePairing

/-- On the uncorrected causal difference a single sufficiently large
cutoff gives the uncut integrand pointwise. Compact constraint
orthogonality therefore suffices here, without a dual norm estimate. -/
theorem wait_causalDifferenceLegendre_gaugePair {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {d : History} {i : ℕ}
    (hd : Canonical.Regular e d) (hi : i < d.length)
    {J r a : Source}
    (hr : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J r true)
    (ha : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J a false)
    (hrCarry : WaitSpatialCarrier d i r) (haCarry : WaitSpatialCarrier d i a)
    {t : ℝ} (ht : t ∈ interior d i)
    {z : Fields} {p : Potentials} {m : Function3} {Y : Vector3} :
    let U (y : Space3) := boundaryLegendreDirection c (Canonical.waitMetric e d i)
      (Canonical.waitScalar e d i) (r - a) (t,y)
    (∀ n, Integrable (fun y => pairing (compactGaugeDirection c z p m Y n y) (U y)) ∧
      fullCanonicalForm (compactGaugeDirection c z p m Y n) U = 0) →
    Integrable (fun y => pairing (generator c z p m Y y) (U y)) ∧
      fullCanonicalForm (generator c z p m Y) U = 0 := by
  intro U hCut
  obtain ⟨_,_,_,_,K,hK,hU⟩ := wait_causalDifferenceLegendre_compact e hd hi hr ha hrCarry haCarry ht
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_ball (0 : Space3)).mp hK.isBounded
  obtain ⟨n,hn⟩ := (sobolevRadius_tendsto.eventually_ge_atTop R).exists
  have he (y : Space3) : pairing (compactGaugeDirection c z p m Y n y) (U y) =
      pairing (generator c z p m Y y) (U y) := by
    by_cases hy : y ∈ K
    · rw [compactGaugeDirection_eq_of_ball (Metric.ball_subset_ball hn (hR hy))]
    · have h₀ : U y = ⟨0,0,0,0⟩ := hU y hy
      simp [h₀,pairing,dot3]
  exact ⟨(hCut n).1.congr (.of_forall he), (integral_congr_ae (.of_forall he)).symm.trans (hCut n).2⟩

end QG.Scalar.Fields
