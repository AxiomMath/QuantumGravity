import QG.Canonical.Scattering
import QG.Scalar.Scattering.Radial.RadialTimedActiveEntry

/-! Pointwise scalar and hard tensor support under the canonical radial transform. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel hiding transform
open Canonical.LogMass

def FastTensorTriple (δ : ℝ) (v : Sector 3) : Prop :=
  ∀ k i, v k i ≠ 0 → (∀ a, i a ≠ sc) ∧
    ∀ a, δ ≤ -minkowski (total k) (nullVec (k a)) / invariantMass (total k)^2

private theorem fastComponentTransport_species (B : Four → Four) (p : Space3) (a b : Component) :
    componentTransport B p a b ≠ 0 → (a = sc ↔ b = sc) := by
  rcases a with ⟨i, j⟩ | ⟨⟩ <;> rcases b with ⟨k, l⟩ | ⟨⟩ <;>
    simp [componentTransport, sc]

private theorem fastTransport_zero {n : ℕ} (B : Four → Four) (p : Shell n)
    (allowed : Spins n → Prop)
    (hSpecies : ∀ {j i}, (∀ l, j l = sc ↔ i l = sc) → allowed j → allowed i)
    (v : Spins n → ℂ) (hv : ∀ j, ¬allowed j → v j = 0) {i : Spins n} (hi : ¬allowed i) :
    transport B p v i = 0 := by
  unfold transport
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : ∀ l, j l = sc ↔ i l = sc
  · rw [hv j (fun ha => hi (hSpecies hj ha)), mul_zero]
  · obtain ⟨l, hl⟩ := not_forall.mp hj
    have hz : componentTransport B (p l) (j l) (i l) = 0 := by
      by_contra hne
      exact hl (fastComponentTransport_species B (p l) (j l) (i l) hne)
    rw [Finset.prod_eq_zero (Finset.mem_univ l) hz, zero_mul]

private theorem fastTransform_zero {n : ℕ} (ϑ : Cutoff) (w : Option ℝ) {u : Sector n}
    (allowed : Shell n → Spins n → Prop)
    (hSpecies : ∀ p {j i}, (∀ l, j l = sc ↔ i l = sc) → allowed p j → allowed p i)
    (hShell : ∀ p, massShell p → ∀ y j,
      allowed (shellAt (restShape p) (massAt ϑ y) (momentumAt ϑ (total p).2 y)) j → allowed p j)
    (hu : ∀ p i, ¬allowed p i → u p i = 0) (p : Shell n) (i : Spins n) (hi : ¬allowed p i) :
    transform ϑ w u p i = 0 := by
  by_cases hp : 2 ≤ n ∧ massShell p
  · have hIntegrand (j : Spins n) (hj : ¬allowed p j) (y : ℝ) :
        radialIntegrand ϑ w u p j y = 0 := by
      let P := momentumAt ϑ (total p).2 y
      let q := shellAt (restShape p) (massAt ϑ y) P
      have hTransport : transport (rest P) q (u q) j = 0 :=
        fastTransport_zero (rest P) q (allowed p) (hSpecies p) (u q)
          (fun l hl => hu q l (fun ha => hl (hShell p hp.2 y l ha))) hj
      change (kernel ϑ w (logCoordinate ϑ (total p)) y : ℂ) *
        ((halfDensity n (massAt ϑ y) P.1 : ℂ) * transport (rest P) q (u q) j) = 0
      rw [hTransport, mul_zero, mul_zero]
    have hTruncated (ε : ℝ) : truncated ϑ w ε u p i = 0 := by
      simp only [truncated, ite_eq_left hp]
      rw [fastTransport_zero (boostTo (total p)) (restShape p) (allowed p) (hSpecies p)
        _ (fun j hj => by simp only [hIntegrand j hj, integral_zero]) hi, zero_div]
    simp only [transform, ite_eq_left hp, hTruncated]
    exact tendsto_const_nhds.limUnder_eq
  · simp only [transform, ite_eq_right hp]

private theorem fastRestShape_energy {n : ℕ} (p : Shell n) (hP : total p ∈ futureCone)
    (a : Fin n) :
    -minkowski (total p) (nullVec (p a)) / invariantMass (total p)^2 = ‖restShape p a‖ := by
  have hNorm := congrArg Prod.fst (nullVec_restShape p hP a)
  change ‖restShape p a‖ =
    (invariantMass (total p))⁻¹ * (rest (total p) (nullVec (p a))).1 at hNorm
  have hMetric := (Boson.inverseBoost (pairBoost (total p) hP)).metric (total p) (nullVec (p a))
  change minkowski (rest (total p) (total p)) (rest (total p) (nullVec (p a))) =
    minkowski (total p) (nullVec (p a)) at hMetric
  rw [rest_totalMomentum _ hP] at hMetric
  rw [hNorm, ← hMetric]
  simp only [minkowski, inner_zero_left, add_zero, neg_mul, neg_neg]
  field_simp [(invariantMass_pos_of_future _ hP).ne']

private theorem fastShellAt_energy (ϑ : Cutoff) {n : ℕ} (p : Shell n) (hp : massShell p)
    (y : ℝ) (a : Fin n) :
    let q := shellAt (restShape p) (massAt ϑ y) (momentumAt ϑ (total p).2 y)
    show Prop from -minkowski (total q) (nullVec (q a)) / invariantMass (total q)^2 =
      -minkowski (total p) (nullVec (p a)) / invariantMass (total p)^2 := by
  intro q
  have hP := future_total_of_massShell hp
  have hq := total_restShape p hP
  have hPy := momentumAt_future ϑ (total p).2 y
  have hTotal : total q ∈ futureCone := by
    dsimp only [q]
    rw [total_shellAt_momentumAt ϑ _ hq]
    exact hPy
  have hShape : restShape q = restShape p := by
    simpa only [invariantMass_momentumAt] using
      restShape_shellAt (restShape p) hq (momentumAt ϑ (total p).2 y) hPy
  rw [fastRestShape_energy q hTotal a, fastRestShape_energy p hP a, hShape]

theorem fastScalar_transform (ϑ : Cutoff) (w : Option ℝ) {u : Sector 2}
    (hu : QG.Canonical.ScalarPair u) : QG.Canonical.ScalarPair (transform ϑ w u) := by
  refine fastTransform_zero ϑ w (fun _ i => allScalar i) ?_ (fun _ _ _ _ h => h) hu
  exact fun _ _ _ hSpecies hj a => (hSpecies a).mp (hj a)

theorem fastTensor_transform (ϑ : Cutoff) (w : Option ℝ) {δ : ℝ} {v : Sector 3}
    (hv : FastTensorTriple δ v) : FastTensorTriple δ (transform ϑ w v) := by
  let allowed (k : Shell 3) (i : Spins 3) := (∀ a, i a ≠ sc) ∧
    ∀ a, δ ≤ -minkowski (total k) (nullVec (k a)) / invariantMass (total k)^2
  have hZero := fastTransform_zero ϑ w allowed
    (fun _ _ _ hSpecies h => ⟨fun a ha => h.1 a ((hSpecies a).mpr ha), h.2⟩)
    (fun p hp y _ h => ⟨h.1, fun a => by simpa only [fastShellAt_energy ϑ p hp y a] using h.2 a⟩)
    (fun p i h => by
      by_contra hne
      exact h (hv p i hne))
  intro k i hne
  by_contra h
  exact hne (hZero k i h)

theorem fastScalar_labTimed (t : ℝ) {u : Sector 2} (hu : QG.Canonical.ScalarPair u) :
    QG.Canonical.ScalarPair (labTimedSector t u) := by
  intro k i hi
  simp only [labTimedSector, hu k i hi, mul_zero]

theorem fastTensor_labTimed (t : ℝ) {δ : ℝ} {v : Sector 3} (hv : FastTensorTriple δ v) :
    FastTensorTriple δ (labTimedSector t v) :=
  fun k i hne => hv k i (fun hz => hne (by simp only [labTimedSector, hz, mul_zero]))

theorem fastScalar_residual (ϑ : Cutoff) (w : Option ℝ) (t : ℝ) (z : ℂ) {u : Sector 2}
    (hu : QG.Canonical.ScalarPair u) :
    QG.Canonical.ScalarPair (timedActiveRadialResidual ϑ w t z u) := by
  intro k i hi
  have hLab := fastScalar_labTimed t hu
  simp only [timedActiveRadialResidual, Pi.sub_apply, Pi.smul_apply,
    fastScalar_transform ϑ w hLab k i hi, hLab k i hi, smul_zero, sub_zero]

theorem fastTensor_residual (ϑ : Cutoff) (w : Option ℝ) (t : ℝ) (z : ℂ) {δ : ℝ} {v : Sector 3}
    (hv : FastTensorTriple δ v) :
    FastTensorTriple δ (timedActiveRadialResidual ϑ w t z v) := by
  intro k i hne
  have hLab := fastTensor_labTimed t hv
  by_cases hz : transform ϑ w (labTimedSector t v) k i = 0
  · exact hLab k i (fun h => hne (by simp only [timedActiveRadialResidual,
      Pi.sub_apply, Pi.smul_apply, hz, h, smul_zero, sub_zero]))
  · exact fastTensor_transform ϑ w hLab k i hz

end QG.Scalar.Scattering
