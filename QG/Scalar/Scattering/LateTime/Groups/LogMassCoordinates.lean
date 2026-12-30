import QG.Scalar.Scattering.PhaseSpace.PairBoostScreen
import QG.Scalar.Scattering.LateTime.Groups.LogMassMeasure
import QG.Scalar.Scattering.PhaseSpace.PairSpectralMeasure

/-! The inverse coordinates used by the canonical radial integral on every
timelike shell, with no restriction on the number of legs. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

theorem boostTo_mass_rest (P : Four) (hP : ‖P.2‖ < P.1) :
    boostTo P (invariantMass P, 0) = P := by
  have hm := invariantMass_pos_of_future P hP
  change ((P.1 * invariantMass P + ⟪P.2, (0 : Space3)⟫_ℝ) / invariantMass P,
    (0 : Space3) + ((invariantMass P + ⟪P.2, (0 : Space3)⟫_ℝ /
      (P.1 + invariantMass P)) / invariantMass P) • P.2) = P
  simp [hm.ne']

theorem rest_totalMomentum (P : Four) (hP : ‖P.2‖ < P.1) :
    rest P P = (invariantMass P, 0) := by
  conv_lhs => arg 2; rw [← boostTo_mass_rest P hP]
  exact rest_boostTo P hP _

theorem future_total_of_massShell {n : ℕ} {p : Shell n} (hp : massShell p) :
    total p ∈ futureCone := by
  have h := Real.sqrt_pos.mp hp.2
  rw [minkowski, real_inner_self_eq_norm_sq] at h
  have he : 0 ≤ (total p).1 := by
    simp only [total, Prod.fst_sum, nullVec]
    positivity
  exact (sq_lt_sq₀ (norm_nonneg _) he).mp (by nlinarith only [h])

private theorem nullVec_smul_nonneg {s : ℝ} (hs : 0 ≤ s) (v : Space3) :
    nullVec (s • v) = s • nullVec v := by
  exact Prod.ext (by simp [nullVec, norm_smul, Real.norm_of_nonneg hs]) rfl

theorem nullVec_shellAt {n : ℕ} (q : Shell n) {m : ℝ} (hm : 0 ≤ m)
    (P : Four) (hP : ‖P.2‖ < P.1) (i : Fin n) :
    nullVec (shellAt q m P i) = boostTo P (m • nullVec (q i)) := by
  rw [← nullVec_smul_nonneg hm]
  have h := QG.Boson.momentum_null (pairBoost P hP) (m • q i)
  change boostTo P (nullVec (m • q i)) = nullVec (boostTo P (nullVec (m • q i))).2 at h
  rw [h, shellAt, nullVec_smul_nonneg hm]

theorem nullVec_restShape {n : ℕ} (p : Shell n) (hP : total p ∈ futureCone) (i : Fin n) :
    nullVec (restShape p i) =
      (invariantMass (total p))⁻¹ • rest (total p) (nullVec (p i)) := by
  rw [restShape, nullVec_smul_nonneg (inv_nonneg.mpr (invariantMass_pos_of_future _ hP).le)]
  have h := QG.Boson.momentum_null (QG.Boson.inverseBoost (pairBoost (total p) hP)) (p i)
  change rest (total p) (nullVec (p i)) =
    nullVec (rest (total p) (nullVec (p i))).2 at h
  rw [← h]

theorem total_restShape {n : ℕ} (p : Shell n) (hP : total p ∈ futureCone) :
    total (restShape p) = (1, 0) := by
  simp only [total, nullVec_restShape p hP, ← Finset.smul_sum]
  change (invariantMass (total p))⁻¹ •
    (∑ i, (pairBoost _ hP).L.symm (nullVec (p i))) = _
  rw [← map_sum]
  change (invariantMass (total p))⁻¹ • rest (total p) (total p) = _
  rw [rest_totalMomentum _ hP]
  simp [Prod.smul_mk, (invariantMass_pos_of_future _ hP).ne']

theorem total_shellAt {n : ℕ} (q : Shell n) (hq : total q = (1, 0))
    (P : Four) (hP : ‖P.2‖ < P.1) :
    total (shellAt q (invariantMass P) P) = P := by
  have hm := invariantMass_pos_of_future P hP
  simp only [total, nullVec_shellAt q hm.le P hP]
  change (∑ i, (pairBoost P hP).L (invariantMass P • nullVec (q i))) = P
  rw [← map_sum, ← Finset.smul_sum]
  change boostTo P (invariantMass P • total q) = P
  rw [hq]
  change boostTo P (invariantMass P * 1, invariantMass P • (0 : Space3)) = _
  rw [mul_one, smul_zero, boostTo_mass_rest P hP]

theorem shellAt_restShape {n : ℕ} (p : Shell n) (hP : total p ∈ futureCone) :
    shellAt (restShape p) (invariantMass (total p)) (total p) = p := by
  funext i
  rw [shellAt, nullVec_restShape p hP, smul_smul,
    mul_inv_cancel₀ (invariantMass_pos_of_future _ hP).ne', one_smul, boostTo_rest _ hP]
  rfl

theorem restShape_shellAt {n : ℕ} (q : Shell n) (hq : total q = (1, 0))
    (P : Four) (hP : ‖P.2‖ < P.1) :
    restShape (shellAt q (invariantMass P) P) = q := by
  funext i
  rw [restShape, total_shellAt q hq P hP, nullVec_shellAt q
    (invariantMass_pos_of_future P hP).le P hP, rest_boostTo P hP]
  change (invariantMass P)⁻¹ • (invariantMass P • q i) = q i
  exact inv_smul_smul₀ (invariantMass_pos_of_future P hP).ne' _

theorem total_shellAt_momentumAt {n : ℕ} (ϑ : Cutoff) (q : Shell n) (hq : total q = (1, 0))
    (v : Space3) (y : ℝ) :
    total (shellAt q (massAt ϑ y) (momentumAt ϑ v y)) = momentumAt ϑ v y := by
  rw [← invariantMass_momentumAt ϑ v y]
  exact total_shellAt q hq _ (momentumAt_future ϑ v y)

theorem shellAt_logCoordinate_restShape {n : ℕ} (ϑ : Cutoff) (p : Shell n)
    (hP : total p ∈ futureCone) :
    shellAt (restShape p) (massAt ϑ (logCoordinate ϑ (total p)))
      (momentumAt ϑ (total p).2 (logCoordinate ϑ (total p))) = p := by
  have hm := invariantMass_momentumAt ϑ (total p).2 (logCoordinate ϑ (total p))
  rw [momentumAt_logCoordinate ϑ (total p) hP] at hm ⊢
  rw [← hm]
  exact shellAt_restShape p hP

end QG.Scalar.Scattering
