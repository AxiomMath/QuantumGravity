import QG.Scalar.Scattering.PhaseSpace.PairFibreLorentz
import QG.Scalar.Scattering.LateTime.Groups.LogMassReconstruct
import QG.Scalar.Scattering.Radial.OccupationRestMeasure

/-! Positive dilation of an invariant packet in the exact log-mass chart. -/

noncomputable section
open MeasureTheory Set
open scoped Topology Pointwise

namespace QG.Scalar.Scattering
open ScalarModel QG.Canonical.LogMass

open private boostTo_scale_total from QG.Scalar.Scattering.PhaseSpace.PairFibreLorentz
open private boostTo_smul from QG.Scalar.Scattering.PhaseSpace.PairBoostScreen

theorem massAt_add_log (ϑ : Cutoff) {a : ℝ} (ha : 0 < a) (y : ℝ) :
    massAt ϑ (y + Real.log a) = a * massAt ϑ y := by
  rw [massAt, Real.exp_add, Real.exp_log ha, massAt]
  ring

theorem momentumAt_smul_add_log (ϑ : Cutoff) {a : ℝ} (ha : 0 < a) (v : Space3) (y : ℝ) :
    momentumAt ϑ (a • v) (y + Real.log a) = a • momentumAt ϑ v y := by
  apply Prod.ext
  · simp only [momentumAt, Prod.smul_fst, smul_eq_mul, norm_smul, Real.norm_of_nonneg ha.le,
      massAt_add_log ϑ ha, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg a),
      Real.sqrt_sq ha.le]
  · rfl

set_option maxHeartbeats 1200000 in
private theorem shellAt_smul_total (ϑ : Cutoff) {a : ℝ} (ha : 0 < a)
    {n : ℕ} (q : Shell n) (v : Space3) (y : ℝ) :
    shellAt q (massAt ϑ (y + Real.log a)) (momentumAt ϑ (a • v) (y + Real.log a)) =
      a • shellAt q (massAt ϑ y) (momentumAt ϑ v y) := by
  let P := momentumAt ϑ v y
  let m := massAt ϑ y
  have hP := momentumAt_future ϑ v y
  rw [massAt_add_log ϑ ha, momentumAt_smul_add_log ϑ ha]
  funext j
  change (boostTo (a • P) ((a * m) • nullVec (q j))).2 =
    a • (boostTo P (m • nullVec (q j))).2
  rw [boostTo_scale_total ha P hP, ← smul_smul, boostTo_smul]
  rfl

private theorem rest_smul_total {a : ℝ} (ha : 0 < a) {P : Four} (hP : P ∈ futureCone) :
    rest (a • P) = rest P := by
  have hP' : (P.1, -P.2) ∈ futureCone := by
    change ‖-P.2‖ < P.1
    rwa [norm_neg]
  funext q
  simpa only [rest, Prod.smul_mk, Prod.smul_fst, Prod.smul_snd, smul_neg] using
    boostTo_scale_total ha (P.1, -P.2) hP' q

private theorem halfDensity_smul {a m E : ℝ} (ha : 0 < a) {n : ℕ} :
    halfDensity n (a*m) (a*E) = (a ^ (n-2) * Real.sqrt a) * halfDensity n m E := by
  have h :
      (a*m)^2 / ((2*Real.pi)^4 * (a*E)) = a * (m^2 / ((2*Real.pi)^4 * E)) := by
    rw [mul_pow, pow_two a]
    rw [show (2*Real.pi)^4 * (a*E) = a * ((2*Real.pi)^4 * E) by ring,
      mul_assoc, mul_div_mul_left _ _ ha.ne', mul_div_assoc]
  rw [halfDensity, halfDensity, mul_pow, h, Real.sqrt_mul ha.le]
  ring

private theorem halfDensity_rescale_coefficient {a m E : ℝ} (ha : 0 < a)
    {n : ℕ} (hn : 2 ≤ n) :
    halfDensity n (a*m) (a*E) * (a⁻¹)^n =
      (a * Real.sqrt a)⁻¹ * halfDensity n m E := by
  have hpow : a^n = a^(n-2) * a^2 := by
    rw [← pow_add, Nat.sub_add_cancel hn]
  have hs := Real.sq_sqrt ha.le
  rw [halfDensity_smul ha, inv_pow, hpow]
  field_simp [ha.ne', (Real.sqrt_pos.2 ha).ne']
  linear_combination halfDensity n m E * hs

private theorem transport_mul_packet {n : ℕ} (B : Four → Four) (p : Shell n)
    (z : ℂ) (v : Spins n → ℂ) (i : Spins n) :
    transport B p (fun j => z * v j) i = z * transport B p v i := by
  simp only [transport, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

set_option maxHeartbeats 1800000 in
/-- At the dilated spatial total the radial wave translates by `log a`
and its Lebesgue half density multiplies by `a^(-3/2)`. -/
theorem restWave_rescalePacket_add_log (ϑ : Cutoff) {a : ℝ} (ha : 0 < a)
    {n : ℕ} (hn : 2 ≤ n) (v : Space3) (q : Shell n) (u : Sector n) (y : ℝ) (i : Spins n) :
    restWave ϑ (a • v) q (rescalePacket a u) (y + Real.log a) i =
      ((a * Real.sqrt a)⁻¹ : ℝ) * restWave ϑ v q u y i := by
  let P := momentumAt ϑ v y
  let p := shellAt q (massAt ϑ y) P
  let m := massAt ϑ y
  let Y := momentumAt ϑ (a • v) (y + Real.log a)
  let py := shellAt q (massAt ϑ (y + Real.log a)) Y
  have hP := momentumAt_future ϑ v y
  have hE : Y.1 = a * P.1 := congrArg Prod.fst (momentumAt_smul_add_log ϑ ha v y)
  have hrest : rest Y = rest P :=
    (congrArg rest (momentumAt_smul_add_log ϑ ha v y)).trans (rest_smul_total ha hP)
  have hp : py = a • p := shellAt_smul_total ϑ ha q v y
  change (halfDensity n (massAt ϑ (y + Real.log a)) Y.1 : ℂ) *
      transport (rest Y) py (rescalePacket a u py) i =
    ((a * Real.sqrt a)⁻¹ : ℝ) * ((halfDensity n m P.1 : ℂ) * transport (rest P) p (u p) i)
  rw [hE, hrest, hp, massAt_add_log ϑ ha]
  have hu : rescalePacket a u (a • p) = fun j => (↑((a⁻¹)^n) : ℂ) * u p j := by
    funext j
    unfold rescalePacket
    rw [inv_smul_smul₀ ha.ne']
  rw [hu, transport_mul_packet]
  have ht := congrFun (transport_lorentz_smul_momenta
    (QG.Boson.inverseBoost (pairBoost P hP)) ha p (u p)) i
  change transport (rest P) (a • p) (u p) i = transport (rest P) p (u p) i at ht
  rw [ht, ← mul_assoc, ← Complex.ofReal_mul, halfDensity_rescale_coefficient ha hn,
    Complex.ofReal_mul, mul_assoc]

theorem restWave_rescalePacket (ϑ : Cutoff) {a : ℝ} (ha : 0 < a)
    {n : ℕ} (hn : 2 ≤ n) (v : Space3) (q : Shell n) (u : Sector n) (y : ℝ) (i : Spins n) :
    restWave ϑ (a • v) q (rescalePacket a u) y i =
      ((a * Real.sqrt a)⁻¹ : ℝ) * restWave ϑ v q u (y - Real.log a) i := by
  simpa only [sub_add_cancel] using
    restWave_rescalePacket_add_log ϑ ha hn v q u (y - Real.log a) i

end QG.Scalar.Scattering
