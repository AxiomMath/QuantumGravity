import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterScaledRotationNormalize

/-! The normalized momentum, differentiated gauge columns, and radial
coefficient of the original high polar potential. -/

noncomputable section

open Matrix Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceSmooth from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private monopoleD monopoleG from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private polarColumns polarEntries from QG.Scalar.Measurements.NullFaces.Charts.SeedPolarMomentumDerivative
open private seedHighPolarM seedHighPolarB seedHighPolarB₁ seedHighPolarX seedHighPolarY
  from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum
open private seedHighPolarB₁_eq from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarGaugeJets
open private seedHighPolarK from QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarReducedGauge
open private seedMaster_scaled_B_relation seedMaster_scaled_denominator
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterScaledRotationNormalize
open private seedMaster_orbitSliceR seedMaster_orbitSliceU
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterOrbitJetsRadial

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

def seedMasterScaledDelta (c : Constants) (a : ℝ) (p : QuotientPoint) : Block2 :=
  Matrix.diagonal ![polarA c a*p.2,polarA c a]

def seedMasterScaledM (E : SeedDiamondRawInputs e z τ b) (D : QuotientPoint → ℝ)
    (a : ℝ × QuotientPoint) : Block2 :=
  let θ := seedMasterScaledTheta E a
  let z := seedMasterScaledZ E a
  let w := seedMasterScaledW E D a
  !![1+θ^2,w;2*θ*z-w,z^2]

def seedMasterScaledColumns (E : SeedDiamondRawInputs e z τ b)
    (a : ℝ × QuotientPoint) : Block2 :=
  !![1,0;seedMasterScaledTheta E a,seedMasterScaledZ E a]

def seedMasterScaledB₁ (E : SeedDiamondRawInputs e z τ b)
    (a : ℝ × QuotientPoint) : Block2 :=
  let q := a.1
  let p := a.2
  let r := p.2
  let b := seedMasterScaledB E a
  let θ := seedMasterScaledTheta E a
  let z := seedMasterScaledZ E a
  let F := radialSliceDeriv E.fields.φ
  let G := angularSliceDeriv E.fields.φ
  let k := E.fields.k p
  !![1,k;2*θ+r^2*(b*radialSliceDeriv F p/2),
    k*θ+z+q*r^2*(b*radialSliceDeriv G p)]

def seedMasterScaledK (E : SeedDiamondRawInputs e z τ b) (D : QuotientPoint → ℝ)
    (a : ℝ × QuotientPoint) : Block2 :=
  let q := a.1
  let p := a.2
  let r := p.2
  let θ := seedMasterScaledTheta E a
  let F := radialSliceDeriv E.fields.φ
  let G := angularSliceDeriv E.fields.φ
  let k := E.fields.k p
  let d := D p
  !![(1-2*q)*k-q*(k-d),0;
    2*(1-2*q)*k*θ,-k-q*(k-d)+q*r^2*(c.gamma*(2*G p-d*F p)*(r*radialSliceDeriv F p+F p)/2)]

private theorem seedMaster_scaled_polarA_pos {a : ℝ} (ha : 2 < a) : 0 < polarA c a := by
  have ha₀ : 0 < a := by linarith
  exact Real.sqrt_pos.mpr
    (div_pos (mul_pos ha₀ (sub_pos.mpr ha)) (QG.Geometry.gamma_pos c))

private theorem seedMaster_scaledB_eq_div (E : SeedDiamondRawInputs e z τ b)
    {a : ℝ} (ha : 2 < a) (p : QuotientPoint) :
    seedMasterScaledB E (a⁻¹,p) = a/polarA c a := by
  apply (eq_div_iff (seedMaster_scaled_polarA_pos (c := c) ha).ne').2
  rw [mul_comm]
  exact seedMaster_scaled_B_relation E ha p

private theorem seedMaster_scaledGammaA (E : SeedDiamondRawInputs e z τ b)
    {a : ℝ} (ha : 2 < a) (p : QuotientPoint) :
    a⁻¹*c.gamma*polarA c a = (1-2*a⁻¹)*seedMasterScaledB E (a⁻¹,p) := by
  have ha₀ : 0 < a := by linarith
  have hA := seedMaster_scaled_polarA_pos (c := c) ha
  have hA₂ : (polarA c a)^2*c.gamma = a*(a-2) :=
    (eq_div_iff (QG.Geometry.gamma_pos c).ne').mp
      (Real.sq_sqrt (div_nonneg (mul_nonneg ha₀.le (sub_nonneg.mpr ha.le))
        (QG.Geometry.gamma_pos c).le))
  have hRatio : a⁻¹*c.gamma*polarA c a = (a-2)/polarA c a := by
    apply (eq_div_iff hA.ne').2
    calc
      _ = a⁻¹*((polarA c a)^2*c.gamma) := by ring
      _ = _ := by rw [hA₂,← mul_assoc,inv_mul_cancel₀ ha₀.ne',one_mul]
  rw [hRatio,seedMaster_scaled_denominator ha,seedMaster_scaledB_eq_div E ha p]
  field_simp [hA.ne',ha₀.ne']

private theorem seedMaster_scaledG_r (E : SeedDiamondRawInputs e z τ b)
    {p : QuotientPoint} (hp : p ∈ E.U ×ˢ E.S) :
    let G := angularSliceDeriv E.fields.φ
    radialSliceDeriv (monopoleG E) p = G p + p.2*radialSliceDeriv G p := by
  intro G
  have hO := E.open_u.prod E.open_s
  have hG := (seedUpper_sliceSmooth hO E.fields.smooth.2.2).1
  have hGr := seedMaster_orbitSliceR ((hG.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp))
  change deriv (fun s => s*G (p.1,s)) p.2 = G (p.1,p.2) + p.2*radialSliceDeriv G p
  simpa only [one_mul] using ((hasDerivAt_id' p.2).fun_mul hGr).deriv

private theorem seedMaster_scaledG_u (E : SeedDiamondRawInputs e z τ b)
    {p : QuotientPoint} (hp : p ∈ E.U ×ˢ E.S) :
    let G := angularSliceDeriv E.fields.φ
    angularSliceDeriv (monopoleG E) p = p.2*angularSliceDeriv G p := by
  intro G
  have hO := E.open_u.prod E.open_s
  have hG := (seedUpper_sliceSmooth hO E.fields.smooth.2.2).1
  have hGu := seedMaster_orbitSliceU ((hG.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp))
  exact (hGu.const_mul p.2).deriv

/-- The diagonal normalization of the literal momentum and columns. -/
theorem SeedDiamondRawInputs.seedMaster_scaledMomentumColumns (E : SeedDiamondRawInputs e z τ b)
    (D : QuotientPoint → ℝ) {a : ℝ} (ha : 2 < a) {p : QuotientPoint}
    (hV : E.fields.V p = p.2 * D p) :
    let Δ := seedMasterScaledDelta c a p
    seedHighPolarM E a p = Δ * seedMasterScaledM E D (a⁻¹,p) * Δ ∧
      seedHighPolarB E a p = seedMasterScaledColumns E (a⁻¹,p) * Δ := by
  intro Δ
  obtain ⟨hX,hY,hg,hW⟩ := E.seedMaster_scaledReads D ha hV
  constructor
  · rw [seedHighPolarM,hX,hY,hg,hW]
    ext i j
    fin_cases i <;> fin_cases j
    all_goals
      simp [Δ,seedMasterScaledDelta,seedMasterScaledM,polarEntries]
      ring
  · rw [seedHighPolarB,hX,hY,hg]
    ext i j
    fin_cases i <;> fin_cases j
    all_goals simp [Δ,seedMasterScaledDelta,seedMasterScaledColumns,polarColumns]
    all_goals ring

/-- The radial gauge columns with one radial factor and the same two
diagonal scales as the momentum matrix. -/
theorem SeedDiamondRawInputs.seedMaster_scaledB₁_eq (E : SeedDiamondRawInputs e z τ b)
    {a : ℝ} (ha : 2 < a) {p : QuotientPoint} (hp : p ∈ E.U ×ˢ E.S) (hr : 0 < p.2) :
    p.2 • seedHighPolarB₁ E a p = seedMasterScaledB₁ E (a⁻¹,p) * seedMasterScaledDelta c a p := by
  have ha₀ : a ≠ 0 := by linarith
  have hA : polarA c a ≠ 0 := (seedMaster_scaled_polarA_pos (c := c) ha).ne'
  have hB := seedMaster_scaledB_eq_div E ha p
  rw [seedHighPolarB₁_eq E a hp,seedMaster_scaledG_r E hp]
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    simp only [seedMasterScaledB₁,seedMasterScaledDelta,seedMasterScaledTheta,seedMasterScaledZ,
      seedMasterScaledZFactor,seedHighPolarX,seedHighPolarY,Matrix.mul_diagonal,Matrix.smul_apply,
      Matrix.of_apply,smul_eq_mul]
    simp [hB]
    field_simp [hr.ne',ha₀,hA]
  all_goals ring

/-- The radial coefficient with the angular and radius factors removed. -/
theorem SeedDiamondRawInputs.seedMaster_scaledK_eq (E : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (D : QuotientPoint → ℝ)
    {a : ℝ} (ha : 2 < a) {p : QuotientPoint} (hp : p ∈ E.U ×ˢ E.S) (hr : 0 < p.2)
    (hV : E.fields.V p = p.2 * D p) :
    (a⁻¹*p.2^2) • seedHighPolarK E a p = seedMasterScaledK E D (a⁻¹,p) := by
  have ha₀ : a ≠ 0 := by linarith
  have hSpeed : monopoleD E p = D p := by rw [monopoleD,hV,mul_div_cancel_left₀ _ hr.ne']
  have hDr : radialSliceDeriv (monopoleD E) p = (E.fields.k p-D p)/p.2 := by
    rw [← hSpeed]
    exact (E.highPolar_coefficient_derivatives hχ hz hp hr).1.deriv
  unfold seedHighPolarK
  dsimp only
  rw [hDr,hV]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [seedMasterScaledK,smul_eq_mul]
    field_simp [ha₀,hr.ne']
  · simp [seedMasterScaledK]
  · simp [seedMasterScaledK,seedMasterScaledTheta,smul_eq_mul]
    calc
      _ = (a⁻¹*c.gamma*polarA c a)*(p.2*E.fields.k p*radialSliceDeriv E.fields.φ p) := by
        field_simp [hr.ne']
      _ = _ := by rw [seedMaster_scaledGammaA E ha p]; ring
  · simp [seedMasterScaledK,monopoleG,smul_eq_mul]
    field_simp [ha₀,hr.ne']
    ring

end QG.Scalar.Laboratory
