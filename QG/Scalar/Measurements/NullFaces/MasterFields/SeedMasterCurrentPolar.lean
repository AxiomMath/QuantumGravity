import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterCurrent
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterPolarJets

/-! Scalar current residuals for the two signed polar master fields. -/

noncomputable section

open Filter Matrix QG.ScalarModel QG.ScalarModel.Null Set
open scoped BigOperators ContDiff Matrix Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv radialSliceDeriv_contDiffAt
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private monopoleD from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedMaster_orbitSliceR seedMaster_orbitSliceU
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterOrbitJetsRadial
open private seedMaster_angular_differentiable from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterPolarJets
open private seedMasterReduced_radial_congr from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedCalculus

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ}

private theorem seedMasterCurrentPolar_deriv_component (s : ℝ) {f : ℝ → Duo} {r : ℝ}
    (hf : HasDerivAt f (deriv f r) r) (i : Fin 2) :
    deriv (fun t => f t i / s) r = (deriv f r) i / s :=
  (((hasDerivAt_pi.mp hf) i).div_const s).deriv

private theorem seedMasterCurrentPolar_components
    (P : SeedDiamondRawInputs e z τ b) (a weight : ℝ) (H n R₀ : QuotientPoint → Duo)
    (D : QuotientPoint → ℝ) {p : QuotientPoint} (hp : p ∈ P.U ×ˢ P.S) (hr : 0 < p.2)
    (hWave : seedMasterPolarAt P a H n R₀ p) (hD : D =ᶠ[𝓝 p] monopoleD P) :
    let T := seedMasterTransform P a H n
    let Y (i : Fin 2) (q : QuotientPoint) := T q i / Real.sqrt c.hbar
    let A := seedMasterPolarConnection P a p
    let Z := seedMasterPolarPotential P a p
    (∀ i, ContDiffAt ℝ 2 (Y i) p) ∧
    ∀ i, seedMasterResidual D P.fields.k weight (Y i) p =
      (Z *ᵥ (fun j => Y j p)) i - 2*(A *ᵥ (fun j => radialSliceDeriv (Y j) p)) i +
        (weight*P.fields.k p/p.2^2)*Y i p := by
  intro T Y A Z
  let s := Real.sqrt c.hbar
  let G (q : QuotientPoint) := monopoleD P q • radialSliceDeriv T q
  have hT : ContDiffAt ℝ 2 T p := hWave.2.1
  have hSystem : (2 : ℝ) • (radialSliceDeriv (angularSliceDeriv T) p + A *ᵥ radialSliceDeriv T p) =
      radialSliceDeriv G p + Z *ᵥ T p := hWave.2.2.2.2
  have hRad (q : QuotientPoint) (hq : ContDiffAt ℝ 2 T q) (i : Fin 2) :
      radialSliceDeriv (Y i) q = radialSliceDeriv T q i / s :=
    seedMasterCurrentPolar_deriv_component s (seedMaster_orbitSliceR (hq.differentiableAt two_ne_zero)) i
  have hAng (q : QuotientPoint) (hq : ContDiffAt ℝ 2 T q) (i : Fin 2) :
      angularSliceDeriv (Y i) q = angularSliceDeriv T q i / s :=
    seedMasterCurrentPolar_deriv_component s (seedMaster_orbitSliceU (hq.differentiableAt two_ne_zero)) i
  have hNear : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 T q := hT.eventually (by norm_num)
  have hSpeed : DifferentiableAt ℝ (monopoleD P) p := by
    have hV : ContDiffAt ℝ ∞ P.fields.V p :=
      P.fields.smooth.2.1.contDiffAt ((P.open_u.prod P.open_s).mem_nhds hp)
    have hSpeed₁ : ContDiffAt ℝ 1 (monopoleD P) p :=
      (hV.of_le (by simp)).div contDiffAt_snd hr.ne'
    exact hSpeed₁.differentiableAt_one
  have hG : DifferentiableAt ℝ G p :=
    hSpeed.smul (radialSliceDeriv_contDiffAt (m := 1) hT).differentiableAt_one
  refine ⟨fun i => ((contDiffAt_pi.mp hT) i).div_const s,?_⟩
  intro i
  have hMixed : radialSliceDeriv (angularSliceDeriv (Y i)) p =
      radialSliceDeriv (angularSliceDeriv T) p i / s := by
    rw [seedMasterReduced_radial_congr (hNear.mono fun q hq => hAng q hq i)]
    exact seedMasterCurrentPolar_deriv_component s
      (seedMaster_orbitSliceR (seedMaster_angular_differentiable hT)) i
  have hFlux : radialSliceDeriv (fun q => D q*radialSliceDeriv (Y i) q) p = radialSliceDeriv G p i / s := by
    have hEq : (fun q => D q*radialSliceDeriv (Y i) q) =ᶠ[𝓝 p] fun q => G q i / s := by
      filter_upwards [hD, hNear] with q hDQ hq
      rw [hDQ, hRad q hq i]
      simp only [G, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
    rw [seedMasterReduced_radial_congr hEq]
    exact seedMasterCurrentPolar_deriv_component s (seedMaster_orbitSliceR hG) i
  have hEntry := congrArg (fun v : Duo => v i / s) hSystem
  rw [seedMasterResidual, hMixed, hFlux]
  simp only [Y, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, add_div, mul_div_assoc, hRad p hT] at hEntry ⊢
  linear_combination hEntry

private theorem seedMasterCurrentPolar_mul_sq_bound {M t : ℝ} (hm : 0 ≤ M) (ht : |t| ≤ M)
    (w : ℝ) : (t*w)^2 ≤ M^2*w^2 := by
  have ht₂ := (sq_le_sq₀ (abs_nonneg t) hm).2 ht
  rw [sq_abs] at ht₂
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right ht₂ (sq_nonneg w)

private theorem seedMasterCurrentPolar_row_bound (A B : Block2) (R V : Duo) (M : ℝ)
    (hM : 0 ≤ M) (i : Fin 2) (h : ∀ j, |A i j| ≤ M ∧ |B i j| ≤ M) :
    ((B *ᵥ V) i - 2*(A *ᵥ R) i)^2 ≤ 16*M^2*∑ j, (V j ^ 2 + R j ^ 2) := by
  have hA (j : Fin 2) := seedMasterCurrentPolar_mul_sq_bound hM (h j).1 (R j)
  have hB (j : Fin 2) := seedMasterCurrentPolar_mul_sq_bound hM (h j).2 (V j)
  let a₀ := A i 0 * R 0
  let a₁ := A i 1 * R 1
  let b₀ := B i 0 * V 0
  let b₁ := B i 1 * V 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  change (b₀+b₁-2*(a₀+a₁))^2 ≤ _
  calc
    _ ≤ 2*(b₀+b₁)^2+8*(a₀+a₁)^2 := by nlinarith only [sq_nonneg (b₀+b₁+2*(a₀+a₁))]
    _ ≤ 4*(b₀^2+b₁^2)+16*(a₀^2+a₁^2) := by nlinarith only [sq_nonneg (b₀-b₁), sq_nonneg (a₀-a₁)]
    _ ≤ _ := by
      dsimp only [a₀,a₁,b₀,b₁]
      nlinarith only [hA 0, hA 1, hB 0, hB 1,
        mul_nonneg (sq_nonneg M) (sq_nonneg (V 0)), mul_nonneg (sq_nonneg M) (sq_nonneg (V 1))]

/-- The entrywise bounds on the connection and the shifted potential control
both polar residuals uniformly in the common angular coefficient. -/
theorem seedMasterCurrentPolar_residual
    (P : SeedDiamondRawInputs e z τ b) (a : ℝ) (H n R₀ : QuotientPoint → Duo)
    (D : QuotientPoint → ℝ) {p : QuotientPoint} (hp : p ∈ P.U ×ˢ P.S) (hr : 0 < p.2)
    (hWave : seedMasterPolarAt P a H n R₀ p) (hD : D =ᶠ[𝓝 p] monopoleD P)
    (M : ℝ) (hM : 1 ≤ M)
    (h : ∀ i j, |seedMasterPolarConnection P a p i j| ≤ M ∧
      |(seedMasterPolarPotential P a p + (a*P.fields.k p/p.2^2) • (1 : Block2)) i j| ≤ M) :
    let Y (i : Fin 2) (q : QuotientPoint) := seedMasterTransform P a H n q i / Real.sqrt c.hbar
    (∀ i, ContDiffAt ℝ 2 (Y i) p) ∧
    ∑ i, (seedMasterResidual D P.fields.k a (Y i) p)^2 ≤
      32*M^2*∑ i, ((Y i p)^2 + (radialSliceDeriv (Y i) p)^2) := by
  intro Y
  obtain ⟨hC,hEntry⟩ := seedMasterCurrentPolar_components P a a H n R₀ D hp hr hWave hD
  let A := seedMasterPolarConnection P a p
  let shift := a*P.fields.k p/p.2^2
  let B := seedMasterPolarPotential P a p + shift • (1 : Block2)
  let R (i : Fin 2) := radialSliceDeriv (Y i) p
  let V (i : Fin 2) := Y i p
  have hRes (i : Fin 2) : seedMasterResidual D P.fields.k a (Y i) p = (B *ᵥ V) i - 2*(A *ᵥ R) i := by
    rw [hEntry i]
    simp only [B, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, shift, A, V, R]
    ring
  refine ⟨hC,?_⟩
  simp only [hRes]
  calc
    _ ≤ ∑ _ : Fin 2, 16*M^2*∑ j, (V j ^ 2 + R j ^ 2) :=
      Finset.sum_le_sum fun i _ => seedMasterCurrentPolar_row_bound A B R V M (by linarith) i (h i)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- The physical dipole has zero connection and only component 1 contributes.
Its centrifugal coefficient in the scalar current is 12. -/
theorem seedMasterCurrentPolar_dipole_residual
    (P : SeedDiamondRawInputs e z τ b) (H n R₀ : QuotientPoint → Duo)
    (D : QuotientPoint → ℝ) {p : QuotientPoint} (hp : p ∈ P.U ×ˢ P.S) (hr : 0 < p.2)
    (hWave : seedMasterPolarAt P 2 H n R₀ p) (hD : D =ᶠ[𝓝 p] monopoleD P)
    (hA : seedMasterPolarConnection P 2 p = 0) (hZero : seedMasterTransform P 2 H n p 0 = 0)
    (M : ℝ) (hM : 1 ≤ M) (hZ : |seedMasterPolarPotential P 2 p 1 1 + 12*P.fields.k p/p.2^2| ≤ M) :
    let Y (q : QuotientPoint) := seedMasterTransform P 2 H n q 1 / Real.sqrt c.hbar
    ContDiffAt ℝ 2 Y p ∧ (seedMasterResidual D P.fields.k 12 Y p)^2 ≤
      32*M^2*((Y p)^2 + (radialSliceDeriv Y p)^2) := by
  intro Y
  obtain ⟨hC,hEntry⟩ := seedMasterCurrentPolar_components P 2 12 H n R₀ D hp hr hWave hD
  let Z := seedMasterPolarPotential P 2 p 1 1 + 12*P.fields.k p/p.2^2
  have hRes : seedMasterResidual D P.fields.k 12 Y p = Z * Y p := by
    rw [hEntry 1, hA]
    simp [Z, Y, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hZero]
    ring
  refine ⟨hC 1,?_⟩
  rw [hRes]
  calc
    _ ≤ M^2*(Y p)^2 := seedMasterCurrentPolar_mul_sq_bound (by linarith) hZ (Y p)
    _ ≤ _ := by
      nlinarith only [mul_nonneg (sq_nonneg M) (sq_nonneg (Y p)),
        mul_nonneg (sq_nonneg M) (sq_nonneg (radialSliceDeriv Y p))]

end QG.Scalar.Laboratory
