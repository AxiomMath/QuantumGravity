import QG.Scalar.Measurements.NullFaces.Flux.FaceAngularCurl
import QG.Scalar.Measurements.NullFaces.Flux.SeedOddEnergy
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedPhysicalPolarRead
import QG.Scalar.Measurements.NullFaces.Flux.SeedHighEnergyCoefficients

/-! Radial derivative decay for the original odd profile of the signed Green field. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff Topology NNReal ENNReal

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical.Null QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b : ℝ} {z : Label} {D : Diamond e b z} {positive : Bool}
  {τ B : ℝ} {χ : Test} {θ : Param}

open private seedTrace_integral_smoothAt from QG.Scalar.Measurements.NullFaces.MasterFields.SeedTraceAngular
open private highEnergy_a from QG.Scalar.Measurements.NullFaces.Flux.SeedHighEnergyCoefficients
open private seedPhysicalAffineRead_eval from QG.Scalar.Measurements.NullFaces.MasterFields.SeedPhysicalPolarRead

private theorem coefficient_smooth {d : ℝ} {f : ℝ × Space3 → ℝ}
    (h : FaceAngularSmooth d f) (H : Harmonics) (j : ModeIndex) {r : ℝ} (hr : r ∈ Icc 0 d) :
    ContDiffAt ℝ 1 (faceAngularCoefficient H f j) r := by
  let g (q : QuotientPoint × Space3) := f (q.1.2,q.2) * H.atMode j q.2
  have hg (n : Angle) : ContDiffAt ℝ 1 g ((0,r),n.val) :=
    ((h r hr n 1).comp (f := fun q : QuotientPoint × Space3 => (q.1.2,q.2))
      ((0,r),n.val) (contDiffAt_fst.snd.prodMk contDiffAt_snd)).mul
      ((H.smooth j.degree j.component 1).contDiffAt.comp ((0,r),n.val) contDiffAt_snd)
  exact (seedTrace_integral_smoothAt (E := g) 1 hg).comp (f := fun s : ℝ => ((0:ℝ),s))
    r (contDiffAt_const.prodMk contDiffAt_id)

private theorem oddMultiplier_bound (c : Constants) (j : ModeIndex) (hj : j.type = .odd) :
    ‖Real.sqrt (angular j/(angular j-2)) / Real.sqrt (c.gamma*c.hbar) / angular j‖ ≤
      2 / Real.sqrt (c.gamma*c.hbar) := by
  have ha := highEnergy_a j (j.high (by simp [hj]))
  have h₁ : 1 ≤ angular j := by linarith
  have h₂ : 0 < angular j-2 := by linarith
  have h₃ : 0 < angular j := by linarith
  have hs : Real.sqrt (angular j/(angular j-2)) ≤ 2 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by norm_num,(div_le_iff₀ h₂).mpr (by linarith)⟩
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact (div_le_self (by positivity) h₁).trans
    (div_le_div_of_nonneg_right hs (Real.sqrt_nonneg _))

/-- The representative and estimate use the original unshifted odd field.
The single smooth projected field works for every harmonic system. -/
theorem signedGreen_oddDerivativeBound (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∀ (H : Harmonics) (v : Source) (Y : ModeIndex → ℝ → Duo),
      ∃ M ≥ (0 : ℝ), ∀ j, j.type = .odd → ∃ f : ℝ → ℝ, f 0 = 0 ∧
        EqOn f (fun r => seedPhysicalAffineRead D H (A-R) v Y j (D.affine r)) (Ioc 0 D.rim) ∧
        ∀ r ∈ Icc 0 D.rim, ContDiffAt ℝ 1 f r ∧ ‖deriv f r‖ ≤ M/((j.degree:ℝ)+1)^4 := by
  intro D J R A hR hA H v Y
  obtain ⟨Z,hZ,hZ₀,hRead⟩ := P.signedGreen_oddEnergy_projection hχ hz hR hA
  obtain ⟨g,hg,hCurl⟩ := faceAngular_curl hZ
  obtain ⟨K,hK,hBound⟩ := hg.coefficient_decay H
  refine ⟨2 / Real.sqrt (c.gamma*c.hbar) * K,by positivity,?_⟩
  intro j hj
  let m := Real.sqrt (angular j/(angular j-2)) / Real.sqrt (c.gamma*c.hbar) / angular j
  refine ⟨fun r => m * faceAngularCoefficient H g j r,?_,?_,?_⟩
  · change m * faceAngularCoefficient H g j 0 = 0
    rw [hCurl H j 0 ⟨le_rfl,P.rim_pos.le⟩]
    simp [hZ₀]
  · intro r hr
    change m * faceAngularCoefficient H g j r = seedPhysicalAffineRead D H (A-R) v Y j (D.affine r)
    rw [seedPhysicalAffineRead_eval D H (A-R) v Y j hr,ite_eq_left hj,
      hRead H j hj r hr,hCurl H j r (Ioc_subset_Icc_self hr)]
  · intro r hr
    have h := coefficient_smooth hg H j hr
    refine ⟨contDiffAt_const.mul h,?_⟩
    rw [(h.differentiableAt_one.hasDerivAt.const_mul m).deriv,norm_mul,mul_div_assoc]
    exact mul_le_mul (oddMultiplier_bound c j hj) (hBound j r hr).2 (norm_nonneg _) (by positivity)

end QG.Scalar.Measurements.Stations
