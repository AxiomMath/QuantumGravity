import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarNativeJets
import QG.Scalar.Fields.Energy.Traces.RegularEnergyActiveCoordinates

/-! Retain the literal normalization in every finite coefficient of the
selected quotient on the prepared scalar chart. -/

noncomputable section
open Filter Set Metric MeasureTheory
open scoped Topology ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH QG.Canonical.BH.RegularFlow QG.Canonical.BH.FractionSymbol QG.Geometry
open QG.Canonical QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open ScalarModel.BH (Schedule units)

set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

private theorem rayCoeff_mul_contDiffAt {f g : ℝ → ℝ} {k : ℕ}
    (hf : ContDiffAt ℝ k f 0) (hg : ContDiffAt ℝ k g 0) :
    rayCoeff k (fun τ => f τ * g τ) =
      ∑ i ∈ Finset.range (k + 1), rayCoeff i f * rayCoeff (k - i) g := by
  unfold rayCoeff
  rw [iteratedDeriv_fun_mul hf hg, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hki : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have hi' : (i.factorial : ℝ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have hdiff : ((k - i).factorial : ℝ) ≠ 0 := by exact_mod_cast (k-i).factorial_ne_zero
  have hchoose : (k.choose i : ℝ) = k.factorial / ((i.factorial : ℝ) * (k - i).factorial) := by
    apply (eq_div_iff (mul_ne_zero hi' hdiff)).2
    rw [← mul_assoc]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hki
  rw [hchoose]
  field_simp [hk, hi', hdiff]

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- The literal stage normalizer stays positive near the prepared scalar
entrance. The selected local fit has the exact finite quotient recursion
with this normalizer and the prescribed cutoff-weighted energy difference. -/
theorem regularEnergyPreparedScalar_selected_fit_coefficients_normalized
    (A : Continuation g J) (t : ℝ) {C : ℝ}
    (hC : InverseBound (Energy.action units (A.y t) 0) (A.a t) C)
    {d : ℝ} {B : ℕ → ℝ} (hd : 0 < d) (chart : onBranch (A.y t) (A.a t) 6 d B (A.solve t))
    (n : ℕ) :
    ∃ e > (0 : ℝ), ∀ {s : Schedule} {j : ℕ} (S : Stage s j) {lo hi L : ℝ}
      (D : RegularEnergyAnnularCubic units lo hi), L⁻¹ ∈ Icc (1 / 4 : ℝ) 4 →
      ∀ (x : Space3) (p : ℝ → EuclideanSpace ℂ (Fin S.modes.d)), ContDiffAt ℝ n p 0 →
      let prepare := regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse D)
      let w (τ : ℝ) := S.project (S.modes.vector (p τ))
      let Y (τ : ℝ) := DS.translate x (dilatedEnergy L⁻¹ (prepare (w τ)))
      let E := regularEnergyNativeFree S
      let F (z : Amp) := Energy.action units (prepare z) 0
        (dilatedSolve L (fun y => shiftAuxFields x (A.solve t (DS.translate x y))) (prepare z))
      let denom (τ : ℝ) := normalization S.probe S.cutoff (w τ)
      let power (τ : ℝ) := probePower S.probe (w τ)
      let num (τ : ℝ) := S.cutoff (power τ) / (power τ) ^ 2 * (F (w τ) - E (w τ))
      let q (τ : ℝ) := regularEnergyLocalQuotient S.probe S.cutoff F E (w τ)
      xNorm 6 (Y 0 - A.y t) < e → (∀ᶠ τ in 𝓝 0, ScalarOnly (Y τ)) → 0 < denom 0 →
      (∀ᶠ τ in 𝓝 0, 0 < denom τ ∧ q τ = num τ / denom τ) ∧
      ContDiffAt ℝ n q 0 ∧ ContDiffAt ℝ n num 0 ∧ ContDiffAt ℝ n denom 0 ∧
      ∀ k ≤ n, rayCoeff k q =
        (rayCoeff k num - ∑ i ∈ Finset.range k, rayCoeff i q * rayCoeff (k - i) denom) / denom 0 := by
  obtain ⟨e,he,hAperture⟩ :=
    regularEnergyPreparedScalar_selected_fit_contDiffAt_aperture A t hC hd chart n
  refine ⟨e,he,?_⟩
  intro s j S lo hi L D hScale x p hp prepare w Y E F denom power num q hNear hScalar hPos
  have hdStage (τ : ℝ) :
      regularEnergyMeshLocal S.modes S.mesh (regularEnergyNormalization S.probe S.cutoff) (p τ) =
        denom τ := regularEnergyNormalization_eq_stage S (w τ)
  have hq : ContDiffAt ℝ n q 0 :=
    hAperture S D hScale x p hp hNear hScalar ((hdStage 0).symm ▸ hPos)
  have hdm : ContDiff ℝ n
      (regularEnergyMeshLocal S.modes S.mesh (regularEnergyNormalization S.probe S.cutoff)) := by
    rw [regularEnergyMeshLocal_eq_comp]
    exact (regularEnergyNormalization_contDiff_modes S.modes (fun i => (S.probes i).1.1)
      S.cutoffStep.2.1 S.edgePositive S.cutoffStep.2.2.2.1 n).comp
      ((regularEnergyMeshCoordinates S.modes S.mesh).restrictScalars ℝ).contDiff
  have hdenom : ContDiffAt ℝ n denom 0 := by
    rw [← funext hdStage]
    exact hdm.contDiffAt.comp 0 hp
  have hgerm : ∀ᶠ τ in 𝓝 0, 0 < denom τ ∧ q τ = num τ / denom τ := by
    filter_upwards [hdenom.continuousAt.eventually_const_lt hPos] with τ hτ
    refine ⟨hτ,?_⟩
    simp only [q, num, power, denom, regularEnergyLocalQuotient, regularEnergyProbePower_eq_stage,
      regularEnergyNormalization_eq_stage, mul_div_assoc]
  have hMul : (fun τ => q τ * denom τ) =ᶠ[𝓝 0] num := by
    filter_upwards [hgerm] with τ hτ
    exact (eq_div_iff hτ.1.ne').mp hτ.2
  have hNum := (hq.mul hdenom).congr_of_eventuallyEq hMul.symm
  refine ⟨hgerm,hq,hNum,hdenom,?_⟩
  intro k hk
  have hkn : (k : ℕ∞ω) ≤ n := by exact_mod_cast hk
  have hprod := (rayCoeff_congr k hMul).symm.trans
    (rayCoeff_mul_contDiffAt (hq.of_le hkn) (hdenom.of_le hkn))
  rw [Finset.sum_range_succ, Nat.sub_self, rayCoeff_zero] at hprod
  apply (eq_div_iff hPos.ne').2
  linarith

end QG.Scalar.Fields
