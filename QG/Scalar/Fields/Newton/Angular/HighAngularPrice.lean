import QG.Scalar.Fields.Newton.Angular.HighAngularStage
import QG.Scalar.Fields.Newton.Angular.HighAngularCut
import QG.Scalar.Fields.Newton.Angular.HighAngularCopy
import QG.Scalar.Integration.Propagation.RegisteredConeTolerance
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalEdge

/-! Pay the loss of the angular transition before choosing the windows.
The cutoff applies in incoming coordinates, including the dilation of
the physical Taylor mass. The bound pays all fixed spatial orders. -/

noncomputable section

open Filter Set
open scoped Topology Polynomial

namespace QG.Scalar.Fields

open ScalarModel Scattering QG.Scalar.Laboratory Geometry.Dirichlet Canonical.CellRegion Canonical.RadialDelay
open QG.Scalar.Integration.RegisteredContinuation (coneJetPrice coneJetPrice_pos)
open private weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private trialOrderedHeight from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick
open private strong_reading_congr from QG.Scalar.Fields.Newton.Angular.HighAngularCopy

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

private abbrev E := ↥freeSpace

/-- Varying just the angular tolerance preserves the seven inputs
of the soft mask as functions on the entire strong phase space. -/
theorem high_angular_activation {c : Constants} {M : UpperMesh} (d : Design c M)
    {F : Profiles} (hStep : F.step = trialProfiles.step)
    (hTurn : F.turn = trialProfiles.turn) (hLambda : F.lambda = trialProfiles.lambda)
    (i : ℕ) {L : ℝ} (hL : 0 < L) :
    highPhaseActivation d F i hL = highPhaseActivation d trialProfiles i hL := by
  funext k x
  unfold highPhaseActivation
  apply strong_reading_congr
  funext p
  simp only [highExteriorReadLeg,Fin.cases_succ,newtonActivationLeg,theta,hStep,hTurn,hLambda]

/-- The exact price needed by the spatial commutator on the angular
piece of one signed row. The same cutoff pays the inverse of the
lowest incoming frequency of the ramps. The saturation is applied to the first
physical edge, before multiplication by the free mass profile. -/
def HighAngularPrice (c : Constants) (a : ℝ) {j : ℕ} (hj : 3 ≤ j)
    {b : ℝ} (hb : 0 < b) (hbj : b ≤ (j:ℝ)^18) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (p : ℝ[X]) (ε : ℝ) : Prop :=
  64 * ε ≤ a^2 ∧ trialOrderedHeight b * (4 * ε) ≤ a^2 ∧
  ∃ N : ℕ, (1 ≤ N ∧ 2 * c.length * ((j:ℝ) + Real.exp ((j:ℝ)^4)) ≤ N) ∧
    ∀ {M : UpperMesh} (d : Design c M) (F : Profiles),
    F.step = trialProfiles.step → F.turn = trialProfiles.turn → F.lambda = trialProfiles.lambda →
    ∀ i, d.windows.stage (scale i) = j → ∀ {L : ℝ} (hL : 0 < L),
    L / scale i ≤ (4*c.length^2/c.mass/(a/8))*(j:ℝ)^2 →
    let U := newtonPhaseDilation (div_pos hL (show 0 < scale i by unfold scale; positivity))
    let g := fun z => highAngularTerm a ε (fun k => highPhaseActivation d F i hL k z)
      (p.eval (newtonPhysicalEdge c a hj hb hbj hℓ (U z) 1).1)
    g ∘ newtonCut N = g ∧
    ∀ x, weakNorm x ≤ 1 → ∀ k ≤ 3, ∀ v : Fin k → E, (∀ l, weakNorm (v l) ≤ 1) →
      |iteratedFDeriv ℝ k g x v| ≤ coneJetPrice j * ((1+(N:ℝ))^(2*j))⁻¹

/-- After the two polynomials and the width have been chosen one
positive threshold suffices for all designs, scales, and inputs.
The four angular gains leave one positive power of ε^(1/10). -/
theorem high_angular_price (c : Constants) {a : ℝ} (ha : 0 < a) {j : ℕ} (hj : 3 ≤ j)
    {b : ℝ} (hb : 0 < b) (hbj : b ≤ (j:ℝ)^18) {ℓ : ℝ} (hℓ : 1 ≤ ℓ)
    (p : ℝ[X]) (hp : p.eval 0 = 0) :
    ∃ cap > (0:ℝ), ∀ ε, 0 < ε → ε < cap →
      HighAngularPrice c a hj hb hbj (zero_lt_one.trans_le hℓ) p ε := by
  let S := (4*c.length^2/c.mass/(a/8))*(j:ℝ)^2
  have hLength : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  have hm : 0 < c.mass := planck_pos c
  have hj₀ : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hS : 0 < S := by unfold S; positivity
  obtain ⟨N,hN,hCut⟩ := high_angular_cut c j hj S hS
  let D := coneJetPrice j * ((1+(N:ℝ))^(2*j))⁻¹
  have hD : 0 < D := by unfold D; positivity [coneJetPrice_pos j]
  let β := trialOrderedStageBeta a j
  obtain ⟨C,hC,hStage⟩ := high_angular_stage c ha hS trialProfiles hj
    (high_angular_lambda_sq_le hj trialProfiles) hℓ β p hp
  have hRoot : Tendsto (fun ε : ℝ => ε^(1/10:ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
    have hq : (0:ℝ) < 1/10 := by norm_num
    have ht := (Real.continuousAt_rpow_const 0 (1/10:ℝ) (.inr hq.le)).continuousWithinAt
      (s := Ioi 0)
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [ContinuousWithinAt,Real.zero_rpow hq.ne'] using ht
    · exact (eventually_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := 0)).mono
        fun _ h => Real.rpow_pos_of_pos h _
  have hId : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hSmall : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      HighAngularPrice c a hj hb hbj (zero_lt_one.trans_le hℓ) p ε := by
    filter_upwards [eventually_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := 0),
      (hId.const_mul 64).eventually_le_const (by simpa using pow_pos ha 2 : 64*0 < a^2),
      ((hId.const_mul 4).const_mul (trialOrderedHeight b)).eventually_le_const
        (by simpa using pow_pos ha 2 : trialOrderedHeight b * (4*0) < a^2),
      hRoot.eventually hStage,
      ((tendsto_nhdsWithin_iff.mp hRoot).1.const_mul C).eventually_le_const
        (by simpa using hD : C * 0 < D)] with ε hε h₁ h₂ hBound hPay
    have he : (ε^(1/10:ℝ))^10 = ε := by
      rw [← Real.rpow_mul_natCast (show 0 ≤ ε from le_of_lt hε)]
      norm_num
    refine ⟨h₁,h₂,N,hN,?_⟩
    intro M d F hStep hTurn hLambda i hi L hL hRatio U g
    let Z := newtonEdgeOperators c trialProfiles j hj (q := 1) le_rfl ℓ (zero_lt_one.trans_le hℓ)
    have hg : g = fun z => highAngularTerm a ε
        (fun k => highPhaseActivation d trialProfiles i hL k z)
        (p.eval (trialEinsteinCenterMass Z c (j^4-2) β (U z))) := by
      simp only [g,high_angular_activation d hStep hTurn hLambda,newtonPhysicalEdge,dite_eq_left le_rfl]
      rfl
    rw [hg]
    constructor
    · funext z
      obtain ⟨hRead,hMass⟩ := hCut d trialProfiles i hi hL hRatio z
      dsimp only [Function.comp_apply]
      rw [funext hRead, hMass ℓ (zero_lt_one.trans_le hℓ) β (j^4-2)]
    · intro x hx k hk v hv
      have h := hBound d i hi hL hRatio (j^4-2) x hx k hk v hv
      rw [he] at h
      exact h.trans hPay
  obtain ⟨cap,hcap,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hSmall
  exact ⟨cap,hcap,fun _ hε he => hsub ⟨hε,he⟩⟩

end QG.Scalar.Fields
