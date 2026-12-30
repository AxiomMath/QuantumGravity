import QG.Scalar.Laboratory.Newton.Flow.NewtonMiddleLow
import QG.Scalar.Laboratory.Newton.Flow.NewtonCutLow
import QG.Scalar.Laboratory.Newton.Flow.NewtonLowRescale
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhaseBall

/-! The actual near-row test on the entire phase ball. Uniformity
on the ball requires treating points outside of the mass collar
before estimating any derivative of the dilated middle. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Fields Scattering Canonical Canonical.RadialDelay
open Canonical.CellRegion (scale)
open Geometry.Dirichlet
open private edge_parameters from QG.Scalar.Fields.Newton.Angular.NewtonEdgeLimit
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private abbrev E := ↥freeSpace

/-- At a mass scale chosen before the trial, the low-frequency
estimate holds on each compact range of physical dilation ratios. -/
theorem newton_row_low (c : Constants) :
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧
      ∀ {x : Realized c} {U : RadialDelay.UpperMesh} {a C₀ : ℝ}
        {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c U)
        {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A (fun j => b j) ℓ C₀),
      let t := 4 * Real.sqrt (c.mass*a)
      t ≤ r → M*t^7 ≤ P.b₀*a^3 → P.b₀*a^3 ≤ 1 →
      Tendsto b atTop atTop → Tendsto ℓ atTop atTop →
      ∀ S ≥ (1:ℝ), ∀ R ≥ (0:ℝ), ∃ C ≥ (0:ℝ),
      ∀ᶠ i : ℕ in atTop, ∀ {L : ℝ} (hL : 0 < L), L/scale i ∈ Icc 1 S →
      ∀ {u : ℝ}, u ∈ Ioc (0:ℝ) 1 → ∀ {y v : Amp}, X 2 y →
        Amplitude (weightAmp newtonInverseFrequency y) →
        X 2 v → (∀ k, u ≤ ‖k‖ → v k = 0) →
      ‖newtonPoint y‖ ≤ newtonPhaseRadius c a → normAmp (weightAmp newtonInverseFrequency y) ≤ R →
        |fderiv ℝ (newtonPhysicalRow d P hL i) (newtonPoint y) (newtonPoint v)| ≤
          C * Real.sqrt u * normAmp v := by
  obtain ⟨r,K,M,hr,hK,hM,middle⟩ := newton_middle_low c
  refine ⟨r,M,hr,hM,?_⟩
  intro x U a C₀ m b ℓ d A P t htr hMS hBudget hb hℓ S hS R hR
  have hm : 0 < c.mass*a := mul_pos (Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)) A.a_pos
  have ht : 0 < t := mul_pos (by norm_num) (Real.sqrt_pos.mpr hm)
  obtain ⟨B,hB,cut⟩ := newton_cut_low c A.a_pos hK.le hK.le
  obtain ⟨C,hC,rescale⟩ := newton_low_rescale hB hS hR
  refine ⟨C,hC,?_⟩
  have stage : Tendsto (fun i => d.windows.stage (scale i)) atTop atTop :=
    d.windows.unbounded.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  have hb' : Tendsto (fun i => (b (d.windows.stage (scale i)) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (hb.comp stage)
  have hβ := (edge_parameters a stage).2
  filter_upwards [eventually_ge_atTop m,(hℓ.comp stage).eventually_ge_atTop 1,
    hβ.eventually_lt_const ht,(tendsto_inv_atTop_zero.comp hb').eventually_lt_const ht]
    with i hi hWidth hBias hReserve L hL hs u hu y v hy hw hv hsup hY hInv
  by_cases he : L/scale i * strongFree (newtonPoint y) ≤ 2*(c.mass*a)
  · have hSmall := (newton_phase_ball c A.a_pos hs.1 hY he).trans
      (show 3 * Real.sqrt (c.mass*a) ≤ t from
        mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))
    let j : {j : ℕ // P.first ≤ j} := ⟨d.windows.stage (scale i),(P.onset i hi).choose⟩
    let f (z : E) := newtonMassCut c a (strongFree z) * newtonPhysicalMiddle d P j z
    rw [newton_scaled_row d P hL hi]
    refine rescale hs.1 hs.2 (f := f) ?_ hu hy hw hv hsup hSmall hInv
    intro u' hu' y' v' hy' hw' hv' hsup' hY'
    obtain ⟨value,slope⟩ := middle d P ht htr hMS hBudget j hWidth hBias.le hReserve.le
      hu' hy' hw' hv' hsup' hY'
    exact cut hu' hy' hw' hv' hsup' value slope
  have hOff := newton_row_off d P hL i (z := newtonPoint y)
    (fun hIn => he (hIn.2.trans (by linarith only [hm])))
  rw [hOff.fderiv_eq (𝕜 := ℝ),fderiv_const_apply,zero_apply,abs_zero]
  exact mul_nonneg (mul_nonneg hC (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

end QG.Scalar.Laboratory
