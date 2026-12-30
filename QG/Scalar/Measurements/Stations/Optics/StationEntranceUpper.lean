import QG.Scalar.Laboratory.Paths.PathLoadPrices
import QG.Scalar.Laboratory.NewtonBareEntry
import QG.Canonical.Faces

/-! The physical upper price of the registered commuting entrance. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Witness QG.Scalar.Laboratory
open QG.Canonical.Null (Diamond Inverse Promise)
open QG.ScalarModel.Null (Harmonics entrance)

open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private energyData_amplitude from QG.Scalar.Geometry.Normalization.LabelHessian
open private prefixDensity_eq pathMeanBound_mono from QG.Scalar.Laboratory.Paths.PathLoadPrices

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c}

/-- The registered commuting entrance has the inverse-scale physical
energy price of the ordinary displacement on the incoming density. -/
theorem stationEntrance_upper
    (w : Field x) (S : Sectors x.H) (A : Shear c) (e : WhiteBasis)
    (hc : x.θ.boundary = A.boundary S e) (hS : x.F = S.fock c.hbar)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (form : ∀ v : x.H.E, (∫⁻ a, ENNReal.ofReal a ∂x.D.energy.law (x.J v)) ≤
      ENNReal.ofReal C₀ * (∫⁻ a, ENNReal.ofReal a ∂x.F.energy.law v))
    (z : Label) (hz : commutingShift z = 0) {L E : ℝ} (hL : 0 < L) (hE : 0 ≤ E)
    (ρ : State x.H) (hρ : MeanBound ρ x.F.energy E) :
    MeanBound (inFrame (entrance w z L) ρ) x.D.energy
      (C₀ * (Real.sqrt E + L * normAmp (energyData c z))^2 / L) := by
  have hScale : x.F.scaling L = S.scaling L := by rw [hS]; rfl
  have hDilation : dilate L (amplitude c.hbar (L • z)) = L • dilate L (amplitude c.hbar z) := by
    rw [amplitude_smul_label]
    exact dilate_smul_amp L (L : ℂ) _
  have hAction (v : x.H.E) : entrance w z L v =
      x.J (x.F.scaling L (S.displacement (amplitude c.hbar (L • z)) v)) := by
    change w.W (L • dilate L (amplitude c.hbar z)) (x.J (x.F.scaling L v)) = _
    rw [hScale]
    have hKick := QG.Scalar.Fields.sharpReturn_firstKick_eq_ordinary A S e hc w z hz hL 1 (S.scaling L v)
    rw [mul_one] at hKick
    rw [hKick,← hDilation,← S.scaling_displacement hL (amplitude_valid c.quantum (L • z))]
  let σ := inFrame (entrance w z L) ρ
  have hChart : inFrame (x.J.symm.trans (x.F.scaling L).symm) σ =
      inFrame (S.displacement (amplitude c.hbar (L • z))) ρ := by
    apply prefixDensity_eq
    funext n
    change (x.F.scaling L).symm (x.J.symm (entrance w z L (ρ.vec n))) =
      S.displacement (amplitude c.hbar (L • z)) (ρ.vec n)
    rw [hAction,x.J.symm_apply_apply,(x.F.scaling L).symm_apply_apply]
  have hValid := energyData_amplitude c z
  have hNorm : normAmp (energyData c (L • z)) = L * normAmp (energyData c z) := by
    rw [QG.Scalar.Geometry.energyData_smul]
    change normAmp ((L : ℂ) • energyData c z) = _
    rw [← ampLp_norm (amplitude_smul (L : ℂ) hValid), ampLp_smul _ hValid, norm_smul,
      Complex.norm_real,Real.norm_of_nonneg hL.le,ampLp_norm hValid]
  have hStart : ρ.mean x.F.energy ≤ ENNReal.ofReal ((Real.sqrt E)^2) := by
    simpa only [Real.sq_sqrt hE] using hρ.1
  have hBudget := (pathHalfMeanShift_of_fock S hS).1 ρ (L • z) (Real.sqrt E)
    (Real.sqrt_nonneg _) hStart
  change (inFrame (S.displacement (amplitude c.hbar (L • z))) ρ).mean x.F.energy ≤
    ENNReal.ofReal ((Real.sqrt E + normAmp (energyData c (L • z)))^2) at hBudget
  rw [hNorm] at hBudget
  refine physicalMeanBound_of_cut S hS hL (sq_nonneg _) hC₀ form σ ?_
  rw [hChart]
  exact hBudget

/-- A single positive constant works for all promised inputs and all
positive scales, widths and radii on a norm-bounded family of commuting
seeds. The transported density realizes the prescribed pullback. -/
theorem stationEntrance_upper_of_promise
    (w : Field x) (S : Sectors x.H) (A : Shear c) (e : WhiteBasis)
    (hc : x.θ.boundary = A.boundary S e) (hS : x.F = S.fock c.hbar)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (form : ∀ v : x.H.E, (∫⁻ a, ENNReal.ofReal a ∂x.D.energy.law (x.J v)) ≤
      ENNReal.ofReal C₀ * (∫⁻ a, ENNReal.ofReal a ∂x.F.energy.law v))
    (M : ℝ) :
    ∃ B > (0 : ℝ), ∀ (z : Label), commutingShift z = 0 → normAmp (energyData c z) ≤ M →
      ∀ {b W L : ℝ}, 0 < b → 0 < W → 0 < L →
      ∀ {bg : QG.Canonical.Background x} {D : Diamond bg b z} {H : Harmonics}
        {positive : Bool} {C : ℝ} (J : Inverse H D positive C),
        ∀ ρ ∈ Promise w J L W, ∃ σ,
          Reduced (pullOp (entrance w z L)) ρ σ ∧
            MeanBound σ x.D.energy (B * (L + c.hbar * W / (L*b))) := by
  let B := 1 + 2*C₀*(1+M^2)
  have hLeft : 2*C₀*M^2 ≤ B := by dsimp [B]; nlinarith
  have hRight : 2*C₀ ≤ B := by dsimp [B]; nlinarith [mul_nonneg hC₀ (sq_nonneg M)]
  refine ⟨B,by dsimp [B]; positivity,?_⟩
  intro z hz hM b W L hb hW hL bg D H positive C J ρ hρ
  let E := c.hbar*W/b
  have hE : 0 ≤ E := div_nonneg (mul_nonneg c.quantum.le hW.le) hb.le
  have hInitial : MeanBound ρ x.F.energy E := hρ.1
  obtain hMean := stationEntrance_upper w S A e hc hS hC₀ form z hz hL hE ρ hInitial
  let σ := inFrame (entrance w z L) ρ
  refine ⟨σ,pushed (entrance w z L) ρ,pathMeanBound_mono hMean ?_⟩
  have hSize : 0 ≤ normAmp (energyData c z) := Real.sqrt_nonneg _
  have hSquare : (Real.sqrt E + L * normAmp (energyData c z))^2 ≤ 2*(E+(L*M)^2) := by
    calc
      _ ≤ 2*((Real.sqrt E)^2 + (L*normAmp (energyData c z))^2) := by
        nlinarith [sq_nonneg (Real.sqrt E - L*normAmp (energyData c z))]
      _ ≤ _ := by
        rw [Real.sq_sqrt hE]
        gcongr
  have hTail : 0 ≤ c.hbar*W/(L*b) :=
    div_nonneg (mul_nonneg c.quantum.le hW.le) (mul_nonneg hL.le hb.le)
  calc
    _ ≤ C₀ * (2*(E+(L*M)^2)) / L :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSquare hC₀) hL.le
    _ = (2*C₀*M^2)*L + (2*C₀)*(c.hbar*W/(L*b)) := by
      dsimp [E]
      field_simp
      ring
    _ ≤ B*L + B*(c.hbar*W/(L*b)) :=
      add_le_add (mul_le_mul_of_nonneg_right hLeft hL.le)
        (mul_le_mul_of_nonneg_right hRight hTail)
    _ = _ := by ring

end QG.Scalar.Measurements.Stations
