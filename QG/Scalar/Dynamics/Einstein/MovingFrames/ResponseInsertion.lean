import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponsePotential
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseKernelPrice
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseDifference

/-! A weighted variation of the displacement gives the corresponding
operator insertion. Only a subpower loss is used on each annulus. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Radiation QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

open QG.Scalar.Measurements.Laboratory.PlanePrice (bound_add bound_enlarge bound_smul bound_sum)

variable {c : Constants} {N : ℕ} {W : Windows}

set_option quotPrecheck false in
local notation "Ec" => (completedSectors.fock c.hbar).energy
set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "CoreJ" => movingEnergyCore Jc
set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ CoreJ
local notation "Auto" => Unitary completedHilbert completedHilbert


open private amplitude_congr normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity

variable {C : WickVertexCubeFamily N} {w : SplittingWindows N c} {s : ResponseScale}
    {I : ℕ → Finset ℕ} {t : ℝ}
    {A : ℕ → ℝ → Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy c.hbar 1))}
    {y : ℕ → ℝ → Amp}

/-- Price one varying label in each weighted norm, then one extra
annulus radius in the output. The column price may vanish. -/
theorem response_insertion (W : Windows)
    (hI : ∀ n, ∀ i ∈ I n, r (w.d+i) ≤ s.L n^(W.stage (s.L n)))
    (hA : ∀ᶠ n in atTop, ∀ a ∈ uIcc 0 t,
      ResponsePotential C w (I n) (s.L n) (y n a) (A n a))
    {p : ℕ → ℝ} (hp : ∀ᶠ n in atTop, 0 ≤ p n)
    (hy : ∀ m : ℕ, 2 ≤ m → ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ a ∈ uIcc 0 t,
      Amplitude (weightAmp (labelWeight m) (y n a)) ∧
      normAmp (weightAmp (labelWeight m) (y n a)) ≤ s.L n^ε * p n) :
    ResponseInsertion Ec Jc s t (p*s.R) A := by
  intro q hq a v hv
  apply ScaleColumn.of_order
  · filter_upwards [hp,s.range,hv.1] with n hn hr ha
    exact mul_nonneg (mul_nonneg hn (zero_le_one.trans hr.1)) ha
  intro m ε hε
  let δ := ε/3
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [hA,hy (m+2) (by omega) δ hδ,hv.order (m+3) hδ,hv.norm hδ,
    s.large.eventually (response_kernel_price C w W m hδ),s.range]
    with n hAn hf hGraph hNorm hK hR
  obtain ⟨hl,f,hf₀,B,he,hS,hB,hEq⟩ := hAn (q n) (hq n)
  obtain ⟨hw,hPrice⟩ := hf (q n) (hq n)
  have hEqW : weightAmp (labelWeight (m+2)) f =ᵐ[volume]
      weightAmp (labelWeight (m+2)) (y n (q n)) :=
    he.mono fun k hk => by simp only [weightAmp,hk]
  have hW := (amplitude_congr hEqW).mpr hw
  have hBound := hK (I n) (hI n) hl hf₀ hS hW B hB hR.1 hR.2 (v n) hNorm hGraph
  rw [hEq,LinearMap.smul_apply,Submodule.coe_smul_of_tower]
  apply bound_enlarge hBound
  have hD := (norm_nonneg _).trans hNorm
  have hl₀ := zero_lt_one.trans_le hl
  have hr := zero_le_one.trans hR.1
  calc
    _ ≤ s.L n^δ * (s.L n^δ * p n) * (s.L n^δ * a n * s.R n^(m+1)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((normAmp_congr hEqW).trans_le hPrice) (Real.rpow_nonneg hl₀.le _))
        (mul_nonneg hD (pow_nonneg hr _))
    _ = (s.L n^δ * s.L n^δ * s.L n^δ) * (p n * s.R n * a n) * s.R n^m := by
      rw [pow_succ]
      ring
    _ = _ := by
      rw [← Real.rpow_add hl₀, ← Real.rpow_add hl₀,show δ+δ+δ = ε by unfold δ; ring]
      rfl

end QG.Scalar.Dynamics.Einstein
