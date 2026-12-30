import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationWick
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationAdd

/-! The actual gated calibration entry and the energy compression
share one polynomial, including its constant and linear terms. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows)
open private width_pos from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationGateBounds
open private BandKernel.pairedPrice from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationDyadPrice
open scoped Classical InnerProductSpace ComplexConjugate
set_option maxRecDepth 8192
open private high_raw_band_mono from QG.Scalar.Fields.Newton.Spin.HighRawStage

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

variable {c : Constants} {W : Windows} {j j' d : ℕ} {start D : ℝ}

local notation "S" => completedSectors
local notation "J" => completedSectors.jointEnergy c.hbar 1
local notation "Core" => movingEnergyCore J
local notation "EndJ" => Module.End ℂ Core

variable {l : ℝ} {f : ℝ → Amp} {B : ℕ → ℝ}
    {G X : Op completedHilbert} {t : Amp → ℝ}

/-- The enlarged radius is used with unit cutoff parameter in the
energy compression. Its product with the mass dominates L. -/
def orbitCalibrationRadius (c : Constants) (j d : ℕ) : ℝ :=
  (((j:ℝ)+1)^34/c.mass) * (2:ℝ)^d

def OrbitCalibrationRow (c : Constants) (j d : ℕ) (l : ℝ) (f : ℝ → Amp)
    (G X : Op completedHilbert) (t : Amp → ℝ) (B : ℕ → ℝ) : Prop :=
  ∃ (T Z : Op completedHilbert)
      (A : ℕ → ℝ → Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy c.hbar 1))),
    OrbitRawJet c 1 l (orbitCalibrationRadius c j d) f T t B A ∧ ‖Z‖ ≤ B 0 ∧
    X = ((2:ℝ)^d)^2 • (G * Z * G) ∧
    ∀ s, let V := (completedSectors.displacement (l • f s)).trans (completedSectors.scaling l)
      ∀ v : movingEnergyCore (completedSectors.jointEnergy c.hbar 1),
        G (Z (V v.val)) = G (V ((∑ q ∈ Finset.range 8, ((l⁻¹:ℝ):ℂ)^q • A q s) v).val)

theorem OrbitCalibrationRow.add {Y : Op completedHilbert} {u : Amp → ℝ} {C : ℕ → ℝ}
    (h : OrbitCalibrationRow c j d l f G X t B)
    (g : OrbitCalibrationRow c j d l f G Y u C) :
    OrbitCalibrationRow c j d l f G (X+Y) (t+u) (B+C) := by
  obtain ⟨T,Z,A,hT,hZ,hX,hAct⟩ := h
  obtain ⟨U,Z',A',hU,hZ',hY,hAct'⟩ := g
  refine ⟨T+U,Z+Z',A+A',hT.add hU,(norm_add_le _ _).trans (add_le_add hZ hZ'),?_,?_⟩
  · rw [hX,hY,mul_add,add_mul,smul_add]
  · intro s V v
    simp only [Pi.add_apply,smul_add,Finset.sum_add_distrib,add_apply,LinearMap.add_apply,
      Submodule.coe_add,map_add]
    rw [hAct s v,hAct' s v]

theorem OrbitCalibrationRow.nil : OrbitCalibrationRow c j d l f G 0 0 (fun _ => 7) := by
  refine ⟨0,0,0,OrbitRawJet.zeroJet,by norm_num,by simp,?_⟩
  intro s V v
  simp

/-- Priced before the scales, the gates, or the amplitude curve. -/
theorem orbit_calibration_row (P : BandKernel c j) :
    ∃ B : ℕ → ℝ, (∀ p, 1 ≤ B p) ∧ ∀ {W : Windows} {d : ℕ},
      W.stage (2^d) = j → Late c W d → ∀ start D : ℝ,
      ∀ {l : ℝ}, 1 ≤ l → l/(2:ℝ)^d ≤ ((j:ℝ)+1)^34 → (l/(2:ℝ)^d)⁻¹ ≤ ((j:ℝ)+1)^34 →
      ∀ {f : ℝ → Amp}, (∀ s, Amplitude (f s)) →
        (∀ s m, Amplitude (weightAmp (labelWeight m) (f s))) →
        Continuous (fun s => ampLp (f s)) → (∀ s, Amplitude (toEnergy c (f s))) →
        (∀ s, normAmp (toEnergy c (f s))^2 ≤ 1) →
      let G := gate (base c) W start D d
      OrbitCalibrationRow c j d l f G (((2:ℝ)^d)^2 • (G * P.lab (base c) d * G))
        (orbitCalibrationValue P l (2^d)) B := by
  obtain ⟨j',hAnn⟩ := orbit_calibration_annulus c j
  have hMass : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  let a := ((j:ℝ)+1)^34/c.mass
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨C,_,hEnergy⟩ := orbit_calibration_energy P j' ha
  obtain ⟨K,hK,wick⟩ := orbit_calibration_wick P hAnn
  let B := fun p => max (K p) (max C (BandKernel.pairedPrice P))
  have hKB (p) : K p ≤ B p := le_max_left _ _
  have hB (p) := (hK p).trans (hKB p)
  refine ⟨B,fun p => (by norm_num : (1:ℝ) ≤ 7).trans (hB p),?_⟩
  intro W d hj hd start D l hl h₁ h₂ f hf hw hc he hCap G
  subst j
  obtain ⟨Z,hZ,hLab,hProj⟩ := orbit_calibration_project start D hd P hAnn
  obtain ⟨U,hU,hAux⟩ := hEnergy d
  obtain ⟨A,hA,hZero,hAt⟩ := wick hl (scale_ge_one d) h₁ h₂ hf hw hc he hCap
  let E := (completedSectors.fock c.hbar).energy
  let R := orbitCalibrationRadius c (W.stage (2^d)) d
  let cap := E.P (Iic (c.mass*(4*1*R)))
  have hAux' : OrbitSpinProjection c (2^d) j' (orbitCalibrationSpin P) cap U := by
    dsimp only [cap,R,orbitCalibrationRadius]
    rw [mul_one,← mul_assoc (4:ℝ)]
    exact hAux
  refine ⟨cap * U * cap,Z,A,?_,hZ.trans ((le_max_right _ _).trans (le_max_right _ _)),
    congrArg (fun Y : Op completedHilbert => ((2:ℝ)^d)^2 • Y) hLab,
    fun s => (hAt s).2.2.2 G Z hProj⟩
  refine ⟨hB 0,fun q => high_raw_band_mono (hA q) (hKB 0) (hKB 0),hZero,
    fun s => (hAt s).1.trans (hKB 0),fun s => (hAt s).2.1,?_,?_⟩
  · intro s
    obtain ⟨g,hLine,hLabel⟩ := (hAt s).2.2.1
    exact ⟨g,hLine.mono (hKB 321),fun p => (hLabel p).trans (hKB p)⟩
  · exact ⟨U,hU.trans ((le_max_left _ _).trans (le_max_right _ _)),rfl,
      fun s => (hAt s).2.2.2 cap U hAux'⟩

end QG.Scalar.Dynamics.Einstein
