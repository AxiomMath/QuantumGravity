import QG.Scalar.Dynamics.Radiation.ThinShells.SharpBroadQuantumDetectors
import QG.Scalar.Geometry.Normalization.WeakSlope

/-! Nearby low-energy frame columns have close displacements in the selected band. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering
open Scattering.RadialRegistration (base)
open QG.Scalar.Geometry.Dirichlet (pair_sub_left)
open private annulus_indicator_valid from QG.Scalar.Fields.Newton.Spin.NewtonAnnulusStability
open private smul_amp_indicator from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingInfraredCut
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private normAmp_smul_eq from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- A detector in the selected band would separate the two frame columns
if their restricted displacement difference exceeded the stated bound. -/
theorem broad_frame_separation (c : Constants) :
    ∀ᶠ l : ℝ in atTop, ∀ {f g : Amp}, Amplitude f → Amplitude g →
      ∀ {v w : completedHilbert.E},
      boundedEnergy (base c) (l^(1/2:ℝ)) v → boundedEnergy (base c) (l^(1/2:ℝ)) w →
      ‖v‖ ≤ 2 → 3/4 ≤ ‖w‖ →
      ‖completedSectors.scaling l (completedSectors.displacement (l • f) v) -
        completedSectors.scaling l (completedSectors.displacement (l • g) w)‖ ≤ 1/2 →
      normAmp ({k : Space3 | l^(-(5/4):ℝ) ≤ frequency c k}.indicator (dilate l (f - g))) ≤
        4*l^(-1/8:ℝ) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), broad_selected_band c (K := 1) one_pos,
    broad_separation] with l hl hCount hSeparate
  intro f g hf hg v w hv hw hvNorm hwNorm hClose
  let V : Set Space3 := {k | l^(-(5/4):ℝ) ≤ frequency c k}
  change normAmp (V.indicator (dilate l (f - g))) ≤ _
  by_contra! hFar
  have hl₀ := zero_lt_one.trans_le hl
  have hV : MeasurableSet V :=
    (show Measurable (frequency c) from measurable_const.mul measurable_norm) measurableSet_Ici
  have hFixed {u : completedHilbert.E} (hu : boundedEnergy (base c) (l^(1/2:ℝ)) u) :=
    hCount (B := l) hl₀ (by rw [one_mul]) hV (fun _ hk => hk) hu
  have hFloor : (⌊l⌋₊ : ℝ) ≤ l^(3/2 : ℝ) :=
    (Nat.floor_le hl₀.le).trans (Real.self_le_rpow_of_one_le hl (by norm_num))
  let lab (a : Amp) : Amp := (l : ℂ) • dilate l a
  have hLab {a : Amp} (ha : Amplitude a) : Amplitude (lab a) :=
    amplitude_smul _ (dilate_valid hl₀ ha)
  have hMove {a : Amp} (ha : Amplitude a) (u : completedHilbert.E) :
      completedSectors.scaling l (completedSectors.displacement (l • a) u) =
        completedSectors.displacement (lab a) (completedSectors.scaling l u) := by
    have hScale := completedSectors.scaling_displacement hl₀ (amplitude_smul (l : ℂ) ha) u
    rw [dilate_smul_amp, Complex.coe_smul] at hScale
    exact hScale
  rw [hMove hf, hMove hg] at hClose
  let d := lab f - lab g
  have hd : Amplitude d := amplitude_sub (hLab hf) (hLab hg)
  have hLabDiff : d = (l : ℂ) • dilate l (f - g) := by
    funext k i
    simp only [d, lab, dilate, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub]
  have hRestriction : normAmp (V.indicator d) = l * normAmp (V.indicator (dilate l (f - g))) := by
    rw [hLabDiff, ← smul_amp_indicator,
      normAmp_smul_eq (annulus_indicator_valid hV (dilate_valid hl₀ (amplitude_sub hf hg))),
      Complex.norm_real, Real.norm_of_nonneg hl₀.le]
  have hPower : l * l^(-1/8:ℝ) = l^(7/8:ℝ) := by
    rw [mul_comm, ← Real.rpow_add_one hl₀.ne']
    norm_num
  let η := 2 * l^(7/8 : ℝ)
  have hPos := Real.rpow_pos_of_pos hl₀ (7/8 : ℝ)
  have hη : 0 < η := mul_pos (by norm_num) hPos
  have hMass : 2 * η ≤ normAmp (V.indicator d) := calc
    _ = l * (4 * l^(-1/8:ℝ)) := by
      rw [mul_left_comm l, hPower]
      unfold η
      ring
    _ ≤ _ := hRestriction ▸ mul_le_mul_of_nonneg_left hFar.le hl₀.le
  let C : Set RealFrameAmbient := {ampLp d}
  have hC : TotallyBounded C := isCompact_singleton.totallyBounded
  obtain ⟨E, hE, hRead⟩ := broad_compact_modes hV hC hη
  obtain ⟨e, he, heRead⟩ := hRead d hd (mem_singleton _) hMass
  obtain ⟨heAmp, heUnit, heBand⟩ := hE e he
  have hvScaled : ‖completedSectors.scaling l v‖ ≤ 2 := by
    rwa [(completedSectors.scaling l).norm_map]
  have hwScaled : 3/4 ≤ ‖completedSectors.scaling l w‖ := by
    rwa [(completedSectors.scaling l).norm_map]
  have hBound := hSeparate hV hFloor hFloor (hLab hf) (hLab hg) heAmp heUnit heBand
    hvScaled hwScaled (hFixed hv) (hFixed hw) hClose
  change η ≤ |(pairAmp (lab f - lab g) e).re| at heRead
  rw [pair_sub_left (hLab hf) (hLab hg) heAmp, Complex.sub_re] at heRead
  unfold η at heRead
  linarith only [hBound, heRead, hPos]

end QG.Scalar.Dynamics.Radiation
