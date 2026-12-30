import QG.Scalar.Fields.Newton.Readings.HighFreeJoint
import QG.Scalar.Dynamics.Radiation.Counting.LargeFreeLadder

/-! Exact vertical field and free-energy graph on the first free domain. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation QG.Scalar.Laboratory
open Scattering.RadialRegistration (base)
open QG.Scalar.Geometry.Dirichlet (xNorm_zero_eq_normAmp)
open private tiny_energy_scale from QG.Scalar.Dynamics.Einstein.Rotations.TinyRadial
open private softLabel_size from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftLabel
open private ordinaryStone_exists weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

/-- The gradient's vertical graph contains the free displacement field
and the supplied correction. The displaced free-energy graph therefore
uses the gradient output minus that correction. -/
theorem high_time_vertical (c : Constants) {l : ℝ} (hl : 0 < l)
    {y grad D : Amp} (hy : SmoothEnergy y) (hf : Amplitude (toAmp c y))
    (hg : Amplitude (toEnergy c grad)) (hd : Amplitude D)
    {v e p : completedHilbert.E} (he : Graph (base c).F.energy.operator v e)
    (hEq : Complex.I • toEnergy c grad =ᵐ[volume]
      Complex.I • weightAmp (fun k => c.hbar * ‖k‖) (toAmp c y) + D)
    (hP : ∀ X : Spectrum completedHilbert,
      Stone X (fun r => completedSectors.displacement (r • D)) → Graph X.operator v p) :
    let V : Unitary completedHilbert completedHilbert :=
      pulseLabFrame (base c) completedSectors l (l • toAmp c y)
    ∃ (A : OneDateLadder completedSectors (toEnergy c grad)) (q : completedHilbert.E),
      Graph A.Y.operator v q ∧
      Graph (base c).F.energy.operator (V v)
        (V ((l * xNorm 0 y^2) • v + (l⁻¹ • e + (q - p)))) := by
  intro V
  let S := completedSectors
  let E := (S.fock c.hbar).energy
  let f := toAmp c y
  let ω (k : Space3) := c.hbar * ‖k‖
  let g := Complex.I • weightAmp ω f
  have hOrder : Graph (E.power 1) v (e + v) := (powerOne E _ _).mpr he
  have hω : Measurable ω := measurable_const.mul measurable_norm
  have hUnit (k : Space3) : |ω k| ≤ 1 * (c.hbar * ‖k‖) := by
    rw [one_mul, abs_of_nonneg (mul_nonneg c.quantum.le (norm_nonneg k))]
  have hfω := broad_additive_free c hf (broad_positive_valid c hy hf 1)
  have hfω₁ := (broad_additive_weight hω zero_le_one hUnit hf (show 1 + 1 ≤ 2 by decide)
    (broad_positive_valid c hy hf 2)).1
  have hComm : weightAmp (labelWeight 1) (weightAmp ω f) =
      weightAmp ω (weightAmp (labelWeight 1) f) := by
    funext k
    exact smul_comm _ _ _
  obtain ⟨B⟩ := oneDateLadder_exists S hfω
  obtain ⟨_, _, hField⟩ := free_vertical_graph_price S c.quantum 0
  obtain ⟨u, _, hu, _, _⟩ := hField hfω (hComm.symm ▸ hfω₁) B
    (v := v) (z := e + v) (by simpa using hOrder)
  have hG : Amplitude g := amplitude_smul _ hfω
  obtain ⟨X, hX⟩ := ordinaryStone_exists S (line_valid hG l)
  have hXu := ordinary_graph_real_smul S l B.vertical hX hu
  have hScaled : Stone X (fun r => S.displacement (r • (Complex.I • weightAmp ω (l • f)))) := by
    simpa only [weightAmp_real_smul, smul_comm Complex.I l] using hX
  have hScaledAmp : Amplitude (weightAmp ω (l • f)) := by
    rw [weightAmp_real_smul]
    exact line_valid hfω l
  have hScaledAmp₁ : Amplitude (weightAmp ω (weightAmp (labelWeight 1) (l • f))) := by
    rw [weightAmp_real_smul, weightAmp_real_smul]
    exact line_valid hfω₁ l
  let T : Spectrum completedHilbert := (sharpAdditiveObservable ω hω).spectral S
  have hDiag (z z' : completedHilbert.E) :
      Graph T.operator z z' ↔ Graph E.operator z z' := by
    change Graph (((sharpAdditiveObservable ω hω).spectral S).mult freq) z z' ↔
      Graph (E.mult freq) z z'
    rw [(sharpAdditiveObservable ω hω).spectral_graph S freqMeas, S.energy_graph freqMeas]
    simp only [freeTotal_time, sharpAdditiveObservable, ω]
  have hDisplaced := (hDiag _ _).mp (uncapped_charge_displacement c.quantum S hω
    (line_valid hf l) hScaledAmp hScaledAmp hScaledAmp₁ hScaled hOrder ((hDiag v e).mpr he) hXu)
  have hMean : (pairAmp (l • f) (weightAmp ω (l • f))).re = l^2 * xNorm 0 y^2 := by
    rw [xNorm_zero_eq_normAmp]
    exact add_left_cancel (softLabel_size c hy hl.le)
  rw [hMean] at hDisplaced
  have hFree := tiny_energy_scale (x := base c) S rfl hl hDisplaced
  have hRescale : l⁻¹ • (e + l • u + (l^2 * xNorm 0 y^2) • v) =
      (l * xNorm 0 y^2) • v + (l⁻¹ • e + u) := by
    rw [smul_add, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hl.ne', one_smul,
      show l⁻¹ * (l^2 * xNorm 0 y^2) = l * xNorm 0 y^2 by field_simp]
    abel
  have hMap : l⁻¹ • V (e + l • u + (l^2 * xNorm 0 y^2) • v) =
      V ((l * xNorm 0 y^2) • v + (l⁻¹ • e + u)) := by
    rw [← hRescale]
    exact (map_smul V ((l⁻¹ : ℝ) : ℂ) _).symm
  change Graph (base c).F.energy.operator (V v)
    (l⁻¹ • V (e + l • u + (l^2 * xNorm 0 y^2) • v)) at hFree
  rw [hMap] at hFree
  obtain ⟨A⟩ := oneDateLadder_exists S hg
  obtain ⟨Y, hY⟩ := ordinaryStone_exists S hd
  have hDisp : (fun r : ℝ => S.displacement (r • (g + D))) =
      (fun r : ℝ => S.displacement (r • (Complex.I • toEnergy c grad))) := by
    funext r
    apply S.displacement_congr (line_valid (amplitude_add hG hd) r)
      (line_valid (amplitude_smul Complex.I hg) r)
    exact hEq.symm.mono fun k hk => congrArg (fun a => r • a) hk
  have hA : Stone A.Y (fun r => S.displacement (r • (g + D))) := by
    rw [hDisp]
    exact A.vertical
  refine ⟨A, u + p, ordinary_graph_add S hG hd B.vertical hY hA hu (hP Y hY), ?_⟩
  simpa only [add_sub_cancel_right] using hFree

end QG.Scalar.Fields
