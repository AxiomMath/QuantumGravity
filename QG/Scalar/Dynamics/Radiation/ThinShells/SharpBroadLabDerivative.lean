import QG.Scalar.Dynamics.Radiation.ThinShells.SharpBroadWeightDilate
import QG.Scalar.Dynamics.Radiation.ThinShells.SharpBroadSpeedDilate
import QG.Scalar.Dynamics.Einstein.Opening.OpeningSpeedSupport

/-! The retained opening derivative in laboratory coordinates. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- Fixed dilation transports the weighted derivative to the scale-one
opening speed and carries the order-two norm bound into laboratory coordinates. -/
theorem broad_lab_derivative {c : Constants} {N : ℕ} (C : WickVertexCubeFamily N)
    (w : SplittingWindows N c) (δ a : ℝ) (j : ℕ) (M T : Finset ℕ) {l : ℝ} (hl : 1 ≤ l)
    {f : ℝ → Amp} (hv : ∀ t, Amplitude (f t))
    (hw : ∀ t m, Amplitude (weightAmp (labelWeight m) (f t))) (t : ℝ)
    (hB : normAmp (weightAmp (labelWeight 2) (f t)) ≤ 1)
    (hd : HasDerivAt (fun s => ampLp (weightAmp (labelWeight 2) (l • f s)))
      (ampLp (weightAmp (labelWeight 2) (openingSpeed C w δ a j M T hl (hv t)))) t) :
    let y (s : ℝ) := dilate l (l • f s)
    let hy (s : ℝ) : Amplitude (y s) := dilate_valid (zero_lt_one.trans_le hl) (line_valid (hv s) l)
    (∀ s m, Amplitude (weightAmp (labelWeight m) (y s))) ∧
      normAmp (weightAmp (labelWeight 2) (y t)) ≤ l^(3/4 : ℝ)*l ∧
      HasDerivAt (fun s => ampLp (weightAmp (labelWeight 2) (y s)))
        (ampLp (weightAmp (labelWeight 2)
          (openingSpeed C w δ a j M T (L := 1) le_rfl (hy t)))) t := by
  intro y hy
  have hl₀ := zero_lt_one.trans_le hl
  choose D hD hMap using fun m : ℕ => broad_weight_dilate hl m
  have hScaled (s : ℝ) (m : ℕ) : Amplitude (weightAmp (labelWeight m) (l • f s)) := by
    rw [weightAmp_real_smul]
    exact line_valid (hw s m) l
  have hRead (s : ℝ) (m : ℕ) : Amplitude (weightAmp (labelWeight m) (y s)) ∧
      D m (ampLp (weightAmp (labelWeight m) (l • f s))) = ampLp (weightAmp (labelWeight m) (y s)) :=
    hMap m (line_valid (hv s) l) (hScaled s m)
  refine ⟨fun s m => (hRead s m).1, ?_, ?_⟩
  · rw [← ampLp_norm (hRead t 2).1, ← (hRead t 2).2]
    refine ((D 2).le_of_opNorm_le (hD 2) _).trans ?_
    rw [ampLp_norm (hScaled t 2), weightAmp_real_smul, normAmp_real_smul _ (hw t 2), abs_of_pos hl₀]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hB hl₀.le).trans_eq (mul_one l)) (Real.rpow_nonneg hl₀.le _)
  · let v := openingSpeed C w δ a j M T hl (hv t)
    have hSupport := opening_speed_support C w δ a j M T hl (hv t) (hw t)
    have hSpeed : dilate l v = openingSpeed C w δ a j M T (L := 1) le_rfl (hy t) :=
      broad_speed_dilate C w δ a j M T hl (hv t)
    have hReadSpeed := (hMap 2 hSupport.1 (hSupport.2.1 2)).2
    rw [hSpeed] at hReadSpeed
    have hComp := (D 2).hasFDerivAt.comp_hasDerivAt t hd
    change HasDerivAt (fun s => D 2 (ampLp (weightAmp (labelWeight 2) (l • f s))))
      (D 2 (ampLp (weightAmp (labelWeight 2) v))) t at hComp
    have hPath : (fun s => D 2 (ampLp (weightAmp (labelWeight 2) (l • f s)))) =
        fun s => ampLp (weightAmp (labelWeight 2) (y s)) :=
      funext fun s => (hRead s 2).2
    rwa [hPath, hReadSpeed] at hComp

end QG.Scalar.Dynamics.Radiation
