import QG.Scalar.Laboratory.Communication.WorkingSpace.ScaleWeyl
import QG.Scalar.Laboratory.Communication.WorkingSpace.AxisWeight

/-! Stage prices and comparisons for a single phase-space plane. -/

noncomputable section

open Filter

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Approximation Fields
open private real_smul_amp from QG.Scalar.Fields.Operators.ShiftPlane
open private dilate_add_amp dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

set_option autoImplicit false

private theorem singlePlane_valid {q p : Amp} (hq : Amplitude q) (hp : Amplitude p)
    (z : PhaseSpace 1) :
    Amplitude (planeAmp (fun _ : Fin 1 => q) (fun _ : Fin 1 => p) z) := by
  simpa only [planeAmp, Fin.sum_univ_one] using
    amplitude_add (line_valid hq (z.fst 0)) (line_valid hp (z.snd 0))

private theorem singlePlane_dilate (L : ℝ) (q p : Amp) (z : PhaseSpace 1) :
    dilate L (planeAmp (fun _ : Fin 1 => q) (fun _ : Fin 1 => p) z) =
      planeAmp (fun _ : Fin 1 => dilate L q) (fun _ : Fin 1 => dilate L p) z := by
  simp only [planeAmp, Fin.sum_univ_one, real_smul_amp, dilate_add_amp, dilate_smul_amp]

private theorem singlePlane_sub (q' p' q p : Amp) (z : PhaseSpace 1) :
    planeAmp (fun _ : Fin 1 => q') (fun _ : Fin 1 => p') z -
      planeAmp (fun _ : Fin 1 => q) (fun _ : Fin 1 => p) z =
    planeAmp (fun _ : Fin 1 => q' - q) (fun _ : Fin 1 => p' - p) z := by
  simp only [planeAmp, Fin.sum_univ_one, smul_sub]
  abel

private theorem singlePlane_budget {q p : Amp} (hq : WeightedLabel q) (hp : WeightedLabel p)
    (m : ℕ) {M : ℝ}
    (hqn : normAmp (weightAmp (labelWeight m) q) ≤ M/2)
    (hpn : normAmp (weightAmp (labelWeight m) p) ≤ M/2) (z : PhaseSpace 1) :
    normAmp (weightAmp (labelWeight m)
      (planeAmp (fun _ : Fin 1 => q) (fun _ : Fin 1 => p) z)) ≤ M * (1 + ‖z‖) := by
  have hq0 : 0 ≤ normAmp (weightAmp (labelWeight m) q) := Real.sqrt_nonneg _
  have hM : 0 ≤ M := by linarith only [hq0, hqn]
  calc
    _ ≤ ‖z‖ * (normAmp (weightAmp (labelWeight m) q) + normAmp (weightAmp (labelWeight m) p)) :=
      (axisPlane_weightedAmp (labelWeight m) (hq m) (hp m) z).2
    _ ≤ ‖z‖ * M := mul_le_mul_of_nonneg_left (by linarith only [hqn, hpn]) (norm_nonneg _)
    _ ≤ _ := by
      rw [mul_comm ‖z‖ M]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hM

/-- The stage Weyl prices on one plane need only the weights of its
two axes. The physical labels are synthesized after dilation. -/
theorem eventually_plane_prices {c : Constants} (x : Realized c) (A : Shear c)
    (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (w : Field x) (m : ℕ) :
    ∃ d : ℕ, ∀ᶠ j : ℕ in atTop, ∀ {q p : Amp},
      Amplitude q → Amplitude p → WeightedLabel q → WeightedLabel p →
      normAmp (weightAmp (labelWeight (2*m+3)) q) ≤ (j : ℝ)/2 →
      normAmp (weightAmp (labelWeight (2*m+3)) p) ≤ (j : ℝ)/2 →
      ∀ z : PhaseSpace 1,
      RowPrice (physicalSpectrum x S) m m ((j : ℝ)^d * (1+‖z‖)^(7*m))
        (unitaryOp (w.W (planeAmp (fun _ : Fin 1 => dilate (physicalS j) q)
          (fun _ : Fin 1 => dilate (physicalS j) p) z))) ∧
      RowPrice (S.jointEnergy c.hbar 1) m m ((j : ℝ)^d * (1+‖z‖)^(7*m))
        (unitaryOp (S.displacement (planeAmp (fun _ : Fin 1 => q) (fun _ : Fin 1 => p) z))) := by
  obtain ⟨d, hd⟩ := eventually_weyl_prices x A S B hx w m
  refine ⟨d, hd.mono ?_⟩
  intro j h q p hq hp hqW hpW hqn hpn z
  have hW : WeightedLabel (planeAmp (fun _ : Fin 1 => q) (fun _ : Fin 1 => p) z) :=
    fun t => (axisPlane_weightedAmp (labelWeight t) (hqW t) (hpW t) z).1
  simpa only [singlePlane_dilate] using h ‖z‖ (norm_nonneg _) _
    (singlePlane_valid hq hp z) hW (singlePlane_budget hqW hpW _ hqn hpn z)

/-- One rapid error compares the corrected and reference physical planes
and also compares the corrected plane to the original ordinary plane. -/
theorem eventually_plane_differences {c : Constants} (x : Realized c) (A : Shear c)
    (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B) (w : Field x) :
    ∃ δ : ℕ → ℝ, RapidError δ ∧ ∀ᶠ j : ℕ in atTop, 0 ≤ δ j ∧
      ∀ {q' p' q p : Amp}, Amplitude q' → Amplitude p' → Amplitude q → Amplitude p →
        WeightedLabel q' → WeightedLabel p' → WeightedLabel q → WeightedLabel p →
        normAmp (weightAmp (labelWeight 5) q) ≤ (j : ℝ)/2 →
        normAmp (weightAmp (labelWeight 5) p) ≤ (j : ℝ)/2 →
        normAmp (weightAmp (labelWeight 3) (q'-q)) ≤ (physicalS j)⁻¹ →
        normAmp (weightAmp (labelWeight 3) (p'-p)) ≤ (physicalS j)⁻¹ →
        ∀ z : PhaseSpace 1,
        RowDifference (physicalSpectrum x S) (LinearIsometryEquiv.refl ℂ x.H.E) 1
          (δ j * (1+‖z‖)^7)
          (unitaryOp (w.W (planeAmp (fun _ : Fin 1 => dilate (physicalS j) q')
            (fun _ : Fin 1 => dilate (physicalS j) p') z)))
          (unitaryOp (w.W (planeAmp (fun _ : Fin 1 => dilate (physicalS j) q)
            (fun _ : Fin 1 => dilate (physicalS j) p) z))) ∧
        RowDifference (S.jointEnergy c.hbar 1) ((S.scaling (physicalS j)).trans x.J) 1
          (δ j * (1+‖z‖)^7)
          (unitaryOp (w.W (planeAmp (fun _ : Fin 1 => dilate (physicalS j) q')
            (fun _ : Fin 1 => dilate (physicalS j) p') z)))
          (unitaryOp (S.displacement (planeAmp (fun _ : Fin 1 => q) (fun _ : Fin 1 => p) z))) := by
  obtain ⟨δ, hRapid, hδ⟩ := eventually_weyl_differences x A S B hx w
  refine ⟨δ, hRapid, hδ.mono ?_⟩
  rintro j ⟨hNonneg, h⟩
  refine ⟨hNonneg, ?_⟩
  intro q' p' q p hq' hp' hq hp hq'W hp'W hqW hpW hqn hpn hqdiff hpdiff z
  have hW' : WeightedLabel (planeAmp (fun _ : Fin 1 => q') (fun _ : Fin 1 => p') z) :=
    fun t => (axisPlane_weightedAmp (labelWeight t) (hq'W t) (hp'W t) z).1
  have hW : WeightedLabel (planeAmp (fun _ : Fin 1 => q) (fun _ : Fin 1 => p) z) :=
    fun t => (axisPlane_weightedAmp (labelWeight t) (hqW t) (hpW t) z).1
  have hqSub : WeightedLabel (q'-q) := by
    simpa only [sub_eq_add_neg, neg_one_smul] using hq'W.add (hqW.smul (-1 : ℂ))
  have hpSub : WeightedLabel (p'-p) := by
    simpa only [sub_eq_add_neg, neg_one_smul] using hp'W.add (hpW.smul (-1 : ℂ))
  have hqN : normAmp (weightAmp (labelWeight 3) (q'-q)) ≤ (2 * (physicalS j)⁻¹)/2 := by
    linarith only [hqdiff]
  have hpN : normAmp (weightAmp (labelWeight 3) (p'-p)) ≤ (2 * (physicalS j)⁻¹)/2 := by
    linarith only [hpdiff]
  have hSub : normAmp (weightAmp (labelWeight 3)
      (planeAmp (fun _ : Fin 1 => q') (fun _ : Fin 1 => p') z -
        planeAmp (fun _ : Fin 1 => q) (fun _ : Fin 1 => p) z)) ≤
      2 * (physicalS j)⁻¹ * (1+‖z‖) := by
    rw [singlePlane_sub]
    exact singlePlane_budget hqSub hpSub 3 hqN hpN z
  simpa only [singlePlane_dilate] using h ‖z‖ (norm_nonneg _) _ _
    (singlePlane_valid hq' hp' z) (singlePlane_valid hq hp z) hW' hW
    (singlePlane_budget hqW hpW 5 hqn hpn z) hSub

end QG.Scalar.Measurements.Laboratory
