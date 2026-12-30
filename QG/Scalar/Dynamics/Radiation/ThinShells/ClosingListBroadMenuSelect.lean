import QG.Scalar.Dynamics.Radiation.ThinShells.ClosingListBroadMenuIndices
import QG.Scalar.Dynamics.Radiation.ThinShells.ClosingListBroadCompactWeight
import QG.Scalar.Dynamics.Radiation.ThinShells.ClosingListBroadCompactDilate
import QG.Scalar.Dynamics.Radiation.ThinShells.ClosingListBroadCompactFlight
import QG.Scalar.Dynamics.Radiation.ThinShells.SharpBroadWeightDilate

/-! Totally bounded menus for the incident labels at each meeting index. -/

noncomputable section

open Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields
open private square_weight_smul from QG.Scalar.Fields.Probes.Moments.ResponseSquareConjugation

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- At a fixed meeting index, finitely many weighted laboratory sets suffice
to control the undilated incident labels. -/
theorem broad_menu_select (c : Constants) (C : ℕ → Set RealFrameAmbient)
    (hC : ∀ n, TotallyBounded (C n)) :
    ∃ A : ℕ → Set RealFrameAmbient, (∀ j, TotallyBounded (A j)) ∧
      ∀ {l : ℝ}, 1 ≤ l → ∀ {j : ℕ}, l^(99/100:ℝ)/8 ≤ c.mass*r j →
        ∀ {f : Amp}, Amplitude f → Amplitude (weightAmp (labelWeight 2) f) →
          ampLp (weightAmp (labelWeight 2) (dilate l (l • f))) ∈ C ⌈l⌉₊ → ampLp f ∈ A j := by
  obtain ⟨N, hN⟩ := broad_menu_limits c
  let K (j : ℕ) : Set RealFrameAmbient := ⋃ n ∈ Iic (N j), C n
  have hK (j : ℕ) : TotallyBounded (K j) :=
    (totallyBounded_biUnion (finite_Iic (N j))).mpr fun n _ => hC n
  let U (j : ℕ) : Set RealFrameAmbient := {u | ∃ f : Amp, Amplitude f ∧
    Amplitude (weightAmp (labelWeight 2) f) ∧ ampLp (weightAmp (labelWeight 2) f) ∈ K j ∧
    ampLp f = u}
  let a (j : ℕ) : ℝ := (1 + (N j : ℝ))⁻¹
  have ha (j : ℕ) : 0 < a j := by dsimp [a]; positivity
  let V (j : ℕ) : Set RealFrameAmbient := {u | ∃ l ∈ Icc (a j) 1, ∃ f : Amp,
    Amplitude f ∧ ampLp f ∈ U j ∧ ampLp (dilate l f) = u}
  let A (j : ℕ) : Set RealFrameAmbient := {u | ∃ s ∈ Icc (-1:ℝ) 1, ∃ f : Amp,
    Amplitude f ∧ ampLp f ∈ V j ∧ ampLp (s • f) = u}
  have hV (j : ℕ) : TotallyBounded (V j) :=
    broad_compact_dilate (broad_compact_unweight (hK j)) (ha j)
  refine ⟨A, fun j => broad_compact_smul (hV j) 1, ?_⟩
  intro l hl j hj f hf hfWeight hMem
  have hl₀ := zero_lt_one.trans_le hl
  have hIndex := hN hl hj
  have hUpper : l ≤ 1 + (N j : ℝ) :=
    (Nat.le_ceil l).trans ((Nat.cast_le.mpr hIndex).trans (le_add_of_nonneg_left zero_le_one))
  have hInverse : l⁻¹ ∈ Icc (a j) 1 :=
    ⟨inv_anti₀ hl₀ hUpper, inv_le_one_of_one_le₀ hl⟩
  let g := dilate l (l • f)
  have hfScaled : Amplitude (l • f) := line_valid hf l
  have hfScaledWeight : Amplitude (weightAmp (labelWeight 2) (l • f)) := by
    change Amplitude (weightAmp (labelWeight 2) ((l : ℂ) • f))
    rw [square_weight_smul]
    exact amplitude_smul _ hfWeight
  have hg : Amplitude g := dilate_valid hl₀ hfScaled
  obtain ⟨_, _, hWeighted⟩ := broad_weight_dilate hl 2
  have hgWeight : Amplitude (weightAmp (labelWeight 2) g) := (hWeighted hfScaled hfScaledWeight).1
  have hgK : ampLp (weightAmp (labelWeight 2) g) ∈ K j :=
    mem_iUnion₂.mpr ⟨⌈l⌉₊, hIndex, hMem⟩
  have hgU : ampLp g ∈ U j := ⟨g, hg, hgWeight, hgK, rfl⟩
  have hUndo : dilate l⁻¹ g = l • f := by
    simpa only [g, inv_inv] using dilate_inverse (inv_pos.mpr hl₀) (l • f)
  have hfV : ampLp (l • f) ∈ V j :=
    ⟨l⁻¹, hInverse, g, hg, hgU, congrArg ampLp hUndo⟩
  refine ⟨l⁻¹, ⟨(by norm_num : (-1:ℝ) ≤ 0).trans (inv_nonneg.mpr hl₀.le), hInverse.2⟩,
    l • f, hfScaled, hfV, ?_⟩
  rw [smul_smul, inv_mul_cancel₀ hl₀.ne', one_smul]

end QG.Scalar.Dynamics.Radiation
