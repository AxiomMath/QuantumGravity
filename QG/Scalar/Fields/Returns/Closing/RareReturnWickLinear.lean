import QG.Scalar.Fields.Returns.Closing.RareReturnWickControl
import QG.Spectral.Displacement

/-! Graph costs for the ordinary displacement from the shifted Wick quadratic. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Boson.WickForm

open ScalarModel Recognition QG.Spectral Removal
open private riesz riesz_apply from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit

/-- The centered linear Wick form is the ordinary displacement with the
Riesz label in its graph estimates. -/
theorem linear_graphControl {H : Hilbert} {h : ℝ} (S : Sectors H) (hh : 0 < h) :
    ∃ C : ℕ → ℝ, (∀ m, 0 < C m) ∧ ∀ (B : WhiteBasis) (P : WickForm),
      P.B = 0 → P.r = 0 →
      (∀ m, Amplitude (weightAmp (labelWeight (m+1)) (configuration (P.drift 1)))) →
      P.GraphControl S B (S.fock h).energy
        (fun m => C m * normAmp (weightAmp (labelWeight (m+1)) (configuration (P.drift 1)))) := by
  let E := (S.fock h).energy
  let G := graphInverse E
  have hE := S.energyScale hh
  obtain ⟨s, hs, hw⟩ := hE.inverse
  choose C hC hReal using fun m => realizes_linear S hh hs G (graphInverse_self hE.nonnegative) hw m
  refine ⟨C, hC, ?_⟩
  intro B P hB hr hWeight m
  let f := configuration (P.drift 1)
  refine extend_realization (X := P.stoneSpectrum S B) hh hE.nonnegative (hE.core zero_le_one)
    (hReal m f (config_valid _) (hWeight m)) ?_
  intro v
  obtain ⟨y, hy, hCoeff⟩ := P.coherent_graph S B v
  refine ⟨y, hy, fun u => ?_⟩
  have hPair : pairAmp (configuration u) f - pairAmp f (configuration v) = (P.L (v-u) : ℂ) := by
    let q : realFrameSpace := riesz P.L
    have hq (z : realFrameSpace) : ⟪q,z⟫_ℝ = P.L z :=
      riesz_apply (P.L : realFrameSpace →L[ℝ] ℝ) z
    have hf : f = configuration ((-1 : ℝ) • q) := rfl
    rw [hf, config_pair, config_pair, ← Complex.ofReal_sub]
    apply congrArg Complex.ofReal
    calc
      _ = (-1 : ℝ) * ⟪u,q⟫_ℝ - (-1 : ℝ) * ⟪q,v⟫_ℝ :=
        congrArg₂ (· - ·) (real_inner_smul_right u q (-1)) (real_inner_smul_left q v (-1))
      _ = P.L (v-u) := by
        rw [real_inner_comm q u, hq, hq, map_sub]
        ring
  rw [hCoeff, hPair]
  simp only [hB, hr, zero_apply, Complex.ofReal_zero, zero_sub, sub_zero, neg_mul]

/-- The change of a Wick action on a signed segment costs one graph order.
The estimate is on the maximal graph and does not require a smooth input. -/
theorem GraphControl.action_sub_bound {H : Hilbert} {S : Sectors H} {B : WhiteBasis}
    {P : WickForm} {E : Spectrum H} {K : ℕ → ℝ} (h : P.GraphControl S B E K)
    (hE : E.nonnegative) (m : ℕ) (t : ℝ) {v u : H.E}
    (hu : Graph (E.power ((m+1 : ℕ) : ℝ)) v u) :
    E.graphBound m (P.action S B t v - v) (|t| * Real.exp (K m * |t|) * K m * ‖u‖) := by
  obtain ⟨T, _, _, _, _, _, hT, _⟩ := h 0
  have hle : (1 : ℝ) ≤ ((m+1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 m
  obtain ⟨u₁, hu₁, _⟩ := powerMono hE hle hu
  let y := T u₁
  have hy : Graph (P.stoneSpectrum S B).operator v y := by
    have hv := (graphInverse_iff hE 1 v u₁).mp (by simpa only [Nat.cast_one] using hu₁)
    rw [hv]
    exact hT u₁
  obtain ⟨z, hz, hn⟩ := h.insert_bound hE m hu hy
  apply graphBound_of_displacementPowerCuts E hE (Nat.cast_nonneg m)
  intro n _
  let D := displacementPowerCut E m n
  let date (s : ℝ) := t*s
  let w (s : ℝ) := D (P.action S B (date s) v)
  let dw (s : ℝ) := D (t • (Complex.I • P.action S B (date s) y))
  have hDate (s : ℝ) : HasDerivAt date t s := by simpa [date] using (hasDerivAt_id s).const_mul t
  have hDer (s : ℝ) : HasDerivAt w (dw s) s :=
    Cutoffs.fixedDerivative D ((stoneAlong (P.stone_action S B) hy (date s)).2.scomp s (hDate s))
  have hNorm (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      ‖dw s‖ ≤ |t| * Real.exp (K m * |t|) * K m * ‖u‖ := by
    obtain ⟨z', hz', hzN⟩ := h.action_bound hE m (date s) hz
    have hTime : |date s| ≤ |t| := by
      change |t*s| ≤ |t|
      rw [abs_mul, abs_of_nonneg hs.1]
      exact mul_le_of_le_one_right (abs_nonneg _) hs.2
    dsimp only [dw]
    rw [map_real_smul D D.continuous, map_smul, norm_smul, norm_smul, Complex.norm_I, one_mul,
      Real.norm_eq_abs]
    have hb := displacementPowerCut_norm_le E hE (Nat.cast_nonneg m) n hz'
    calc
      _ ≤ |t| * (Real.exp (K m * |date s|) * ‖z‖) :=
        mul_le_mul_of_nonneg_left (hb.trans hzN) (abs_nonneg _)
      _ ≤ |t| * (Real.exp (K m * |t|) * (K m * ‖u‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hTime (h.nonneg m))) hn
          (norm_nonneg _) (Real.exp_nonneg _)) (abs_nonneg _)
      _ = _ := by ring
  have hL := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := w) (f' := dw)
    (fun s _ => (hDer s).hasDerivWithinAt) (fun s hs => hNorm s ⟨hs.1, hs.2.le⟩)
  simpa only [w, date, mul_zero, mul_one, P.action_zero, ← map_sub] using hL

end QG.Boson.WickForm
