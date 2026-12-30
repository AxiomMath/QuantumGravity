import QG.Scalar.Fields.Newton.Spin.HighSpinDirection
import QG.Scalar.Fields.Newton.Spin.NewtonSpinStone
import QG.Scalar.Geometry.Flow.Composition
import QG.Scalar.Geometry.Normalization.WeakSlope
import QG.Scalar.Dynamics.Radiation.SoftModes.BroadDifferential

/-! Representation of continuous one-spin functionals on the physical annulus. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering QG.Scalar.Dynamics.Radiation
open QG.Scalar.Geometry.Dirichlet (pair_sub_left)
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency
open private spinStone_weight_smul from QG.Scalar.Fields.Newton.Spin.NewtonSpinStone

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

/-- A continuous one-spin functional with a symmetric real pairing represents
a physical differential with continuity in every required amplitude norm. -/
theorem high_spin_represented (c : Constants) (j : ℕ) {u : ℝ} (hu : 0 < u)
    (I : Set ℝ) (Y : ℝ → ValidAmp → NewtonSpin 1) :
    let X := fun x : ValidAmp => newtonSpinProduct 1
      (newton_indicator_amp (trialPhysicalAnnulus_measurable c j 1) (dilate_valid hu x.2))
    (∀ x : ℝ → ValidAmp, ContinuousOn (fun s => ampLp (x s).1) I →
      ContinuousOn (fun s => Y s (x s)) I) →
    (∀ s ∈ I, ∀ x z : ValidAmp, (⟪Y s x, X z⟫_ℂ).re = (⟪Y s z, X x⟫_ℂ).re) →
    ∃ R : ℝ → ValidAmp → Amp, BroadDifferential I R ∧
      ∀ s ∈ I, ∀ x z : ValidAmp, pairAmp (R s x) z.val = (-Complex.I) * (u : ℂ)^2 * ⟪Y s x, X z⟫_ℂ := by
  intro X hContinuous hSym
  let M := max 1 (max u u⁻¹)
  obtain ⟨C, hC, hDirection⟩ := high_spin_direction c j (M := M) (le_max_left _ _)
  have hRep (y : NewtonSpin 1) :
      ∃ D : Amp, Amplitude D ∧ (∀ m, Amplitude (weightAmp (labelWeight m) D)) ∧
        (∀ m, normAmp (weightAmp (labelWeight m) D) ≤ C m * ‖y‖) ∧
        ∀ z : ValidAmp, pairAmp D z.val = ⟪y, X z⟫_ℂ := by
    have huUpper : u ≤ M := (le_max_left u u⁻¹).trans (le_max_right _ _)
    have huInv : u⁻¹ ≤ M := (le_max_right u u⁻¹).trans (le_max_right _ _)
    obtain ⟨D, hD, hWeighted, hBound, _, hPair⟩ := hDirection hu huUpper huInv y
    exact ⟨D, hD, hWeighted, hBound, fun z => hPair z.2⟩
  choose D hD hWeighted hBound hPair using hRep
  have hSub (y z : NewtonSpin 1) : D y - D z =ᵐ[volume] D (y - z) := by
    let a := D y - D z
    let b := D (y - z)
    have ha : Amplitude a := amplitude_sub (hD y) (hD z)
    have hb : Amplitude b := hD (y - z)
    have hTest (v : ValidAmp) : pairAmp a v.val = pairAmp b v.val := by
      rw [show a = D y - D z from rfl, pair_sub_left (hD y) (hD z) v.2,
        hPair y v, hPair z v, show b = D (y - z) from rfl, hPair (y - z) v, inner_sub_left]
    let v : ValidAmp := ⟨a - b, amplitude_sub ha hb⟩
    have hZero : pairAmp (a - b) (a - b) = 0 := by
      rw [pair_sub_left ha hb v.2, hTest v, sub_self]
    have hEq := Geometry.norm_eq_zero_ae v.2 (by
      change normAmp (a - b) = 0
      simp only [normAmp, hZero, Complex.zero_re, Real.sqrt_zero])
    exact hEq.mono fun k hk => sub_eq_zero.mp hk
  have hBare (y : NewtonSpin 1) : normAmp (D y) ≤ C 0 * ‖y‖ := by
    refine (normAmp_le_of_component_le (hD y) (hWeighted y 0) ?_).trans (hBound y 0)
    intro k i
    have hWeight : 1 ≤ labelWeight 0 k := by
      simp only [labelWeight, pow_zero, one_mul]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg k) _)
    change ‖D y k i‖ ≤ ‖(labelWeight 0 k : ℂ) * D y k i‖
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hWeight)]
    exact le_mul_of_one_le_left (norm_nonneg _) hWeight
  have hPlain : LipschitzWith ⟨C 0, hC 0⟩ (fun y => ampLp (D y)) := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    rw [dist_eq_norm, dist_eq_norm, ← ampLp_sub (hD y) (hD z),
      ampLp_congr (amplitude_sub (hD y) (hD z)) (hD (y - z)) (hSub y z), ampLp_norm (hD (y - z))]
    exact hBare (y - z)
  have hWeightLip (m : ℕ) : LipschitzWith ⟨C m, hC m⟩
      (fun y => ampLp (weightAmp (labelWeight m) (D y))) := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    let W := weightAmp (labelWeight m)
    have hWD : Amplitude (W (D y - D z)) := by
      change Amplitude (weightAmp (labelWeight m) (D y - D z))
      rw [weightAmp_sub]
      exact amplitude_sub (hWeighted y m) (hWeighted z m)
    have hWeq : W (D y - D z) =ᵐ[volume] W (D (y - z)) :=
      (hSub y z).mono fun k hk => by simp only [W, weightAmp, hk]
    rw [dist_eq_norm, dist_eq_norm, ← ampLp_sub (hWeighted y m) (hWeighted z m), ← weightAmp_sub,
      ampLp_congr hWD (hWeighted (y - z) m) hWeq, ampLp_norm (hWeighted (y - z) m)]
    exact hBound (y - z) m
  let a : ℂ := Complex.I * (u : ℂ)^2
  let R (s : ℝ) (x : ValidAmp) := a • D (Y s x)
  have hRPair (s : ℝ) (x z : ValidAmp) :
      pairAmp (R s x) z.val = (-Complex.I) * (u : ℂ)^2 * ⟪Y s x, X z⟫_ℂ := by
    simp only [R, a, pair_smul_left, hPair, map_mul, map_pow, Complex.conj_I, Complex.conj_ofReal]
  refine ⟨R, ⟨?_, ?_⟩, fun s _ x z => hRPair s x z⟩
  · intro x hx
    have hYx := hContinuous x hx
    refine ⟨fun s _ => amplitude_smul a (hD (Y s (x s))), ?_, ?_, ?_⟩
    · intro s _ m
      change Amplitude (weightAmp (labelWeight m) (a • D (Y s (x s))))
      rw [spinStone_weight_smul]
      exact amplitude_smul a (hWeighted (Y s (x s)) m)
    · exact ((hPlain.continuous.comp_continuousOn hYx).const_smul a).congr
        fun s _ => ampLp_smul a (hD (Y s (x s)))
    · intro m
      refine (((hWeightLip m).continuous.comp_continuousOn hYx).const_smul a).congr fun s _ => ?_
      change ampLp (weightAmp (labelWeight m) (a • D (Y s (x s)))) =
        a • ampLp (weightAmp (labelWeight m) (D (Y s (x s))))
      rw [spinStone_weight_smul, ampLp_smul a (hWeighted (Y s (x s)) m)]
  · intro s hs x z
    have hIm (w : ℂ) : ((-Complex.I) * (u : ℂ)^2 * w).im = -(u^2 * w.re) := by
      rw [← Complex.ofReal_pow, mul_assoc]
      simp only [Complex.mul_im, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, sub_zero,
        neg_one_mul, zero_add]
    simp only [← pair_conj (R s x) z.val, ← pair_conj (R s z) x.val, Complex.conj_im,
      hRPair, hIm, hSym s hs x z]

end QG.Scalar.Fields
