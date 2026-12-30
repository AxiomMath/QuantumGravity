import QG.Scalar.Fields.Probes.Moments.ResponseSquareHalfEnergy
import QG.Scalar.Integration.Propagation.RegisteredComovingAbsorption
import QG.Scalar.Integration.Propagation.RegisteredComovingQuadratic
import QG.Scalar.Dynamics.Einstein.MarkedWords.CutStone
import QG.Scalar.Dynamics.Einstein.MarkedWords.Transport
import QG.Scalar.Laboratory.Communication.Probes.PlanePrice

/-! The actual generator on comoving columns with controlled free-energy powers. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open QG.Scalar.Integration.RegisteredQuiet (scaleCost)
open QG.Scalar.Dynamics.Einstein (cutEntry cut_stone_of_quadratic)
open QG.Scalar.Measurements.Laboratory.PlanePrice (bound_add bound_enlarge bound_smul)
open private scaleCost_pow_eventually_le from QG.Scalar.Integration.Propagation.RegisteredComovingAbsorption
open private weightAmp_real_smul from QG.Scalar.Integration.Propagation.RegisteredComovingQuadratic
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The ordinary half-power estimate and the suppressed quadratic correction
give the same order of growth on columns with a controlled free-energy radius. -/
theorem response_comoving_generator {c : Constants} {x : Realized c} (w : Field x)
    {A : Shear c} {S : Sectors x.H} {B : WhiteBasis}
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar) (z : Label) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ t : ℝ, ∀ {R M : ℝ}, 1 ≤ R → R ≤ L → 0 ≤ M →
      ∀ {v : x.H.E},
      x.F.energy.graphBound ((m : ℝ) + 1/2) v (R^((m : ℝ) + 1/2) * M) →
      x.F.energy.graphBound (m+1 : ℕ) v (R^(m+1) * M) →
      ∃ a, Graph (w.Φ (t • dilate L (amplitude c.hbar z))).operator
        (cutEntry x L v) (cutEntry x L a) ∧
        x.F.energy.graphBound m a (C * |t| * Real.sqrt R * R^m * M) := by
  let f := amplitude c.hbar z
  let E := (S.fock c.hbar).energy
  let τ : ℝ := -1 / c.hbar
  let n := 2*(m+2)
  have hScale := S.energyScale c.quantum
  have hE := hScale.nonnegative
  have hf : Amplitude f := amplitude_valid c.quantum z
  have hfW (j : ℕ) : Amplitude (weightAmp (labelWeight j) f) :=
    weighted_amplitude_valid j c.quantum z
  have hStone : Stone (w.freeΦ f) (fun t => S.displacement (t • f)) := by
    have h := w.ordinary f hf
    rw [hF] at h
    exact h
  obtain ⟨D, hD, hLinear⟩ := response_ordinary_half_energy_lift (c := c) S m
  obtain ⟨K, hK, hQuadratic⟩ := QG.Scalar.Integration.RegisteredQuiet.quadratic_graphControl A S hScale
  let F := D * normAmp (weightAmp (labelWeight m) f)
  let G := |τ| * K m * normAmp (weightAmp (labelWeight n) f)
  have hF₀ : 0 ≤ F := mul_nonneg hD.le (Real.sqrt_nonneg _)
  have hG₀ : 0 ≤ G := mul_nonneg (mul_nonneg (abs_nonneg _) (hK m).le) (Real.sqrt_nonneg _)
  have hLog : ∀ᶠ L : ℝ in atTop, scaleCost L ^ n ≤ Real.sqrt L := by
    simpa only [mul_one, one_mul, Real.sqrt_eq_rpow] using
      scaleCost_pow_eventually_le one_pos (by norm_num : (0 : ℝ) < 1/2) one_pos n
  refine ⟨F + G, add_nonneg hF₀ hG₀, ?_⟩
  filter_upwards [hLog] with L hLogL
  intro t R M hR hRL hM v hHalf hFull
  have hR₀ := zero_le_one.trans hR
  have hRpos := zero_lt_one.trans_le hR
  have hL₀ := hRpos.trans_le hRL
  let P := Real.sqrt R * R^m * M
  have hPower : R^((m : ℝ) + 1/2) = Real.sqrt R * R^m := by
    rw [Real.rpow_add hRpos, Real.rpow_natCast, ← Real.sqrt_eq_rpow, mul_comm]
  rw [hF] at hHalf hFull
  obtain ⟨u, hu, huN⟩ := hHalf
  obtain ⟨y, hy, hyN⟩ := hFull
  obtain ⟨l, hl, hLin⟩ := hLinear m (Nat.cast_nonneg _) le_rfl hf (hfW m) hStone hu
  have hlBound : E.graphBound m l (F * P) := by
    refine bound_enlarge hLin ?_
    rw [hPower] at huN
    exact mul_le_mul_of_nonneg_left huN hF₀
  let g : Amp := L⁻¹ • f
  have hg : Amplitude g := line_valid hf _
  have hgW (j : ℕ) : Amplitude (weightAmp (labelWeight j) g) := by
    dsimp only [g]
    rw [weightAmp_real_smul]
    exact line_valid (hfW j) _
  have hCancel : L • g = f := by
    simp only [g, smul_smul, mul_inv_cancel₀ hL₀.ne', one_smul]
  have hControl := hQuadratic B hL₀ hg hgW
  rw [hCancel] at hControl
  obtain ⟨y₁, hy₁, _⟩ := powerMono hE (show (1 : ℝ) ≤ ((m+1 : ℕ) : ℝ) by simp) hy
  obtain ⟨T, _, _, _, _, _, hGraph, _, _⟩ := hControl m
  let q := T y₁
  have hq : Graph (((A.form (shift (dilate L f))).quadraticPart.pullback
      (dilationFrame hL₀)).stoneSpectrum S B).operator v q := by
    have hv := (Removal.graphInverse_iff hE 1 v y₁).mp (by simpa only [Nat.cast_one] using hy₁)
    rw [hv]
    exact hGraph y₁
  have hPrice : (scaleCost L ^ n / L) * R ≤ Real.sqrt R := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hL₀]
    calc
      _ ≤ Real.sqrt L * R := mul_le_mul_of_nonneg_right hLogL hR₀
      _ = Real.sqrt L * Real.sqrt R * Real.sqrt R := by
        rw [mul_assoc, ← pow_two, Real.sq_sqrt hR₀]
      _ ≤ Real.sqrt L * Real.sqrt L * Real.sqrt R :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hRL) (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _)
      _ = Real.sqrt R * L := by rw [← pow_two, Real.sq_sqrt hL₀.le, mul_comm]
  have hqBound : E.graphBound m (τ • q) (G * P) := by
    refine bound_enlarge (bound_smul (τ : ℂ) (hControl.insert_bound hE m hy hq)) ?_
    change ‖(τ : ℂ)‖ * (K m * scaleCost L ^ n * normAmp (weightAmp (labelWeight n) g) * ‖y‖) ≤ _
    dsimp only [g]
    rw [Complex.norm_real, Real.norm_eq_abs, weightAmp_real_smul, normAmp_real_smul _ (hfW n),
      abs_of_pos (inv_pos.mpr hL₀)]
    calc
      _ ≤ |τ| * (K m * scaleCost L ^ n * (L⁻¹ * normAmp (weightAmp (labelWeight n) f)) *
          (R^(m+1) * M)) := by
        have hScale₀ := zero_le_one.trans (QG.Scalar.Integration.RegisteredQuiet.scaleCost_one hL₀)
        have hWeight₀ : 0 ≤ normAmp (weightAmp (labelWeight n) f) := Real.sqrt_nonneg _
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hyN (by positivity [(hK m).le, hScale₀, hL₀, hWeight₀]))
          (abs_nonneg _)
      _ = G * ((scaleCost L ^ n / L) * R) * (R^m * M) := by
        rw [pow_succ, div_eq_mul_inv]
        unfold G
        ring
      _ ≤ G * P := by
        dsimp only [P]
        rw [mul_assoc G, mul_assoc (Real.sqrt R)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hPrice (mul_nonneg (pow_nonneg hR₀ _) hM)) hG₀
  let a := l + τ • q
  have hPlain : Graph (w.Φ (dilate L f)).operator (cutEntry x L v) (cutEntry x L a) := by
    simp only [QG.Scalar.Dynamics.Einstein.cutEntry, LinearIsometryEquiv.trans_apply, hF]
    exact (field_graph x A S B hx w (dilate_valid hL₀ hf) freqMeas _ _).mp
      (cut_stone_of_quadratic A S B hL₀ hf hStone hl hq)
  refine ⟨t • a, ?_, ?_⟩
  · have hEntry : cutEntry x L (t • a) = t • cutEntry x L a := by
      change cutEntry x L ((t : ℂ) • a) = (t : ℂ) • cutEntry x L a
      exact map_smul (cutEntry x L) (t : ℂ) a
    rw [hEntry]
    let d := dilate L f
    have hd := dilate_valid hL₀ hf
    have hLine := ((w.physical d hd).2 _ _).mpr hPlain
    have ht : HasDerivAt (fun s : ℝ => t * s) t 0 := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul t
    apply ((w.physical (t • d) (line_valid hd t)).2 _ _).mp
    have hComp := hLine.scomp_of_eq 0 ht (mul_zero t).symm
    change HasDerivAt (fun s : ℝ => w.W ((t * s) • d) (cutEntry x L v))
      (t • (Complex.I • cutEntry x L a)) 0 at hComp
    simpa only [smul_smul, mul_comm t, smul_comm t Complex.I] using hComp
  · rw [hF]
    refine bound_enlarge (bound_smul (t : ℂ) (bound_add hlBound hqBound)) ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    unfold P
    exact le_of_eq (by ring)

end QG.Scalar.Fields
