import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourLoad

/-! Dyadic number tails of the displaced Newton load. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Recognition QG.Spectral
open Scattering.RadialRegistration (base)
open private colour_count_error_mono from QG.Scalar.Laboratory.Newton.Localizers.NewtonColourLoad
open private weightAmp_budget labelWeight_nonneg labelWeight_mono
  from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The number tail at the fourth-power cutoff gains a factor of `1/4`
for each doubling, with one large-scale threshold for all doublings. -/
theorem newton_colour_dyadic_count (c : Constants) :
    ∀ᶠ L : ℝ in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4 : ℝ) →
      ∀ {v : completedHilbert.E},
      (completedSectors.jointEnergy c.hbar 1).graphBound 16 v (L^(1/4 : ℝ)) →
        let u := completedSectors.scaling L (completedSectors.displacement (L • f) v)
        let N : Spectrum completedHilbert := (base c).F.number
        ∀ k : ℕ, ‖u - N.P (Iic ((2^k * ⌈L^4⌉₊ : ℕ) : ℝ)) u‖ ≤ (L^8)⁻¹ * (1/4 : ℝ)^k := by
  obtain ⟨start, hCount⟩ := eventually_atTop.mp
    (newton_colour_load_count (c := c) completedSectors (b := 1) zero_lt_one)
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop start] with L hL hStart
  intro f hf hfWeights hWeight v hv u N k
  have hLPos := zero_lt_one.trans_le hL
  have hLabel : normAmp (weightAmp (labelWeight 10) f) ≤ L^(1/4 : ℝ) := by
    have h := (weightAmp_budget hf (LabelBounds.measurable_labelWeight 10)
      (hfWeights 17) zero_le_one fun x => by
        rw [abs_of_nonneg (labelWeight_nonneg 10 x), abs_of_nonneg (labelWeight_nonneg 17 x),
          one_mul]
        exact labelWeight_mono (by decide : 10 ≤ 17) x).2
    exact (by simpa only [one_mul] using h : _ ≤ _).trans hWeight
  let q := Real.sqrt (Real.sqrt ((2 : ℝ)^k))
  have hq : 1 ≤ q := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt
      (Real.sqrt_le_sqrt (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) : 1 ≤ (2 : ℝ)^k))
  have hqPos := zero_lt_one.trans_le hq
  have hqFour : q^4 = (2 : ℝ)^k := by
    calc
      q^4 = (q^2)^2 := by ring
      _ = _ := by dsimp only [q]; rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  let L' := q * L
  have hLL' : L ≤ L' := le_mul_of_one_le_left hLPos.le hq
  have hL'Pos := hLPos.trans_le hLL'
  have hCost : L^(1/4 : ℝ) ≤ L'^(1/4 : ℝ) := Real.rpow_le_rpow hLPos.le hLL' (by norm_num)
  let g : Amp := q⁻¹ • f
  have hgWeight : Amplitude (weightAmp (labelWeight 10) g) := by
    dsimp only [g]
    rw [weightAmp_real_smul]
    exact line_valid (hfWeights 10) q⁻¹
  have hgNorm : normAmp (weightAmp (labelWeight 10) g) ≤ L'^(1/4 : ℝ) := by
    dsimp only [g]
    rw [weightAmp_real_smul, normAmp_real_smul _ (hfWeights 10), abs_of_pos (inv_pos.mpr hqPos)]
    exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) (inv_le_one_of_one_le₀ hq)).trans
      (hLabel.trans hCost)
  have hGraph : (completedSectors.jointEnergy c.hbar 1).graphBound 8 v (L'^(1/4 : ℝ)) := by
    obtain ⟨y, hy, hY⟩ := hv
    obtain ⟨z, hz, hZ⟩ := powerMono (completedSectors.joint_nonnegative c.quantum zero_le_one)
      (by norm_num : (8 : ℝ) ≤ 16) hy
    exact ⟨z, hz, hZ.trans (hY.trans hCost)⟩
  have hSame : L' • (q⁻¹ • f) = L • f := by
    dsimp only [L']
    rw [smul_smul, mul_right_comm q L, mul_inv_cancel₀ hqPos.ne', one_mul]
  let w := completedSectors.displacement (L • f) v
  have hBound : ‖completedSectors.scaling L' w - N.P (Iic (L'^4)) (completedSectors.scaling L' w)‖ ≤
      (L'^8)⁻¹ := by
    change ‖completedSectors.scaling L' w -
      (completedSectors.fock c.hbar).number.P (Iic (L'^4)) (completedSectors.scaling L' w)‖ ≤ _
    simpa only [w, hSame] using hCount L' (hStart.trans hLL') (d := L')
      (by rw [one_mul]) (line_valid hf q⁻¹) hgWeight hgNorm hGraph
  have hScaleError (s : ℝ) (hs : 0 < s) :
      ‖completedSectors.scaling s w - N.P (Iic (L'^4)) (completedSectors.scaling s w)‖ =
        ‖w - N.P (Iic (L'^4)) w‖ := by
    have hCut := QG.Scalar.Integration.fock_number_scaling (completedSectors.fock c.hbar) hs
      (measurableSet_Iic (a := L'^4)) w
    change N.P (Iic (L'^4)) (completedSectors.scaling s w) =
      completedSectors.scaling s (N.P (Iic (L'^4)) w) at hCut
    rw [hCut, ← map_sub, LinearIsometryEquiv.norm_map]
  have hThreshold : L'^4 ≤ ((2^k * ⌈L^4⌉₊ : ℕ) : ℝ) := by
    calc
      L'^4 = (2 : ℝ)^k * L^4 := by dsimp only [L']; rw [mul_pow, hqFour]
      _ ≤ _ := by
        push_cast
        exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
  have hqEight : q^8 = (4 : ℝ)^k := by
    calc
      q^8 = (q^4)^2 := by ring
      _ = (4 : ℝ)^k := by rw [hqFour, pow_right_comm]; norm_num
  calc
    _ ≤ ‖u - N.P (Iic (L'^4)) u‖ := colour_count_error_mono N hThreshold u
    _ = ‖w - N.P (Iic (L'^4)) w‖ := hScaleError L hLPos
    _ = ‖completedSectors.scaling L' w - N.P (Iic (L'^4)) (completedSectors.scaling L' w)‖ :=
      (hScaleError L' hL'Pos).symm
    _ ≤ (L'^8)⁻¹ := hBound
    _ = (L^8)⁻¹ * (1/4 : ℝ)^k := by
      have hInvQ : (q^8)⁻¹ = (1/4 : ℝ)^k := by rw [hqEight, ← inv_pow, one_div]
      dsimp only [L']
      rw [mul_pow, mul_inv, hInvQ, mul_comm]

end QG.Scalar.Laboratory
