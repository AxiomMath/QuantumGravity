import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptWickModeCosts
import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptMenu

/-! Fixed-order comoving Wick estimates on the logarithmic receipt menu. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Binding.ReceiptWickUniformCosts

open ScalarModel ScalarModel.BH ScalarModel.BH.Body ScalarModel.Null Boson Boson.Removal QG.Scalar.Fields
open ReceiptWickModeCosts
open private physicalLength_pos from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFrame
open private costPlane_triple from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptWickGradient
open private hitsAnnulus ballMajorant ballMajorant_sq restricted_shear_contraction
  from QG.Scalar.Fields.Returns.Closing.RareReturnWickCost
open private drift_pullback from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptWickModeCosts
open private weighted_configuration_band undilated_configuration_support
  from QG.Scalar.Fields.Returns.Closing.RareReturnWickLinearBand
open private norm_drift_le from QG.Scalar.Fields.Returns.Closing.RareReturnWickDrift

set_option maxHeartbeats 900000

private theorem radialSubpower_mono {f g : ℝ → ℝ} (hg : subpower atTop id g 0)
    (h : ∀ᶠ R in atTop, |f R| ≤ |g R|) : subpower atTop id f 0 := by
  intro ε hε
  filter_upwards [h, hg ε hε] with R hfg hgp using hfg.trans hgp

private theorem radialSubpower_const (C : ℝ) : subpower atTop id (fun _ : ℝ => C) 0 := by
  intro ε hε
  simpa only [id_eq, zero_add] using (tendsto_rpow_atTop hε).eventually_ge_atTop |C|

private theorem radialSubpower_mul {f g : ℝ → ℝ} (hf : subpower atTop id f 0)
    (hg : subpower atTop id g 0) : subpower atTop id (fun R => f R * g R) 0 := by
  intro ε hε
  filter_upwards [hf (ε/2) (by positivity), hg (ε/2) (by positivity),
    eventually_ge_atTop (1 : ℝ)] with R hfε hgε hR
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  simp only [id_eq, zero_add, abs_mul] at hfε hgε ⊢
  have h := mul_le_mul hfε hgε (abs_nonneg _) (Real.rpow_nonneg hR₀.le _)
  rwa [← Real.rpow_add hR₀, add_halves] at h

private theorem radialSubpower_rpow {f : ℝ → ℝ} {p : ℝ} (hp : 0 ≤ p)
    (hf : subpower atTop id f 0) (hn : ∀ᶠ R in atTop, 0 ≤ f R) :
    subpower atTop id (fun R => (f R)^p) 0 := by
  intro ε hε
  filter_upwards [hf (ε/(1+p)) (by positivity), hn, eventually_ge_atTop (1 : ℝ)] with R h h₀ hR
  simp only [id_eq, zero_add, abs_of_nonneg h₀, abs_of_nonneg (Real.rpow_nonneg h₀ p)] at h ⊢
  refine (Real.rpow_le_rpow h₀ h hp).trans ?_
  rw [← Real.rpow_mul (zero_le_one.trans hR)]
  apply Real.rpow_le_rpow_of_exponent_le hR
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 1+p)]
  linarith

private theorem radialSubpower_one_add_of_one_le {f : ℝ → ℝ} (hf : subpower atTop id f 0)
    (h₁ : ∀ᶠ R in atTop, 1 ≤ f R) : subpower atTop id (fun R => 1 + f R) 0 := by
  apply radialSubpower_mono (radialSubpower_mul (radialSubpower_const 2) hf)
  filter_upwards [h₁] with R h
  have h₀ : 0 ≤ f R := zero_le_one.trans h
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  linarith

private theorem affineLog_subpower {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    subpower atTop id (fun R : ℝ => A + B * Real.log R) 0 := by
  intro ε hε
  let d : ℝ := 1/(2*(B+1))
  have hd : 0 < d := by dsimp only [d]; positivity
  have hBd : B*d ≤ 1/2 := by
    dsimp only [d]
    rw [mul_one_div, div_le_iff₀ (by positivity : 0 < 2*(B+1))]
    linarith
  filter_upwards [(isLittleO_log_rpow_atTop hε).bound hd,
    (tendsto_rpow_atTop hε).eventually_ge_atTop (2*A), eventually_ge_atTop (1 : ℝ)] with R hlog hlarge hR
  have hp : 0 < R^ε := Real.rpow_pos_of_pos (zero_lt_one.trans_le hR) _
  simp only [Real.norm_eq_abs, abs_of_pos hp, abs_of_nonneg (Real.log_nonneg hR)] at hlog
  rw [id, zero_add, abs_of_nonneg (by positivity [Real.log_nonneg hR])]
  have hTerm : B * Real.log R ≤ (1/2 : ℝ) * R^ε := calc
    _ ≤ B * (d * R^ε) := mul_le_mul_of_nonneg_left hlog hB
    _ = (B*d)*R^ε := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hBd hp.le
  linarith

def incidentLower (R : ℝ) : ℝ := ((receiptStage R : ℝ) + 100)⁻¹
def incidentUpper (R : ℝ) : ℝ := (receiptStage R : ℝ) + 101

/-- A subpower coefficient divided by the physical length has radius exponent `-1`. -/
theorem inverse_length_rate (c : Constants) {D : ℝ → ℝ} (hD : subpower atTop id D 0) :
    subpower atTop id (fun R => D R / length c R) (-1) := by
  have h := radialSubpower_mul (radialSubpower_const c.length⁻¹) hD
  intro ε hε
  filter_upwards [h ε hε, eventually_ge_atTop (1 : ℝ)] with R hCoeff hR
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  change |D R / length c R| ≤ R ^ (-1 + ε)
  rw [show D R / length c R = (c.length⁻¹ * D R) / R by unfold length; ring,
    abs_div, abs_of_pos hR₀, show (-1 : ℝ) + ε = ε - 1 by ring, Real.rpow_sub_one hR₀.ne']
  exact div_le_div_of_nonneg_right (by simpa only [id_eq, zero_add] using hCoeff) hR₀.le

private def annularLog (c : Constants) (R : ℝ) : ℝ :=
  rareReturn_annularLog (incidentLower R) (length c R)

private def innerRadius (c : Constants) (R : ℝ) : ℝ :=
  incidentLower R / (2 * annularLog c R)

private def outerRadius (c : Constants) (R : ℝ) : ℝ :=
  2 * (1 + incidentUpper R) * annularLog c R

private theorem incidentLower_pos (R : ℝ) : 0 < incidentLower R := by
  unfold incidentLower
  positivity

private theorem incidentUpper_one_le (R : ℝ) : 1 ≤ incidentUpper R := by
  unfold incidentUpper
  linarith [Nat.cast_nonneg (α := ℝ) (receiptStage R)]

private theorem annularLog_one_le (c : Constants) (R : ℝ) : 1 ≤ annularLog c R :=
  le_max_left _ _

private theorem innerRadius_pos (c : Constants) (R : ℝ) : 0 < innerRadius c R := by
  unfold innerRadius
  positivity [incidentLower_pos R, (zero_lt_one.trans_le (annularLog_one_le c R))]

private theorem outerRadius_one_le (c : Constants) (R : ℝ) : 1 ≤ outerRadius c R := by
  unfold outerRadius
  nlinarith [incidentUpper_one_le R, annularLog_one_le c R,
    mul_nonneg (show 0 ≤ incidentUpper R by linarith [incidentUpper_one_le R])
      (show 0 ≤ annularLog c R - 1 by linarith [annularLog_one_le c R])]

private theorem incidentLower_inv (R : ℝ) :
    (incidentLower R)⁻¹ = (receiptStage R : ℝ) + 100 := by
  simp [incidentLower]

private theorem innerRadius_inv (c : Constants) (R : ℝ) :
    (innerRadius c R)⁻¹ = 2 * annularLog c R * ((receiptStage R : ℝ) + 100) := by
  rw [innerRadius, inv_div, div_eq_mul_inv, incidentLower_inv]

private theorem innerRadius_inv_one_le (c : Constants) (R : ℝ) : 1 ≤ (innerRadius c R)⁻¹ := by
  rw [innerRadius_inv]
  have h := annularLog_one_le c R
  nlinarith [Nat.cast_nonneg (α := ℝ) (receiptStage R), mul_nonneg
    (show 0 ≤ annularLog c R - 1 by linarith) (Nat.cast_nonneg (α := ℝ) (receiptStage R))]

theorem menu_edges (F : Barrier) (R : ℝ) (j : Fin (receiptDesign (receiptMenu F) R).n) :
    incidentLower R ≤ ((receiptDesign (receiptMenu F) R).edges j).A ∧
    ((receiptDesign (receiptMenu F) R).edges j).B ≤ incidentUpper R := by
  exact ⟨by simpa only [incidentLower, one_div, receiptDesign] using receiptMenu_edge_lower F (receiptStage R) j,
    receiptMenu_edge_le F (receiptStage R) j⟩

private theorem incidentUpper_subpower : subpower atTop id incidentUpper 0 := by
  intro ε hε
  filter_upwards [receiptStage_subpower hε] with R hR
  change |incidentUpper R| ≤ R ^ (0 + ε)
  rw [abs_of_pos (zero_lt_one.trans_le (incidentUpper_one_le R)), zero_add]
  exact hR

private theorem stageLo_subpower : subpower atTop id (fun R => (receiptStage R : ℝ) + 100) 0 := by
  apply radialSubpower_mono incidentUpper_subpower
  exact Eventually.of_forall fun R => by
    rw [abs_of_nonneg (by positivity), abs_of_pos (zero_lt_one.trans_le (incidentUpper_one_le R))]
    unfold incidentUpper
    linarith

private theorem annularLog_subpower (c : Constants) : subpower atTop id (annularLog c) 0 := by
  have hc : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  let D : ℝ := 2 + 3 * c.length
  have hD : 1 ≤ D := by dsimp only [D]; linarith
  refine radialSubpower_mono (affineLog_subpower
    (show 0 ≤ 1 + Real.log D by positivity [Real.log_nonneg hD]) (by norm_num : (0 : ℝ) ≤ 2)) ?_
  filter_upwards [receiptStage_subpower (show (0 : ℝ) < 1 by norm_num),
    eventually_ge_atTop (1 : ℝ)] with R hStage hR
  rw [Real.rpow_one] at hStage
  let x := 2 + (1 + 2 / incidentLower R) * length c R
  have hx : 1 ≤ x := by
    dsimp only [x]
    have h : 0 ≤ (1 + 2 / incidentLower R) * length c R := by
      positivity [incidentLower_pos R, physicalLength_pos c (zero_lt_one.trans_le hR)]
    linarith
  have hArg : x ≤ D * R^2 := by
    have hInner : 1 + 2 / incidentLower R ≤ 3 * R := by
      rw [div_eq_mul_inv, incidentLower_inv]
      linarith
    have hbase : 2 ≤ 2 * R^2 := by nlinarith [sq_nonneg (R - 1)]
    calc
      x ≤ 2 + (3 * R) * length c R := by
        dsimp only [x]
        gcongr
        exact (physicalLength_pos c (zero_lt_one.trans_le hR)).le
      _ ≤ D * R^2 := by
        unfold length D
        nlinarith [hbase]
  have hLog := Real.log_le_log (zero_lt_one.trans_le hx) hArg
  rw [Real.log_mul (zero_lt_one.trans_le hD).ne' (pow_ne_zero _ (zero_lt_one.trans_le hR).ne'),
    Real.log_pow] at hLog
  norm_num at hLog
  have hLog₀ := Real.log_nonneg hx
  have hRoot : Real.sqrt (Real.log x) ≤ 1 + Real.log x :=
    (Real.sqrt_le_iff).mpr ⟨by positivity, by nlinarith [sq_nonneg (Real.log x)]⟩
  rw [abs_of_pos (zero_lt_one.trans_le (annularLog_one_le c R)),
    abs_of_nonneg (by positivity [Real.log_nonneg hD, Real.log_nonneg hR])]
  change max 1 (Real.sqrt (Real.log x)) ≤ _
  exact max_le (by linarith [Real.log_nonneg hD, Real.log_nonneg hR]) (hRoot.trans (by linarith))

private theorem outerRadius_subpower (c : Constants) : subpower atTop id (outerRadius c) 0 :=
  radialSubpower_mul (radialSubpower_mul (radialSubpower_const 2)
    (radialSubpower_one_add_of_one_le incidentUpper_subpower
      (Eventually.of_forall incidentUpper_one_le))) (annularLog_subpower c)

private theorem innerRadius_inv_subpower (c : Constants) :
    subpower atTop id (fun R => (innerRadius c R)⁻¹) 0 := by
  simp only [innerRadius_inv]
  exact radialSubpower_mul (radialSubpower_mul (radialSubpower_const 2)
    (annularLog_subpower c)) stageLo_subpower

private theorem subpower_pow {f : ℝ → ℝ} (hf : subpower atTop id f 0)
    (h₁ : ∀ R, 1 ≤ f R) (m : ℕ) : subpower atTop id (fun R => (f R)^m) 0 := by
  simp only [← Real.rpow_natCast]
  exact radialSubpower_rpow (Nat.cast_nonneg _) hf (Eventually.of_forall fun R => zero_le_one.trans (h₁ R))

private theorem subpower_rpow_of_one_le {f : ℝ → ℝ} (hf : subpower atTop id f 0)
    (h₁ : ∀ R, 1 ≤ f R) {p : ℝ} (hp : 0 ≤ p) :
    subpower atTop id (fun R => (f R)^p) 0 :=
  radialSubpower_rpow hp hf (Eventually.of_forall fun R => zero_le_one.trans (h₁ R))

private theorem sqrt_cube_rpow {r : ℝ} (hr : 0 ≤ r) : Real.sqrt (r^3) = r^(3/2 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hr]
  norm_num

private def pairBudget (c : Constants) (C : ℝ) (m : ℕ) (R : ℝ) : ℝ :=
  3 * C * (outerRadius c R * ((innerRadius c R)⁻¹)^(3/2 : ℝ)) *
    (((1 + outerRadius c R)^m) * (1 + ((innerRadius c R)⁻¹)^(1/2 : ℝ)))^2 *
    (Real.sqrt (4 * Real.pi / 3) * (1 + outerRadius c R)^(3/2 : ℝ))

private theorem pairBudget_subpower (c : Constants) (C : ℝ) (m : ℕ) :
    subpower atTop id (pairBudget c C m) 0 := by
  have hu := outerRadius_subpower c
  have hi := innerRadius_inv_subpower c
  have hu₁ : ∀ R, 1 ≤ 1 + outerRadius c R := fun R => by linarith [outerRadius_one_le c R]
  have hplus := radialSubpower_one_add_of_one_le hu (Eventually.of_forall (outerRadius_one_le c))
  have hroot := subpower_rpow_of_one_le hi (innerRadius_inv_one_le c) (by norm_num : (0 : ℝ) ≤ 1/2)
  have hroot₁ : ∀ R, 1 ≤ ((innerRadius c R)⁻¹)^(1/2 : ℝ) :=
    fun R => Real.one_le_rpow (innerRadius_inv_one_le c R) (by norm_num)
  have hweight := radialSubpower_mul (subpower_pow hplus hu₁ m)
    (radialSubpower_one_add_of_one_le hroot (Eventually.of_forall hroot₁))
  have hweight₁ (R : ℝ) : 1 ≤ (1+outerRadius c R)^m * (1+((innerRadius c R)⁻¹)^(1/2 : ℝ)) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (hu₁ R)) (by linarith [hroot₁ R])
  exact radialSubpower_mul
    (radialSubpower_mul (radialSubpower_mul (radialSubpower_const (3 * C))
      (radialSubpower_mul hu (subpower_rpow_of_one_le hi (innerRadius_inv_one_le c) (by norm_num))))
      (subpower_pow hweight hweight₁ 2))
    (radialSubpower_mul (radialSubpower_const _)
      (subpower_rpow_of_one_le hplus hu₁ (by norm_num)))

private theorem pairBudget_nonneg (c : Constants) {C : ℝ} (hC : 0 ≤ C) (m : ℕ) (R : ℝ) :
    0 ≤ pairBudget c C m R := by
  unfold pairBudget
  positivity [outerRadius_one_le c R, innerRadius_pos c R]

/-- Per-leg Cartesian estimates uniform on the entire incident menu annulus.
The coefficient is proportional to the norm of the contracted direction. -/
theorem menu_annular_cartesian {c : Constants} (A : Shear c) :
    ∃ D : ℕ → ℝ → ℝ, (∀ m R, 0 ≤ D m R) ∧ (∀ m, subpower atTop id (D m) 0) ∧
      ∀ {R : ℝ} (hR : 0 < R) (d : realFrameSpace),
      (∀ᵐ k ∂volume, ¬(incidentLower R / length c R ≤ ‖k‖ ∧
          ‖k‖ ≤ incidentUpper R / length c R) → frameRep d k = 0) →
      let U := dilationFrame (physicalLength_pos c hR)
      ∃ K : Spins 3 → MomentumPair → ℂ,
        (∀ u v : realFrameSpace, A.A d (U u) (U v) =
          ∑ i : Spins 3, (∫ p, K i p * frameRep u p.1 (i 1) * frameRep v p.2 (i 2)).re) ∧
        ∀ m i, MemLp (K i) 2 volume ∧ MemLp (costPlane m (K i)) 2 volume ∧
          (∫ p, ‖costPlane m (K i) p‖ ^ 2) ≤ (D m R / length c R * ‖d‖)^2 := by
  obtain ⟨C, hC, hPair⟩ := comoving_cartesian_cost A
  refine ⟨pairBudget c C, pairBudget_nonneg c hC.le, pairBudget_subpower c C, ?_⟩
  intro R hR d hd
  let L := length c R
  let r := innerRadius c R
  let ρ := outerRadius c R
  have hL := physicalLength_pos c hR
  have hr := innerRadius_pos c R
  have hρ : 0 < ρ := zero_lt_one.trans_le (outerRadius_one_le c R)
  obtain ⟨K, hEval, hCost⟩ := hPair hL (incidentLower_pos R)
    (zero_le_one.trans (incidentUpper_one_le R)) d hd
  refine ⟨K, hEval, fun m i => ?_⟩
  obtain ⟨hK, hWeighted, hSq⟩ := hCost m i
  refine ⟨hK, hWeighted, hSq.trans_eq ?_⟩
  change (3 * C * ρ / (L * Real.sqrt (r^3)) *
    (((1+ρ)^m) * (1+r^(-1/2 : ℝ)))^2)^2 *
      ((4 * Real.pi / 3) * (ρ+1)^3) * ‖d‖^2 = (pairBudget c C m R / L * ‖d‖)^2
  have hVol : ((4 * Real.pi / 3) * (ρ+1)^3) =
      (Real.sqrt (4 * Real.pi / 3) * (1+ρ)^(3/2 : ℝ))^2 := by
    rw [← sqrt_cube_rpow (by positivity : 0 ≤ 1 + ρ), mul_pow,
      Real.sq_sqrt (by positivity [Real.pi_pos]), Real.sq_sqrt (by positivity), add_comm ρ 1]
  unfold pairBudget
  change _ = (3*C*(ρ*(r⁻¹)^(3/2 : ℝ)) *
    (((1+ρ)^m) * (1+(r⁻¹)^(1/2 : ℝ)))^2 *
    (Real.sqrt (4 * Real.pi / 3) * (1+ρ)^(3/2 : ℝ)) / L * ‖d‖)^2
  rw [hVol, sqrt_cube_rpow hr.le, Real.inv_rpow hr.le, Real.inv_rpow hr.le,
    show (-1/2 : ℝ) = -(1/2) by ring, Real.rpow_neg hr.le]
  ring

private theorem menu_quadrature_support {c : Constants} {F : Barrier} {R T a₀ a₁ : ℝ}
    (L : Catch (receiptDesign (receiptMenu F) R) R T a₀ a₁) (H : Harmonics)
    (hR : 0 < R) (j : Fin L.count × Bool) :
    ∀ᵐ k ∂volume, ¬(incidentLower R / length c R ≤ ‖k‖ ∧
        ‖k‖ ≤ incidentUpper R / length c R) → frameRep (shift (quadrature L c H j)) k = 0 := by
  obtain ⟨ha, hb⟩ := menu_edges F R (L.address j.1).1
  exact packet_shift_support_of_band L c H hR j ha hb

/-- The same fixed-order coefficient applies to either quadrature of every
address, on every catch of the logarithmic design. -/
theorem literal_quadrature_cartesian {c : Constants} (A : Shear c) :
    ∃ D : ℕ → ℝ → ℝ, (∀ m, subpower atTop id (D m) 0) ∧
      ∀ {F : Barrier} {R T a₀ a₁ : ℝ}
      (L : Catch (receiptDesign (receiptMenu F) R) R T a₀ a₁) (H : Harmonics)
      (hR : 0 < R) (j : Fin L.count × Bool),
      let d := shift (quadrature L c H j)
      let U := dilationFrame (physicalLength_pos c hR)
      ∃ K : Spins 3 → MomentumPair → ℂ,
        (∀ u v : realFrameSpace, A.A d (U u) (U v) =
          ∑ i : Spins 3, (∫ p, K i p * frameRep u p.1 (i 1) * frameRep v p.2 (i 2)).re) ∧
        ∀ m i, MemLp (K i) 2 volume ∧ MemLp (costPlane m (K i)) 2 volume ∧
          (∫ p, ‖costPlane m (K i) p‖ ^ 2) ≤ (D m R / length c R)^2 := by
  obtain ⟨D, hD, hSub, hPair⟩ := menu_annular_cartesian A
  refine ⟨fun m R => 2 * D m R, fun m => radialSubpower_mul (radialSubpower_const 2) (hSub m), ?_⟩
  intro F R T a₀ a₁ L H hR j
  let d := shift (quadrature L c H j)
  have hL := physicalLength_pos c hR
  have hn := packet_shift_norm L c H hR j
  obtain ⟨K, hEval, hCost⟩ := hPair hR d (menu_quadrature_support L H hR j)
  refine ⟨K, hEval, fun m i => ?_⟩
  obtain ⟨hK, hWeighted, hSq⟩ := hCost m i
  have hNonneg := div_nonneg (hD m R) hL.le
  have h := pow_le_pow_left₀ (mul_nonneg hNonneg (norm_nonneg d))
    (mul_le_mul_of_nonneg_left hn hNonneg) 2
  exact ⟨hK, hWeighted, hSq.trans (h.trans_eq (by ring))⟩

/-- All three weighted, regularized operators in the ordinary comoving
quadratic graph have an inverse-length bound, with subpower constants for
every fixed graph order. The estimate is uniform over unit incident legs. -/
theorem menu_annular_quadratic_graphControl {c : Constants} (A : Shear c) {H : Hilbert}
    (S : Sectors H) :
    ∃ D : ℕ → ℝ → ℝ, (∀ m R, 0 ≤ D m R) ∧ (∀ m, subpower atTop id (D m) 0) ∧
      ∀ {R : ℝ} (hR : 0 < R) (d : realFrameSpace) (b : WhiteBasis),
      (∀ᵐ k ∂volume, ¬(incidentLower R / length c R ≤ ‖k‖ ∧
          ‖k‖ ≤ incidentUpper R / length c R) → frameRep d k = 0) →
      ((A.form d).quadraticPart.pullback (dilationFrame (physicalLength_pos c hR))).GraphControl
        S b (S.fock c.hbar).energy (fun m => D m R / length c R * ‖d‖) := by
  obtain ⟨D, hD, hSub, hPair⟩ := menu_annular_cartesian A
  obtain ⟨C, hC, hGraph⟩ := WickForm.graphControl_of_weighted_planes c.quantum S
  refine ⟨fun m R => (3 * C m) * D (m+1) R, fun m R => by positivity [hC m, hD (m+1) R],
    fun m => radialSubpower_mul (radialSubpower_const (3 * C m)) (hSub (m+1)), ?_⟩
  intro R hR d b hd
  let L := length c R
  have hL := physicalLength_pos c hR
  let U := dilationFrame hL
  let P := (A.form d).quadraticPart.pullback U
  obtain ⟨K, hEval, hCost⟩ := hPair hR d hd
  let K₃ (i : Spins 3) (p : MomentumPair) := (3 : ℂ) * K i p
  let E (m : ℕ) := 3 * (D (m+1) R / L * ‖d‖)
  have hE (m : ℕ) : 0 ≤ E m := by dsimp only [E, L]; positivity [hD (m+1) R]
  have hEval₃ (u v : realFrameSpace) : P.B u v = ∑ i : Spins 3,
      (∫ p, K₃ i p * frameRep u p.1 (i 1) * frameRep v p.2 (i 2)).re := by
    change (A.form d).B (U u) (U v) = _
    rw [A.form_B, hEval, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [K₃, mul_assoc, integral_const_mul, Complex.mul_re]
    norm_num
  have hWeight (m : ℕ) (i : Spins 3) : MemLp (costPlane (m+1) (K₃ i)) 2 volume := by
    change MemLp (costPlane (m+1) (fun p => 3 * K i p)) 2 volume
    rw [costPlane_triple]
    exact ((hCost (m+1) i).2.1).const_mul _
  have hSq (m : ℕ) (i : Spins 3) : (∫ p, ‖costPlane (m+1) (K₃ i) p‖ ^ 2) ≤ (E m)^2 := by
    change (∫ p, ‖costPlane (m+1) (fun p => 3 * K i p) p‖ ^ 2) ≤ _
    rw [costPlane_triple]
    simp only [norm_mul, Complex.norm_ofNat, mul_pow, integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hCost (m+1) i).2.2 (by norm_num)).trans_eq (by
      dsimp only [E]
      ring)
  have h := hGraph b P K₃ E (by simp [P, WickForm.pullback, WickForm.quadraticPart]) rfl hE hEval₃
    (fun i => ((hCost 0 i).1).const_mul _) hWeight hSq
  convert h using 2
  dsimp only [E, L]
  ring

theorem literal_quadrature_graphControl {c : Constants} (A : Shear c) {H : Hilbert}
    (S : Sectors H) :
    ∃ D : ℕ → ℝ → ℝ, (∀ m, subpower atTop id (D m) 0) ∧
      ∀ {F : Barrier} {R T a₀ a₁ : ℝ}
      (L : Catch (receiptDesign (receiptMenu F) R) R T a₀ a₁) (Y : Harmonics)
      (hR : 0 < R) (b : WhiteBasis) (j : Fin L.count × Bool),
      ((A.form (shift (quadrature L c Y j))).quadraticPart.pullback
        (dilationFrame (physicalLength_pos c hR))).GraphControl
        S b (S.fock c.hbar).energy (fun m => D m R / length c R) := by
  obtain ⟨D, hD, hSub, hGraph⟩ := menu_annular_quadratic_graphControl A S
  refine ⟨fun m R => 2 * D m R, fun m => radialSubpower_mul (radialSubpower_const 2) (hSub m), ?_⟩
  intro F R T a₀ a₁ L Y hR b j m
  let d := shift (quadrature L c Y j)
  obtain ⟨T₁, U, Q, hT₁, hU, hQ, h₁, h₂, h₃⟩ :=
    hGraph hR d b (menu_quadrature_support L Y hR j) m
  have hBound : D m R / length c R * ‖d‖ ≤ 2 * D m R / length c R :=
    (mul_le_mul_of_nonneg_left (packet_shift_norm L c Y hR j)
      (div_nonneg (hD m R) (physicalLength_pos c hR).le)).trans_eq (by ring)
  exact ⟨T₁, U, Q, hT₁.trans hBound, hU.trans hBound, hQ.trans hBound, h₁, h₂, h₃⟩

private def flatteningBudget (c : Constants) (C : ℝ) (R : ℝ) : ℝ :=
  (Fintype.card (Spins 3) : ℝ) * (3*C*(outerRadius c R)*((innerRadius c R)⁻¹)^(3/2 : ℝ)) *
    (Real.sqrt (4 * Real.pi / 3) * (2 * outerRadius c R)^(3/2 : ℝ))

private theorem flatteningBudget_subpower (c : Constants) (C : ℝ) :
    subpower atTop id (flatteningBudget c C) 0 := by
  have hu := outerRadius_subpower c
  have hi := innerRadius_inv_subpower c
  exact radialSubpower_mul (radialSubpower_mul (radialSubpower_const _)
    (radialSubpower_mul (radialSubpower_mul (radialSubpower_const (3*C)) hu)
      (subpower_rpow_of_one_le hi (innerRadius_inv_one_le c) (by norm_num))))
    (radialSubpower_mul (radialSubpower_const _)
      (subpower_rpow_of_one_le (radialSubpower_mul (radialSubpower_const 2) hu)
        (fun R => by linarith [outerRadius_one_le c R]) (by norm_num)))

/-- The unweighted slice map from the annular incident leg into the space of
Hilbert--Schmidt two-leg contractions has an inverse-length operator bound.
This estimate controls the entire two-leg square sum for each incident vector. -/
theorem menu_annular_flattening {c : Constants} (A : Shear c) :
    ∃ D : ℝ → ℝ, (∀ R, 0 ≤ D R) ∧ subpower atTop id D 0 ∧
      ∀ {R : ℝ}, 0 < R → ∀ (d : realFrameSpace) (b : WhiteBasis),
      (∀ᵐ k ∂volume, ¬(incidentLower R / length c R ≤ ‖k‖ ∧
          ‖k‖ ≤ incidentUpper R / length c R) → frameRep d k = 0) →
      (∑' ij : ℕ × ℕ, A.A d (b ij.1) (b ij.2) ^ 2) ≤ (D R / length c R * ‖d‖)^2 ∧
      ∀ u v : realFrameSpace, ‖A.A d u v‖ ≤ D R / length c R * ‖d‖ * ‖u‖ * ‖v‖ := by
  obtain ⟨C, K, hC, hK, hPerm, hRatio, _, hZero, hEval⟩ := rareReturn_supported_shear A
  have hBudget (R : ℝ) : 0 ≤ flatteningBudget c C R := by
    unfold flatteningBudget
    positivity [hC, zero_le_one.trans (outerRadius_one_le c R), innerRadius_pos c R]
  refine ⟨flatteningBudget c C, hBudget, flatteningBudget_subpower c C, ?_⟩
  intro R hR d b hd
  let L := length c R
  let r := innerRadius c R
  let ρ := outerRadius c R
  have hL : 0 < L := physicalLength_pos c hR
  have hr : 0 < r := innerRadius_pos c R
  have hρ : 0 < ρ := zero_lt_one.trans_le (outerRadius_one_le c R)
  have hShell (k : Shell 3) (hk : k ∈ hitsAnnulus (incidentLower R / L) (incidentUpper R / L))
      (hw : A.cut.weight k ≠ 0) (i : Fin 3) : r / L ≤ ‖k i‖ ∧ ‖k i‖ ≤ ρ / L := by
    obtain ⟨j, hj⟩ := hk
    simpa only [r, ρ, innerRadius, outerRadius, annularLog, div_div, mul_assoc, mul_comm L]
      using rareReturn_cutoff_annular_scale A.cut (incidentLower_pos R)
        (zero_le_one.trans (incidentUpper_one_le R)) hL k hw j hj i
  have h := restricted_shear_contraction A (div_pos hr hL) (div_pos hρ hL) hC.le
    hShell hK hPerm hRatio hZero hEval d hd b
  let W := ballMajorant (3 * C * (ρ/L) / Real.sqrt ((r/L)^3)) (2*(ρ/L))
  have hCoeff : (Fintype.card (Spins 3) : ℝ) * Real.sqrt (∫ k, W k^2) =
      flatteningBudget c C R / L := by
    dsimp only [W]
    rw [ballMajorant_sq _ (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
      Real.sqrt_mul (by positivity [Real.pi_pos]), sqrt_cube_rpow (by positivity),
      sqrt_cube_rpow (by positivity), show 2*(ρ/L) = 2*ρ/L by ring, Real.div_rpow hr.le hL.le,
      Real.div_rpow (by positivity : 0 ≤ 2*ρ) hL.le]
    unfold flatteningBudget
    change _ = ((Fintype.card (Spins 3) : ℝ) * (3*C*ρ*(r⁻¹)^(3/2 : ℝ)) *
      (Real.sqrt (4 * Real.pi / 3) * (2 * ρ)^(3/2 : ℝ))) / L
    rw [Real.inv_rpow hr.le]
    field_simp [hL.ne', (Real.rpow_pos_of_pos hL (3/2 : ℝ)).ne',
      (Real.rpow_pos_of_pos hr (3/2 : ℝ)).ne']
  change (∑' ij : ℕ × ℕ, A.A d (b ij.1) (b ij.2) ^ 2) ≤
      (flatteningBudget c C R / L * ‖d‖)^2 ∧
      ∀ u v : realFrameSpace, ‖A.A d u v‖ ≤ flatteningBudget c C R / L * ‖d‖ * ‖u‖ * ‖v‖
  rw [← hCoeff]
  simpa only [mul_pow] using h

private def rieszBudget (c : Constants) (D : ℝ → ℝ) (m : ℕ) (R : ℝ) : ℝ :=
  ((1 + outerRadius c R)^m * (1 + ((innerRadius c R)⁻¹)^(3/4 : ℝ))) * (3 * D R)

private theorem rieszBudget_subpower (c : Constants) {D : ℝ → ℝ} (hD : subpower atTop id D 0)
    (m : ℕ) : subpower atTop id (rieszBudget c D m) 0 := by
  have hu₁ : ∀ R, 1 ≤ 1 + outerRadius c R := fun R => by linarith [outerRadius_one_le c R]
  have hu := radialSubpower_one_add_of_one_le (outerRadius_subpower c)
    (Eventually.of_forall (outerRadius_one_le c))
  have hi := subpower_rpow_of_one_le (innerRadius_inv_subpower c) (innerRadius_inv_one_le c)
    (by norm_num : (0 : ℝ) ≤ 3/4)
  have hi₁ : ∀ R, 1 ≤ ((innerRadius c R)⁻¹)^(3/4 : ℝ) :=
    fun R => Real.one_le_rpow (innerRadius_inv_one_le c R) (by norm_num)
  exact radialSubpower_mul
    (radialSubpower_mul (subpower_pow hu hu₁ m)
      (radialSubpower_one_add_of_one_le hi (Eventually.of_forall hi₁)))
    (radialSubpower_mul (radialSubpower_const 3) hD)

/-- The actual affine coefficient stays in the enlarged comoving annulus.
Its fixed-order weighted Riesz norm has an endpoint-explicit inverse-length
bound, quadratic in the original incident direction. -/
theorem menu_annular_riesz {c : Constants} (A : Shear c) :
    ∃ D : ℕ → ℝ → ℝ, (∀ m R, 0 ≤ D m R) ∧ (∀ m, subpower atTop id (D m) 0) ∧
      ∀ {R : ℝ} (hR : 0 < R) (d : realFrameSpace),
      (∀ᵐ k ∂volume, ¬(incidentLower R / length c R ≤ ‖k‖ ∧
          ‖k‖ ≤ incidentUpper R / length c R) → frameRep d k = 0) → ∀ m : ℕ,
      let P := (A.form d).pullback (dilationFrame (physicalLength_pos c hR))
      Amplitude (weightAmp (labelWeight m) (configuration (P.drift 1))) ∧
        normAmp (weightAmp (labelWeight m) (configuration (P.drift 1))) ≤
          D m R / length c R * ‖d‖^2 := by
  obtain ⟨D, hD, hSub, hFlat⟩ := menu_annular_flattening A
  have hBudget (m : ℕ) (R : ℝ) : 0 ≤ rieszBudget c D m R := by
    unfold rieszBudget
    positivity [zero_le_one.trans (outerRadius_one_le c R), innerRadius_pos c R, hD R]
  refine ⟨rieszBudget c D, hBudget, rieszBudget_subpower c hSub, ?_⟩
  intro R hR d hd m
  let L := length c R
  let r := innerRadius c R
  let ρ := outerRadius c R
  have hL : 0 < L := physicalLength_pos c hR
  have hr : 0 < r := innerRadius_pos c R
  have hρ : 0 ≤ ρ := zero_le_one.trans (outerRadius_one_le c R)
  have hOp := (hFlat hR d whiteBasis hd).2
  obtain ⟨_, _, hDrift⟩ := rareReturn_annular_drift A (incidentLower_pos R)
    (zero_le_one.trans (incidentUpper_one_le R))
  have hSupport := (hDrift hL d whiteBasis hd 1 0).1.1
  let z := (A.form d).drift 1
  have hs : ∀ᵐ k ∂volume, ¬(r / L ≤ ‖k‖ ∧ ‖k‖ ≤ ρ / L) → frameRep z k = 0 := by
    simpa only [r, ρ, innerRadius, outerRadius, annularLog, z, div_div, mul_assoc, mul_comm L]
      using hSupport
  have hNorm : ‖(A.form d).L‖ ≤ 3 * (D R / L) * ‖d‖ ^ 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity [hD R])
    intro v
    rw [A.form_L, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    exact (mul_le_mul_of_nonneg_left (hOp d v) (by norm_num)).trans_eq (by
      change _ = 3 * (D R / length c R) * ‖d‖^2 * ‖v‖
      ring)
  have hz : ‖z‖ ≤ 3 * (D R / L) * ‖d‖^2 := by
    simpa only [z, abs_one, one_mul] using (norm_drift_le (A.form d) 1).trans (by
      simpa only [abs_one, one_mul] using hNorm)
  obtain ⟨hValid, hCost⟩ := weighted_configuration_band m hr hρ (undilated_configuration_support hL hs)
  dsimp only
  rw [drift_pullback]
  refine ⟨hValid, hCost.trans ?_⟩
  rw [(dilationFrame hL).symm.norm_map]
  refine (mul_le_mul_of_nonneg_left hz (by positivity)).trans_eq ?_
  unfold rieszBudget
  change ((1+ρ)^m * (1+r^(-3/4 : ℝ))) * (3 * (D R / L) * ‖d‖^2) =
    ((1+ρ)^m * (1+(r⁻¹)^(3/4 : ℝ))) * (3 * D R) / L * ‖d‖^2
  rw [show (-3/4 : ℝ) = -(3/4) by ring, Real.rpow_neg hr.le, Real.inv_rpow hr.le]
  ring

theorem literal_quadrature_riesz {c : Constants} (A : Shear c) :
    ∃ D : ℕ → ℝ → ℝ, (∀ m, subpower atTop id (D m) 0) ∧
      ∀ {F : Barrier} {R T a₀ a₁ : ℝ}
      (L : Catch (receiptDesign (receiptMenu F) R) R T a₀ a₁) (H : Harmonics)
      (hR : 0 < R) (j : Fin L.count × Bool) (m : ℕ),
      let P := (A.form (shift (quadrature L c H j))).pullback (dilationFrame (physicalLength_pos c hR))
      Amplitude (weightAmp (labelWeight m) (configuration (P.drift 1))) ∧
        normAmp (weightAmp (labelWeight m) (configuration (P.drift 1))) ≤ D m R / length c R := by
  obtain ⟨D, hD, hSub, hRiesz⟩ := menu_annular_riesz A
  refine ⟨fun m R => 4 * D m R, fun m => radialSubpower_mul (radialSubpower_const 4) (hSub m), ?_⟩
  intro F R T a₀ a₁ L H hR j m
  let d := shift (quadrature L c H j)
  obtain ⟨hValid, hCost⟩ := hRiesz hR d (menu_quadrature_support L H hR j) m
  have hdSq : ‖d‖ ^ 2 ≤ 4 := by
    calc
      ‖d‖ ^ 2 ≤ (2 : ℝ)^2 := pow_le_pow_left₀ (norm_nonneg _) (packet_shift_norm L c H hR j) 2
      _ = 4 := by norm_num
  exact ⟨hValid, hCost.trans ((mul_le_mul_of_nonneg_left hdSq
    (div_nonneg (hD m R) (physicalLength_pos c hR).le)).trans_eq (by ring))⟩

end QG.Scalar.Binding.ReceiptWickUniformCosts
