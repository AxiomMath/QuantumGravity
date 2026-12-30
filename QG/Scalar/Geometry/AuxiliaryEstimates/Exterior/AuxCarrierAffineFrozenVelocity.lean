import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierAffineFrozenForcing
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierAffineFrozenTimeBlock

/-! One fewer ordinary derivative of the exact projected velocity
row is paid by the full rate energy and the configuration increment. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxHeartbeats 2800000
set_option maxRecDepth 3500

open private carrierRootNorm carrierRootNorm_add_le from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFixedScaleProducts
open private carrierRootNorm_affine_linear_row_le from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierAffineFrozenForcing

/-- Uniform in the projection, the actual differentiated time rate
costs one fewer derivative than the controlled spatial rates. Low
Fourier (L^1) prices are supplied by the original order-ten bounds. -/
theorem exists_carrierRootNorm_compressedField_affine_fixed_scale {c : Constants} (d : ℕ)
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (Q L : ℝ) (hL : 0 ≤ L) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (s n : ℕ) (a : ReducedComponent → HarmonicLp 1)
      (u : CylinderReducedState) (j : ReducedComponent) (X : ℝ), 1 ≤ X →
    let A := configurationSources s n a u
    let C := cylinderUndividedCoefficient P M s A
    let C₀ := cylinderUndividedCoefficient P M s a
    let v (b : Index) := cylinderCompressedField P M s n Q a u (.inr (b,j))
    (∀ k, cylinderCut n (u (.inr k)) = u (.inr k)) →
    (∀ k, eLpNorm (carrierRootMode 1 1 (u (.inr k))) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal L) →
    (∀ k, carrierRootNorm (d+1) (u (.inr k)) ≤ ENNReal.ofReal (L*X)) →
    (∀ k, ‖C₀ k‖ₑ + ‖C k-C₀ k‖ₑ ≤ ENNReal.ofReal L) →
    (∀ k, eLpNorm (carrierRootMode 1 d (C₀ k)) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal L) →
    (∀ k, carrierRootNorm d (⇑(C k-C₀ k)) ≤ ENNReal.ofReal (L*X)) →
    ‖C₀ none‖ + ‖C none-C₀ none‖ ≤ 1/4 →
    eLpNorm (v 0) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal L →
    eLpNorm (v 0) 2 phaseFrequencyMeasure ≤ ENNReal.ofReal L →
    ∀ b, carrierRootNorm d (v b) ≤ ENNReal.ofReal (K*X) := by
  classical
  let l := ENNReal.ofReal L
  let N := ENNReal.ofReal (1+|Q|)
  let G₀ := ∑ i : Axis, ∑ b : Index, ‖(reducedPrincipal 0 i b : ℂ)‖ₑ
  obtain ⟨Kq,hKq,hQuadratic⟩ := exists_carrierRootNorm_undividedQuadratic_affine d P M l ENNReal.ofReal_lt_top
  obtain ⟨Kc,hKc,hConv⟩ := exists_carrierRootNorm_affine_convolution_le d
  obtain ⟨Kt,hKt,hTime⟩ := exists_cylinderTimeBlock_inverse_affine_fixed_scale_bound d
  let Kp := (Fintype.card Axis : ℝ≥0∞) * (Fintype.card Index : ℝ≥0∞) *
    (G₀*(N*l) + 2*(l*(N*l)) + Kc*(l*(N*l)+(N*l)*l))
  have hNl : N*l < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hG₀ : G₀ < ∞ := ENNReal.sum_lt_top.mpr fun _ _ =>
    ENNReal.sum_lt_top.mpr fun _ _ => enorm_lt_top
  have hl : l < ∞ := ENNReal.ofReal_lt_top
  have hKp : Kp < ∞ := ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (ENNReal.natCast_lt_top _))
    (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hG₀ hNl,
      ENNReal.mul_lt_top (by norm_num) (ENNReal.mul_lt_top hl hNl)⟩,
      ENNReal.mul_lt_top hKc (ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top hl hNl,ENNReal.mul_lt_top hNl hl⟩)⟩)
  let K := max ((N*l).toReal) (2*((Kp+Kq).toReal + Kt*(2*L*L)))
  refine ⟨K,ENNReal.toReal_nonneg.trans (le_max_left _ _),?_⟩
  intro s n a u j X hX₁ A C C₀ v hCut hLow hHigh hC₀ hC₁ hCΔ hMass hLowV hLowV₂ b
  have hX : 0 ≤ X := zero_le_one.trans hX₁
  let W := ENNReal.ofReal X
  have hLW : ENNReal.ofReal (L*X) = l*W := ENNReal.ofReal_mul hL
  have h0 (k : ReducedRate) : eLpNorm (u (.inr k)) 1 phaseFrequencyMeasure ≤ l := by
    have he : carrierRootMode 1 0 (u (.inr k)) = ⇑(u (.inr k)) := by
      funext p
      simp only [carrierRootMode,pow_zero,Complex.ofReal_one,one_mul]
    rw [← he]
    exact (eLpNorm_carrierRootMode_mono_order 1 (by decide : 0 ≤ 1)
      (Lp.stronglyMeasurable (u (.inr k))).measurable 1).trans (hLow k)
  have hHighD (k : ReducedRate) : carrierRootNorm d (u (.inr k)) ≤ l*W :=
    (eLpNorm_carrierRootMode_mono_order 1 (Nat.le_succ d)
      (Lp.stronglyMeasurable (u (.inr k))).measurable 2).trans ((hHigh k).trans_eq hLW)
  cases b using Fin.cases with
  | zero =>
    let D (i : Axis) (b : Index) := cylinderCutDerivative Q n i (u (.inr (b,j)))
    let Lq (k l : ReducedRate) := accelerationToCylinder s
      (rateProductL2 s (sourceRate s n u k) (sourceRate s n u l))
    let F := ∑ k : ReducedRate, ∑ l : ReducedRate,
      ((reducedQuadratic c 0 j k l : ℂ) • Lq k l + cylinderConvolution (C (some (.inr (j,k,l)))) (Lq k l))
    let G := ∑ i : Axis, ∑ b : Index,
      ((reducedPrincipal 0 i b : ℂ) • D i b + cylinderConvolution (C (some (.inl (i,b)))) (D i b))
    have hFlat (i : Axis) (b : Index) : ‖(reducedPrincipal 0 i b : ℂ)‖ₑ ≤ G₀ :=
      (Finset.single_le_sum (f := fun b => ‖(reducedPrincipal 0 i b : ℂ)‖ₑ)
        (fun _ _ => zero_le) (Finset.mem_univ b)).trans
        (Finset.single_le_sum (f := fun i : Axis => ∑ b : Index, ‖(reducedPrincipal 0 i b : ℂ)‖ₑ)
          (fun _ _ => zero_le) (Finset.mem_univ i))
    have hD₀ (i : Axis) (b : Index) : eLpNorm (D i b) 1 phaseFrequencyMeasure ≤ N*l := by
      have he : carrierRootMode 1 0 (D i b) = ⇑(D i b) := by
        funext p
        simp only [carrierRootMode,pow_zero,Complex.ofReal_one,one_mul]
      rw [← he]
      exact (eLpNorm_carrierRootMode_cutDerivative_le Q n 0 i (u (.inr (b,j))) 1).trans
        (mul_le_mul' le_rfl (hLow (b,j)))
    have hD₁ (i : Axis) (b : Index) : carrierRootNorm d (D i b) ≤ (N*l)*W :=
      (eLpNorm_carrierRootMode_cutDerivative_le Q n d i (u (.inr (b,j))) 2).trans
        ((mul_le_mul' le_rfl ((hHigh (b,j)).trans_eq hLW)).trans_eq (by rw [mul_assoc]))
    have hG : carrierRootNorm d G ≤ Kp*W :=
      carrierRootNorm_affine_linear_row_le d (fun i b => C (some (.inl (i,b))))
        (fun i b => C₀ (some (.inl (i,b)))) D (fun i b => (reducedPrincipal 0 i b : ℂ)) G₀ l l
        (N*l) (N*l) Kc W hConv hFlat (fun i b => hC₀ (some (.inl (i,b))))
        (fun i b => hC₁ (some (.inl (i,b))))
        (fun i b => (hCΔ (some (.inl (i,b)))).trans_eq hLW) hD₀ hD₁
    have hF : carrierRootNorm d F ≤ Kq*W :=
      (hQuadratic s n a u j W hCut h0 hHighD (fun k l => hC₀ (some (.inr (j,k,l))))
        (fun k l => hC₁ (some (.inr (j,k,l))))
        (fun k l => (hCΔ (some (.inr (j,k,l)))).trans_eq hLW)).1
    have hR : carrierRootNorm d (cylinderBeforeDivision P M s n Q a u j) ≤
        ENNReal.ofReal ((Kp+Kq).toReal*X) := by
      rw [cylinderBeforeDivision_eq_undividedRows]
      change carrierRootNorm d (G+F : CylinderL2) ≤ _
      refine ((carrierRootNorm_add_le d G F).trans (add_le_add hG hF)).trans_eq ?_
      rw [← add_mul,ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (ENNReal.add_lt_top.mpr ⟨hKp,hKq⟩).ne]
    have hV := hTime 1 n (C none) (C₀ none) hMass
      (cylinderBeforeDivision P M s n Q a u j)
      (mul_nonneg ENNReal.toReal_nonneg hX) hL (mul_nonneg hL hX) hL hL
      hR (hC₁ none) (hCΔ none) hLowV hLowV₂
    change carrierRootNorm d (v 0) ≤ _
    refine hV.trans (ENNReal.ofReal_le_ofReal ?_)
    have hLX : L ≤ L*X := le_mul_of_one_le_right hL hX₁
    have hBound : L*L + L*X*L ≤ (2*L*L)*X := by nlinarith [mul_le_mul_of_nonneg_right hLX hL]
    calc
      _ ≤ 2*((Kp+Kq).toReal*X + Kt*((2*L*L)*X)) := by
        gcongr
      _ = (2*((Kp+Kq).toReal + Kt*(2*L*L)))*X := by ring
      _ ≤ K*X := mul_le_mul_of_nonneg_right (le_max_right _ _) hX
  | succ b =>
    change carrierRootNorm d (cylinderCutDerivative Q n b (u (.inr (0,j)))) ≤ _
    refine (eLpNorm_carrierRootMode_cutDerivative_le Q n d b (u (.inr (0,j))) 2).trans ?_
    refine (mul_le_mul' le_rfl ((hHigh (0,j)).trans_eq hLW)).trans ?_
    rw [← mul_assoc,← ENNReal.ofReal_toReal (ENNReal.mul_lt_top
      (ENNReal.ofReal_lt_top : N < ∞) (ENNReal.ofReal_lt_top : l < ∞)).ne,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hX)

end QG.Scalar.Geometry.AuxiliaryPrice
