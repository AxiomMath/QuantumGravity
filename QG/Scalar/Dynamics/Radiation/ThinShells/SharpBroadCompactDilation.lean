import QG.Scalar.Dynamics.Radiation.ThinShells.SharpBroadWeightDilate
import QG.Scalar.Dynamics.Radiation.ThinShells.ClosingListBroadCompactDilate

/-! Total boundedness of weighted amplitude families under dilation on a compact interval. -/

noncomputable section

open Set MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields
open private pointMul_bound ampLp_real_smul from QG.Scalar.Fields.Operators.Infrared

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

private theorem broad_labelWeight_two_bound (k : Space3) (n : ℕ) (hn : n ≤ 2) :
    ‖k‖ ^ n ≤ (1 + ‖k‖) ^ (2 : ℕ) := by
  calc
    ‖k‖ ^ n ≤ (1 + ‖k‖) ^ n := pow_le_pow_left₀ (norm_nonneg _) (by linarith) _
    _ ≤ _ := pow_le_pow_right₀ (by simp) hn

private theorem broad_dilated_weight_coefficients {l : ℝ} (hl : 0 < l) (k : Space3) :
    labelWeight 2 k =
      (1 + l⁻¹ * ‖l • k‖) ^ (2 : ℕ) * (1 + l ^ (3/4 : ℝ) * ‖l • k‖ ^ (-3/4 : ℝ)) := by
  have hNorm : ‖l • k‖ = l * ‖k‖ := by rw [norm_smul, Real.norm_of_nonneg hl.le]
  have hCoeff : l ^ (3/4 : ℝ) * l ^ (-3/4 : ℝ) = 1 := by
    rw [← Real.rpow_add hl]
    norm_num
  rw [labelWeight, hNorm, Real.mul_rpow hl.le (norm_nonneg _), ← mul_assoc (l⁻¹),
    inv_mul_cancel₀ hl.ne', one_mul, ← mul_assoc (l ^ (3/4 : ℝ)), hCoeff, one_mul]

private theorem broad_weighted_orbit_continuous {f : Amp} (hf : Amplitude f)
    (hfW : Amplitude (weightAmp (labelWeight 2) f)) :
    Continuous (fun l : Ioi (0 : ℝ) => ampLp (weightAmp (labelWeight 2) (dilate l f))) := by
  let moment (w : Space3 → ℝ) (n : ℕ) := weightAmp (fun k => ‖k‖ ^ n * w k) f
  let regular : Space3 → ℝ := fun _ => 1
  let singular : Space3 → ℝ := fun k => ‖k‖ ^ (-3/4 : ℝ)
  have hMoment {w : Space3 → ℝ} (hw : Measurable w) (h₀ : ∀ k, 0 ≤ w k)
      (h₁ : ∀ k, w k ≤ 1 + singular k) (n : ℕ) (hn : n ≤ 2) :
      Amplitude (moment w n) := by
    have hm : Measurable (fun k : Space3 => ‖k‖ ^ n * w k) := by fun_prop
    refine (pointMul_bound (v := fun k => (labelWeight 2 k : ℂ)) hf
      (Complex.continuous_ofReal.measurable.comp hm) hfW (K := 1) fun k => ?_).1
    change ‖((‖k‖ ^ n * w k : ℝ) : ℂ)‖ ≤ 1 * ‖(labelWeight 2 k : ℂ)‖
    rw [one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg k) n) (h₀ k)),
      Real.norm_of_nonneg (show 0 ≤ labelWeight 2 k by unfold labelWeight; positivity), labelWeight]
    exact mul_le_mul (broad_labelWeight_two_bound k n hn) (h₁ k) (h₀ k) (by positivity)
  have hRegular (n : ℕ) (hn : n ≤ 2) : Amplitude (moment regular n) :=
    hMoment measurable_const (fun _ => zero_le_one)
      (fun k => le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg k) _)) n hn
  have hSingular (n : ℕ) (hn : n ≤ 2) : Amplitude (moment singular n) :=
    hMoment (by change Measurable (fun k : Space3 => ‖k‖ ^ (-3/4 : ℝ)); fun_prop)
      (fun k => Real.rpow_nonneg (norm_nonneg k) _)
      (fun _ => le_add_of_nonneg_left zero_le_one) n hn
  let quadratic (w : Space3 → ℝ) (l : Ioi (0 : ℝ)) : Amp :=
    dilate l (moment w 0) + (2 * (l : ℝ)⁻¹) • dilate l (moment w 1) +
      ((l : ℝ)⁻¹ ^ (2 : ℕ)) • dilate l (moment w 2)
  have hQuadratic (w : Space3 → ℝ) (hw : ∀ n ≤ 2, Amplitude (moment w n))
      (l : Ioi (0 : ℝ)) : Amplitude (quadratic w l) :=
    amplitude_add (amplitude_add (dilate_valid l.property (hw 0 (by decide)))
      (line_valid (dilate_valid l.property (hw 1 (by decide))) _))
      (line_valid (dilate_valid l.property (hw 2 le_rfl)) _)
  have hContinuous (w : Space3 → ℝ) (hw : ∀ n ≤ 2, Amplitude (moment w n)) :
      Continuous (fun l => ampLp (quadratic w l)) := by
    have hInv : Continuous (fun l : Ioi (0 : ℝ) => (l : ℝ)⁻¹) :=
      continuous_subtype_val.inv₀ fun l => l.property.ne'
    have hEval (l : Ioi (0 : ℝ)) :
        ampLp (quadratic w l) = ampLp (dilate l (moment w 0)) +
          (2 * (l : ℝ)⁻¹) • ampLp (dilate l (moment w 1)) +
          ((l : ℝ)⁻¹ ^ (2 : ℕ)) • ampLp (dilate l (moment w 2)) := by
      have h0 := dilate_valid l.property (hw 0 (by decide))
      have h1 := dilate_valid l.property (hw 1 (by decide))
      have h2 := dilate_valid l.property (hw 2 le_rfl)
      simp only [quadratic, ampLp_add (amplitude_add h0 (line_valid h1 _)) (line_valid h2 _),
        ampLp_add h0 (line_valid h1 _), ampLp_real_smul _ h1, ampLp_real_smul _ h2]
    simp_rw [hEval]
    exact ((Geometry.ampLp_dilate_continuous (hw 0 (by decide))).add
      ((continuous_const.mul hInv).smul (Geometry.ampLp_dilate_continuous (hw 1 (by decide))))).add
      ((hInv.pow 2).smul (Geometry.ampLp_dilate_continuous (hw 2 le_rfl)))
  have hEval (l : Ioi (0 : ℝ)) :
      ampLp (weightAmp (labelWeight 2) (dilate l f)) =
        ampLp (quadratic regular l) + (l : ℝ) ^ (3/4 : ℝ) • ampLp (quadratic singular l) := by
    have hExpand : weightAmp (labelWeight 2) (dilate l f) =
        quadratic regular l + (l : ℝ) ^ (3/4 : ℝ) • quadratic singular l := by
      funext k i
      simp only [quadratic, moment, regular, singular, weightAmp, dilate, Pi.smul_apply,
        Pi.add_apply, Complex.real_smul, smul_eq_mul, pow_zero, pow_one, mul_one, one_mul]
      rw [broad_dilated_weight_coefficients l.property k]
      push_cast
      ring
    rw [hExpand, ampLp_add (hQuadratic _ hRegular l) (line_valid (hQuadratic _ hSingular l) _),
      ampLp_real_smul _ (hQuadratic _ hSingular l)]
  simp_rw [hEval]
  exact (hContinuous _ hRegular).add
    ((continuous_subtype_val.rpow_const fun l => Or.inl l.property.ne').smul
      (hContinuous _ hSingular))

private theorem broad_weighted_dilate_dist {l : ℝ} (hl : 1 ≤ l) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g)
    (hfW : Amplitude (weightAmp (labelWeight 2) f))
    (hgW : Amplitude (weightAmp (labelWeight 2) g)) :
    dist (ampLp (weightAmp (labelWeight 2) (dilate l f)))
        (ampLp (weightAmp (labelWeight 2) (dilate l g))) ≤
      l ^ (3/4 : ℝ) * dist (ampLp (weightAmp (labelWeight 2) f))
        (ampLp (weightAmp (labelWeight 2) g)) := by
  obtain ⟨B, hB, hMap⟩ := broad_weight_dilate hl 2
  rw [← (hMap hf hfW).2, ← (hMap hg hgW).2, dist_eq_norm, ← map_sub, dist_eq_norm]
  exact (B.le_opNorm _).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))

/-- The order-two weighted dilates of a totally bounded family remain totally
bounded in the one-particle norm, uniformly over scales in `[1,T]`. -/
theorem broad_compact_dilation {C : Set RealFrameAmbient} (hC : TotallyBounded C) (T : ℝ) :
    TotallyBounded {u : RealFrameAmbient | ∃ l ∈ Icc (1 : ℝ) T, ∃ f : Amp,
      Amplitude f ∧ Amplitude (weightAmp (labelWeight 2) f) ∧
      ampLp (weightAmp (labelWeight 2) f) ∈ C ∧
      ampLp (weightAmp (labelWeight 2) (dilate l f)) = u} := by
  let W := weightAmp (labelWeight 2)
  let A : Set RealFrameAmbient := {u | u ∈ C ∧ ∃ f : Amp,
    Amplitude f ∧ Amplitude (W f) ∧ ampLp (W f) = u}
  have hA : TotallyBounded A := hC.subset fun _ hu => hu.1
  let I := Icc (1 : ℝ) T
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let positive (l : I) : Ioi (0 : ℝ) := ⟨l, zero_lt_one.trans_le l.property.1⟩
  have hPositive : Continuous positive := continuous_subtype_val.subtype_mk _
  let K := (max 1 T) ^ (3/4 : ℝ)
  have hK : 0 < K := Real.rpow_pos_of_pos (zero_lt_one.trans_le (le_max_left _ _)) _
  refine Metric.totallyBounded_iff.mpr fun ε hε => ?_
  obtain ⟨S, hSA, hS, hCover⟩ :=
    Metric.finite_approx_of_totallyBounded hA (ε / (2*K)) (by positivity)
  have hCentre (x : S) : ∃ g : Amp, Amplitude g ∧ Amplitude (W g) ∧
      ampLp (W g) = x.val := (hSA x.property).2
  choose g hg hgW hgEq using hCentre
  let orbit (x : S) (l : I) := ampLp (W (dilate (l : ℝ) (g x)))
  have hOrbitContinuous (x : S) : Continuous (orbit x) := by
    change Continuous ((fun l : Ioi (0 : ℝ) =>
      ampLp (W (dilate (l : ℝ) (g x)))) ∘ positive)
    exact (broad_weighted_orbit_continuous (hg x) (hgW x)).comp hPositive
  let : Finite S := hS.to_subtype
  let U := ⋃ x : S, range (orbit x)
  have hU : IsCompact U := isCompact_iUnion fun x => isCompact_range (hOrbitContinuous x)
  obtain ⟨R, hR, hOrbitCover⟩ :=
    Metric.totallyBounded_iff.mp hU.totallyBounded (ε/2) (half_pos hε)
  refine ⟨R, hR, ?_⟩
  rintro _ ⟨l, hl, f, hf, hfW, hfC, rfl⟩
  have hfA : ampLp (W f) ∈ A := ⟨hfC, f, hf, hfW, rfl⟩
  obtain ⟨z, hz, hDist⟩ := mem_iUnion₂.mp (hCover hfA)
  let x : S := ⟨z, hz⟩
  let L : I := ⟨l, hl⟩
  have hNear : dist (ampLp (W (dilate l f))) (orbit x L) < ε/2 := by
    have hScale : l ^ (3/4 : ℝ) ≤ K := Real.rpow_le_rpow
      (zero_le_one.trans hl.1) (hl.2.trans (le_max_right _ _)) (by norm_num)
    have hSmall : K * dist (ampLp (W f)) z < ε/2 := by
      have h := (lt_div_iff₀ (show 0 < 2*K by positivity)).mp (Metric.mem_ball.mp hDist)
      linarith only [show dist (ampLp (W f)) z * (2*K) =
        2 * (K * dist (ampLp (W f)) z) by ring, h]
    change dist (ampLp (W (dilate l f))) (ampLp (W (dilate l (g x)))) < ε/2
    apply (broad_weighted_dilate_dist hl.1 hf (hg x) hfW (hgW x)).trans_lt
    change l ^ (3/4 : ℝ) * dist (ampLp (W f)) (ampLp (W (g x))) < ε/2
    rw [hgEq x]
    exact (mul_le_mul_of_nonneg_right hScale dist_nonneg).trans_lt hSmall
  have hOrbit : orbit x L ∈ U := mem_iUnion.mpr ⟨x, mem_range_self L⟩
  obtain ⟨y, hy, hOrbitDist⟩ := mem_iUnion₂.mp (hOrbitCover hOrbit)
  refine mem_iUnion₂.mpr ⟨y, hy, Metric.mem_ball.mpr ?_⟩
  exact (dist_triangle _ (orbit x L) y).trans_lt
    ((add_lt_add hNear (Metric.mem_ball.mp hOrbitDist)).trans_eq (add_halves ε))

end QG.Scalar.Dynamics.Radiation
