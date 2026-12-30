import QG.Scalar.Integration.ClockCoordinates.RegisteredLineKeyAnalysis
import QG.Scalar.BlackHoles.Binding.Occupation.NativeWindow

/-! The square partition of the native mass and fraction rows on the high dyadic band. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped Classical ENNReal

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH ScalarModel.Null Recognition
open Canonical.Aperture (massRange)
open QG.Scalar.Binding.NativeHats (tent_affine_boundedBorel tent_partition folded_boundedBorel
  folded_partition_of_mesh)
open QG.Scalar.Microscopic.ClockAnalysisDilation (spectral_square_partition nonpositive_centre_zero)
open private forward_star from QG.Oscillator.Dynamics

set_option autoImplicit false

variable {H : Hilbert} (s : Schedule) (j : ℕ) (C : Spectrum H)
    (P : Op H) (Z : ℝ → Spectrum H)

private theorem lineBand_law_support
    (hBand : C.P (Icc (r j / 2) (2 * r j)) * P = P) (v : H.E) :
    ∀ᵐ e ∂C.law (P v), e ∈ Icc (r j / 2) (2 * r j) := by
  let E := Icc (r j / 2) (2 * r j)
  have hE : MeasurableSet E := measurableSet_Icc
  have hFix : C.P E (P v) = P v := DFunLike.congr_fun hBand v
  apply ae_iff.mpr
  apply (lawZero C hE.compl _).mpr
  calc
    C.P Eᶜ (P v) = C.P Eᶜ (C.P E (P v)) := congrArg (C.P Eᶜ) hFix.symm
    _ = 0 := by
      rw [← boundedInd C hE.compl, ← boundedInd C hE,
        boundedMul C (indBB hE.compl) (indBB hE), mulInd, compl_inter_self,
        boundedInd C MeasurableSet.empty]
      exact (lawZero C MeasurableSet.empty _).mp measure_empty

/-- The mass multiplier kills the whole row outside the high-dyad aperture. -/
theorem lineAnalyse_zero (hj : 10 ≤ j)
    (hBand : C.P (Icc (r j / 2) (2 * r j)) * P = P)
    {b : ℝ} (hb : b ∉ massRange j) (z : ℝ) :
    lineAnalyse s j C P Z b z = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  have h := boundedCongr C (v := P v) (tent_affine_boundedBorel b (BH.weight s j))
    (indBB MeasurableSet.empty)
  rw [boundedInd C MeasurableSet.empty] at h
  have hZero : C.bounded (fun e => (tent ((e - b) / BH.weight s j) : ℂ)) (P v) = 0 := by
    refine (h ?_).trans ((lawZero C MeasurableSet.empty _).mp measure_empty)
    filter_upwards [lineBand_law_support j C P hBand v] with e he
    simp only [QG.Scalar.Binding.NativeWindow.tent_zero s hj hb he, Complex.ofReal_zero, ind, indicator_empty]
  simp only [lineAnalyse, mul_apply_eq_comp, hZero, map_zero, zero_apply]

private abbrev LinePositiveMass :=
  {b : ℝ // 0 < b ∧ ∃ k : ℤ, b = (k : ℝ) * BH.weight s j}

private abbrev LineFractionCentre :=
  {z : ℝ // ∃ n : ℕ, z = (n : ℝ) * s.ζ j ∧ z ≤ 1 / 8}

private abbrev LineKeys :=
  {p : ℝ × ℝ // 0 < p.1 ∧ (∃ k : ℤ, p.1 = (k : ℝ) * BH.weight s j) ∧
    ∃ n : ℕ, p.2 = (n : ℝ) * s.ζ j ∧ p.2 ≤ 1 / 8}

private def positiveMassEquiv : {k : ℤ // 0 < k} ≃ LinePositiveMass s j := by
  have hW : 0 < BH.weight s j := by unfold BH.weight gain r; positivity
  refine Equiv.ofBijective (fun k => ⟨(k.val : ℝ) * BH.weight s j,
    mul_pos (by exact_mod_cast k.property) hW, k.val, rfl⟩) ⟨?_, ?_⟩
  · intro k l h
    have h' := congrArg Subtype.val h
    apply Subtype.ext
    exact_mod_cast (mul_right_cancel₀ hW.ne' h')
  · rintro ⟨b, hb, k, rfl⟩
    have hk : 0 < k := by exact_mod_cast (pos_of_mul_pos_left hb hW.le)
    exact ⟨⟨k, hk⟩, rfl⟩

private def separatedKeys : LinePositiveMass s j × LineFractionCentre s j ≃ LineKeys s j where
  toFun p := ⟨(p.1.val, p.2.val), p.1.property.1, p.1.property.2, p.2.property⟩
  invFun p := (⟨p.val.1, p.property.1, p.property.2.1⟩, ⟨p.val.2, p.property.2.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem ennreal_square_sum {ι : Type} {q : ι → ℝ} {a : ℝ}
    (h : HasSum (fun i => (q i)^2) (a^2)) :
    (∑' i, ENNReal.ofReal ((q i)^2)) = ENNReal.ofReal (a^2) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg (q i)) h.summable, h.tsum_eq]

private theorem fractionPartition [Countable (LineFractionCentre s j)] (hs : mesh s)
    (b : ℝ) (v : H.E) :
    HasSum (fun z : LineFractionCentre s j => ‖lineAnalyse s j C P Z b z.val v‖ ^ 2)
      (‖C.bounded (fun e => (tent ((e - b) / BH.weight s j) : ℂ)) (P v)‖ ^ 2) := by
  let T := uStar s b
  let A := C.bounded (fun e => (tent ((e - b) / BH.weight s j) : ℂ))
  let U := QG.Oscillator.waitUnitary 1 C T
  obtain ⟨hw, N, hN⟩ := hs.2.2 j
  have hAdj (u : H.E) : ‖(C.bounded (forward 1 T)).adjoint u‖ = ‖u‖ := by
    rw [boundedAdj C (forwardBB _ _), forward_star]
    exact (QG.Oscillator.waitUnitary 1 C (-T)).norm_map u
  have hSum := spectral_square_partition (Z b)
    (fun (z : LineFractionCentre s j) e => (folded (s.ζ j) e z.val : ℂ))
    (fun z => folded_boundedBorel (s.ζ j) z.val) (U (A (P v)))
    (ae_of_all _ (folded_partition_of_mesh hw hN))
  rw [U.norm_map] at hSum
  refine hSum.congr_fun fun z => ?_
  symm
  simp only [lineAnalyse, mul_apply_eq_comp, show uStar s b = T from rfl, hAdj]
  rfl

private theorem allKeysPartition (hs : mesh s) (hj : 3 ≤ j)
    (hBand : C.P (Icc (r j / 2) (2 * r j)) * P = P) (v : H.E) :
    (∑' p : LineKeys s j, ENNReal.ofReal (‖lineAnalyse s j C P Z p.val.1 p.val.2 v‖ ^ 2)) =
      ENNReal.ofReal (‖P v‖ ^ 2) := by
  let W := BH.weight s j
  let A (b : LinePositiveMass s j) (e : ℝ) : ℂ := tent ((e - b.val) / W)
  let _ : Countable (LinePositiveMass s j) := Countable.of_equiv _ (positiveMassEquiv s j)
  have hFractionCountable : ({z : ℝ | ∃ n : ℕ, z = n * s.ζ j ∧ z ≤ 1 / 8}).Countable := by
    apply (Set.countable_range (fun n : ℕ => (n : ℝ) * s.ζ j)).mono
    rintro z ⟨n, hn, _⟩
    exact ⟨n, hn.symm⟩
  let _ : Countable (LineFractionCentre s j) := hFractionCountable.to_subtype
  have hW : 0 < W := by dsimp [W]; unfold BH.weight gain r; positivity
  have hMassSum : ∀ᵐ e ∂C.law (P v),
      (∑' b, ENNReal.ofReal (‖A b e‖ ^ 2)) = 1 := by
    filter_upwards [lineBand_law_support j C P hBand v] with e he
    rw [← (positiveMassEquiv s j).tsum_eq (fun b => ENNReal.ofReal (‖A b e‖ ^ 2))]
    change (∑' k : {k : ℤ // 0 < k},
      ENNReal.ofReal (‖(tent ((e - (k.val : ℝ) * W) / W) : ℂ)‖ ^ 2)) = 1
    refine (tsum_subtype {k : ℤ | 0 < k}
      (fun k => ENNReal.ofReal (‖(tent ((e - (k : ℝ) * W) / W) : ℂ)‖ ^ 2))).trans ?_
    rw [← tent_partition (e / W)]
    apply tsum_congr
    intro k
    have heq : (e - (k : ℝ) * W) / W = e / W - k := by field_simp
    by_cases hk : 0 < k
    · rw [Set.indicator_of_mem (show k ∈ {k : ℤ | 0 < k} from hk)]
      rw [heq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · rw [Set.indicator_of_notMem (show k ∉ {k : ℤ | 0 < k} from hk)]
      have h0 : (k : ℝ) * W ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast le_of_not_gt hk) hW.le
      rw [← heq, nonpositive_centre_zero s hj h0 he.1]
      simp
  have hMass := spectral_square_partition C A
    (fun b => tent_affine_boundedBorel b.val W) (P v) hMassSum
  rw [← (separatedKeys s j).tsum_eq
    (fun p => ENNReal.ofReal (‖lineAnalyse s j C P Z p.val.1 p.val.2 v‖ ^ 2)),
    ENNReal.tsum_prod']
  calc
    _ = ∑' b : LinePositiveMass s j, ENNReal.ofReal (‖C.bounded (A b) (P v)‖ ^ 2) := by
      apply tsum_congr
      intro b
      exact ennreal_square_sum (fractionPartition s j C P Z hs b.val v)
    _ = _ := ennreal_square_sum hMass

/-- Summing the squared row norms over the eligible native keys recovers the
squared norm of the band-supported input. -/
theorem lineAnalyse_partition (hs : mesh s) (hj : 10 ≤ j)
    (hBand : C.P (Icc (r j / 2) (2 * r j)) * P = P) (v : H.E) :
    (∑' p : {p : ℝ × ℝ // (0 < p.1 ∧ (∃ k : ℤ, p.1 = (k : ℝ) * BH.weight s j) ∧
        ∃ n : ℕ, p.2 = (n : ℝ) * s.ζ j ∧ p.2 ≤ 1 / 8) ∧ (10 ≤ j → p.1 ∈ massRange j)},
      ENNReal.ofReal (‖lineAnalyse s j C P Z p.val.1 p.val.2 v‖ ^ 2)) =
      ENNReal.ofReal (‖P v‖ ^ 2) := by
  let aperture : Set (LineKeys s j) := {p | 10 ≤ j → p.val.1 ∈ massRange j}
  let f (p : LineKeys s j) := ENNReal.ofReal (‖lineAnalyse s j C P Z p.val.1 p.val.2 v‖ ^ 2)
  let rekey : (↥aperture) ≃ {p : ℝ × ℝ // (0 < p.1 ∧
      (∃ k : ℤ, p.1 = (k : ℝ) * BH.weight s j) ∧
      ∃ n : ℕ, p.2 = (n : ℝ) * s.ζ j ∧ p.2 ≤ 1 / 8) ∧ (10 ≤ j → p.1 ∈ massRange j)} :=
    { toFun := fun p => ⟨p.val.val, p.val.property, p.property⟩
      invFun := fun p => ⟨⟨p.val, p.property.1⟩, p.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← rekey.tsum_eq]
  change (∑' p : ↥aperture, f p.val) = _
  rw [tsum_subtype]
  calc
    (∑' p, aperture.indicator f p) = ∑' p, f p := by
      apply tsum_congr
      intro p
      by_cases hp : p ∈ aperture
      · exact indicator_of_mem hp f
      · have hb : p.val.1 ∉ massRange j := fun hb => hp (fun _ => hb)
        rw [indicator_of_notMem hp, show f p = 0 by
          simp [f, lineAnalyse_zero s j C P Z hj hBand hb]]
    _ = _ := allKeysPartition s j C P Z hs (by omega) hBand v

end QG.Scalar.Integration.RegisteredClockBlocks
