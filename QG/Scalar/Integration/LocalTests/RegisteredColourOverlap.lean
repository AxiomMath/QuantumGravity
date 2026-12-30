import QG.Scalar.Integration.Splitting.RegisteredConversionAngle
import QG.Scalar.Fields.Returns.Closing.RareReturnOuterCountGuards
import QG.Scalar.Scattering.RadialRegistration
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialShellSum

/-! The fourfold overlap estimate for the two physical energy placements. -/

noncomputable section

open MeasureTheory Set ContinuousLinearMap
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral
open Scattering.RadialRegistration (base)
open RegisteredConversionWindow
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private boundedNormSq from QG.Spectral.Continuous
open private outer_energy_multiplier_finiteCount from QG.Scalar.Fields.Returns.Closing.RareReturnOuterCountGuards

set_option autoImplicit false

private abbrev energy (c : Constants) : Spectrum completedHilbert := (base c).F.energy

private abbrev narrowSquare (c : Constants) (s : Schedule) (j : ℕ) (e : ℝ) : ℂ :=
  narrow c s j e * narrow c s j e

private theorem narrowSquare_borel (c : Constants) (s : Schedule) (j : ℕ) :
    IsBoundedBorel (narrowSquare c s j) :=
  bbMul (narrow_borel c s j) (narrow_borel c s j)

/-- The two exterior energy placements of the same interior, with the
prescribed coefficient one half. -/
def polarized (c : Constants) (s : Schedule) (j : ℕ) (A : Op completedHilbert) :
    Op completedHilbert :=
  let E := energy c
  let N := E.bounded (fun e => narrow c s j e * narrow c s j e)
  let W := E.bounded (wide c j)
  (1 / 2 : ℂ) • (N * A * W + W * A * N)

theorem polarized_apply (c : Constants) (s : Schedule) (j : ℕ)
    (A : Op completedHilbert) (v : completedHilbert.E) :
    let E : Spectrum completedHilbert := (base c).F.energy
    let N := E.bounded (fun e => narrow c s j e * narrow c s j e)
    let W := E.bounded (wide c j)
    polarized c s j A v = (1 / 2 : ℂ) • (N (A (W v)) + W (A (N v))) := rfl

private theorem narrowSquare_selfAdjoint (c : Constants) (s : Schedule) (j : ℕ) :
    IsSelfAdjoint ((energy c).bounded (narrowSquare c s j)) := by
  change ((energy c).bounded (narrowSquare c s j)).adjoint = _
  rw [boundedAdj _ (narrowSquare_borel c s j)]
  congr 1
  funext e
  change star (narrow c s j e * narrow c s j e) = _
  simp [narrowSquare, narrow]

private theorem wide_selfAdjoint (c : Constants) (j : ℕ) :
    IsSelfAdjoint ((energy c).bounded (wide c j)) := by
  change ((energy c).bounded (wide c j)).adjoint = _
  rw [boundedAdj _ (wide_borel c j)]
  congr 1
  funext e
  exact Complex.conj_ofReal _

/-- Adjoint exchanges the two placements of a self-adjoint interior. -/
theorem polarized_selfAdjoint (c : Constants) (s : Schedule) (j : ℕ) {A : Op completedHilbert}
    (hA : IsSelfAdjoint A) : IsSelfAdjoint (polarized c s j A) := by
  let N := (energy c).bounded (narrowSquare c s j)
  let W := (energy c).bounded (wide c j)
  have hHalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
  change star ((1 / 2 : ℂ) • (N * A * W + W * A * N)) = _
  change _ = (1 / 2 : ℂ) • (N * A * W + W * A * N)
  have hN : star N = N := (narrowSquare_selfAdjoint c s j).star_eq
  have hW : star W = W := (wide_selfAdjoint c j).star_eq
  simp only [star_smul, star_add, star_mul, hN, hW, hA.star_eq, hHalf, mul_assoc]
  rw [add_comm]

private def wideSupport (c : Constants) (j : ℕ) : Set ℝ :=
  Ioo (c.mass * r j / 4) (4 * (c.mass * r j))

private theorem wideSupport_measurable (c : Constants) (j : ℕ) :
    MeasurableSet (wideSupport c j) := measurableSet_Ioo

private theorem wide_off_support {c : Constants} {j : ℕ} {e : ℝ} (he : e ∉ wideSupport c j) :
    wide c j e = 0 := by
  apply wide_zero_outside
  intro h
  have hScale : 0 < c.mass * r j := mul_pos (mass_pos c) (by unfold r; positivity)
  have h₁ := (lt_div_iff₀ hScale).mp h.1
  have h₂ := (div_lt_iff₀ hScale).mp h.2
  exact he ⟨by linarith only [h₁], h₂⟩

private theorem wideSupport_card_le_four (c : Constants) (I : Finset ℕ) (e : ℝ) :
    ((I.filter fun j => e ∈ wideSupport c j).card : ℝ) ≤ 4 := by
  let J := I.filter fun j => e ∈ wideSupport c j
  change (J.card : ℝ) ≤ 4
  by_cases hJ : J.Nonempty
  · let k := J.min' hJ
    have hk : e ∈ wideSupport c k := (Finset.mem_filter.mp (J.min'_mem hJ)).2
    have hSub : J ⊆ Finset.Icc k (k + 3) := by
      intro j hj
      refine Finset.mem_Icc.mpr ⟨J.min'_le j hj, ?_⟩
      by_contra! h
      have hp : (2 : ℝ) ^ (k + 4) ≤ (2 : ℝ) ^ j :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hLow : c.mass * (2 : ℝ) ^ (k + 4) / 4 < e :=
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp (mass_pos c).le)
          (by norm_num)).trans_lt ((Finset.mem_filter.mp hj).2.1)
      have hHigh := hk.2
      change e < 4 * (c.mass * (2 : ℝ) ^ k) at hHigh
      rw [pow_add] at hLow
      norm_num at hLow
      nlinarith only [hLow, hHigh]
    have hc := Finset.card_le_card hSub
    rw [Nat.card_Icc] at hc
    exact_mod_cast (show J.card ≤ 4 by omega)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hJ]
    norm_num

private theorem wideProjection_sq_sum (c : Constants) (I : Finset ℕ) (v : completedHilbert.E) :
    ∑ j ∈ I, ‖(energy c).P (wideSupport c j) v‖ ^ 2 ≤ 4 * ‖v‖ ^ 2 := by
  let E := energy c
  let μ := E.law v
  let : IsFiniteMeasure μ := E.finite v
  have hFour : (∫ e, (4 : ℝ) ∂μ) = 4 * ‖v‖ ^ 2 := by
    rw [integral_const, smul_eq_mul, show μ.real univ = ‖v‖ ^ 2 from lawMass E v, mul_comm]
  have hb (j : ℕ) := indBB (wideSupport_measurable c j)
  have hi (j : ℕ) : Integrable (fun e => ‖ind (wideSupport c j) e‖ ^ 2) μ :=
    (E.domain _ (hb j).1 v).mp (graphBounded E (hb j) v).choose
  change ∑ j ∈ I, ‖E.P (wideSupport c j) v‖ ^ 2 ≤ 4 * ‖v‖ ^ 2
  simp_rw [← boundedInd E (wideSupport_measurable c _), boundedNormSq E (hb _)]
  rw [← integral_finsetSum I (fun j _ => hi j), ← hFour]
  apply integral_mono (integrable_finsetSum _ (fun j _ => hi j)) (integrable_const _)
  intro e
  convert wideSupport_card_le_four c I e using 1
  simp only [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : e ∈ wideSupport c j <;> simp [h, ind]

private theorem narrow_norm_le_one (c : Constants) (s : Schedule) (j : ℕ) (e : ℝ) :
    ‖narrow c s j e‖ ≤ 1 := by
  rw [narrow, Complex.norm_real, Real.norm_of_nonneg ((s.support j).2.2 _)]
  by_cases he : 0 ≤ e / c.mass
  · have h := s.inactive.2.2.2.2 (e / c.mass) he
    have hle := h.summable.sum_le_tsum {j} (fun i _ => sq_nonneg (s.χ i (e / c.mass)))
    rw [Finset.sum_singleton, h.tsum_eq] at hle
    nlinarith [sq_nonneg (s.lowχ (e / c.mass)), sq_nonneg (s.χ j (e / c.mass) - 1)]
  · have hz : s.χ j (e / c.mass) = 0 := by
      by_contra hn
      have hLow := ((s.support j).2.1 (subset_tsupport _ (Function.mem_support.mpr hn))).1
      have hj : 0 < r j := by unfold r; positivity
      exact he (by linarith only [hLow, hj])
    simp [hz]

private theorem wide_norm_le_one (c : Constants) (j : ℕ) (e : ℝ) :
    ‖wide c j e‖ ≤ 1 := by
  rw [wide, Complex.norm_real, Real.norm_of_nonneg
    (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))]
  calc
    _ ≤ 1 * Real.smoothTransition (4 - e / (c.mass * r j)) :=
      mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    _ ≤ 1 := by simpa only [one_mul] using Real.smoothTransition.le_one (4 - e / (c.mass * r j))

private theorem window_norm_le_projection (c : Constants) (j : ℕ)
    {f : ℝ → ℂ} (hf : IsBoundedBorel f) (hNorm : ∀ e, ‖f e‖ ≤ 1)
    (hZero : ∀ e ∉ wideSupport c j, f e = 0) (v : completedHilbert.E) :
    ‖(energy c).bounded f v‖ ≤ ‖(energy c).P (wideSupport c j) v‖ := by
  let E := energy c
  let P := E.P (wideSupport c j)
  have hMul : f * ind (wideSupport c j) = f := by
    funext e
    by_cases he : e ∈ wideSupport c j
    · simp [ind, he]
    · simp [ind, he, hZero e he]
  have hFix : E.bounded f (P v) = E.bounded f v := by
    change E.bounded f (E.P (wideSupport c j) v) = _
    rw [← boundedInd E (wideSupport_measurable c j),
      boundedMul E hf (indBB (wideSupport_measurable c j)), hMul]
  rw [← hFix]
  calc
    _ ≤ ‖E.bounded f‖ * ‖P v‖ := (E.bounded f).le_opNorm _
    _ ≤ _ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (boundedNorm E hf zero_le_one hNorm) (norm_nonneg (P v))

private theorem narrowSquare_norm_le_projection (c : Constants) (s : Schedule) (j : ℕ)
    (v : completedHilbert.E) :
    ‖(energy c).bounded (narrowSquare c s j) v‖ ≤ ‖(energy c).P (wideSupport c j) v‖ := by
  apply window_norm_le_projection c j (narrowSquare_borel c s j) _ _ v
  · intro e
    rw [narrowSquare, norm_mul]
    simpa only [one_mul, mul_one] using
      mul_le_mul (narrow_norm_le_one c s j e) (narrow_norm_le_one c s j e)
        (norm_nonneg (narrow c s j e)) zero_le_one
  · intro e he
    have hn : narrow c s j e = 0 := by
      by_contra hn
      exact zero_ne_one ((wide_off_support he).symm.trans (wide_of_narrow hn))
    simp [narrowSquare, hn]

/-- The same count bound and a single fourfold incidence constant control
the entire finite polarized sum. -/
theorem polarized_sum_count_norm (c : Constants) (s : Schedule) (I : Finset ℕ)
    (n : ℕ) {C : ℝ} (hC : 0 ≤ C) (A : ℕ → Op completedHilbert)
    (hA : ∀ j ∈ I, ∀ (v : completedHilbert.E), finiteCount (base c) n v →
      finiteCount (base c) (n + 1) (A j v) ∧ ‖A j v‖ ≤ C * ‖v‖) :
    ∀ (v : completedHilbert.E), finiteCount (base c) n v →
      let z := (∑ j ∈ I, polarized c s j (A j)) v
      finiteCount (base c) (n + 1) z ∧ ‖z‖ ≤ (4 * C) * ‖v‖ := by
  intro v hv
  let z := ∑ j ∈ I, polarized c s j (A j) v
  let P (j : ℕ) := (energy c).P (wideSupport c j)
  let N (j : ℕ) := (energy c).bounded (narrowSquare c s j)
  let W (j : ℕ) := (energy c).bounded (wide c j)
  let Q : Op completedHilbert := (base c).F.number.P (Iic ((n + 1 : ℕ) : ℝ))
  have hz : (∑ j ∈ I, polarized c s j (A j)) v = z := _root_.sum_apply _ _ _
  dsimp only
  rw [hz]
  have hN (j : ℕ) (u : completedHilbert.E) : ‖N j u‖ ≤ ‖P j u‖ :=
    narrowSquare_norm_le_projection c s j u
  have hW (j : ℕ) (u : completedHilbert.E) : ‖W j u‖ ≤ ‖P j u‖ :=
    window_norm_le_projection c j (wide_borel c j) (wide_norm_le_one c j)
      (fun _ he => wide_off_support he) u
  have hNv (j : ℕ) : finiteCount (base c) n (N j v) :=
    outer_energy_multiplier_finiteCount (x := base c) (narrowSquare_borel c s j) hv
  have hWv (j : ℕ) : finiteCount (base c) n (W j v) :=
    outer_energy_multiplier_finiteCount (x := base c) (wide_borel c j) hv
  have hRow (j : ℕ) : polarized c s j (A j) v =
      (1 / 2 : ℂ) • (N j (A j (W j v)) + W j (A j (N j v))) :=
    polarized_apply c s j (A j) v
  have hCount (j : ℕ) (hj : j ∈ I) : finiteCount (base c) (n + 1) (polarized c s j (A j) v) := by
    have h₁ : Q (N j (A j (W j v))) = N j (A j (W j v)) :=
      outer_energy_multiplier_finiteCount (x := base c) (narrowSquare_borel c s j) (hA j hj _ (hWv j)).1
    have h₂ : Q (W j (A j (N j v))) = W j (A j (N j v)) :=
      outer_energy_multiplier_finiteCount (x := base c) (wide_borel c j) (hA j hj _ (hNv j)).1
    change Q (polarized c s j (A j) v) = polarized c s j (A j) v
    rw [hRow, map_smul, map_add, h₁, h₂]
  refine ⟨?_, ?_⟩
  · change Q (∑ j ∈ I, polarized c s j (A j) v) = z
    rw [map_sum]
    exact Finset.sum_congr rfl (fun j hj => hCount j hj)
  have hPair (j : ℕ) (hj : j ∈ I) (w p q : completedHilbert.E)
      (hp : ‖p‖ ≤ ‖P j w‖) (hq : ‖q‖ ≤ ‖P j v‖) (hqCount : finiteCount (base c) n q) :
      ‖⟪p, A j q⟫_ℂ‖ ≤ C * (‖P j w‖ * ‖P j v‖) := by
    have hq' := (hA j hj q hqCount).2.trans (mul_le_mul_of_nonneg_left hq hC)
    calc
      _ ≤ ‖p‖ * ‖A j q‖ := norm_inner_le_norm _ _
      _ ≤ ‖P j w‖ * (C * ‖P j v‖) := mul_le_mul hp hq' (norm_nonneg _) (norm_nonneg _)
      _ = _ := by ring
  have hRowPair (j : ℕ) (hj : j ∈ I) (w : completedHilbert.E) :
      ‖⟪w, polarized c s j (A j) v⟫_ℂ‖ ≤ C * (‖P j w‖ * ‖P j v‖) := by
    have h₁ := hPair j hj w (N j w) (W j v) (hN j w) (hW j v) (hWv j)
    have h₂ := hPair j hj w (W j w) (N j v) (hW j w) (hN j v) (hNv j)
    have hNAdj : (N j).adjoint = N j := (narrowSquare_selfAdjoint c s j).adjoint_eq
    have hWAdj : (W j).adjoint = W j := (wide_selfAdjoint c j).adjoint_eq
    rw [hRow, inner_smul_right, inner_add_right, ← (N j).adjoint_inner_left, hNAdj,
      ← (W j).adjoint_inner_left, hWAdj, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have hAdd := norm_add_le ⟪N j w, A j (W j v)⟫_ℂ ⟪W j w, A j (N j v)⟫_ℂ
    linarith only [hAdd, h₁, h₂]
  have hProj (u : completedHilbert.E) :
      Real.sqrt (∑ j ∈ I, ‖P j u‖ ^ 2) ≤ 2 * ‖u‖ := by
    have h := Real.sqrt_le_sqrt (wideProjection_sq_sum c I u)
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_sq (norm_nonneg _),
      show Real.sqrt 4 = 2 by norm_num] at h
    exact h
  have hTest (w : completedHilbert.E) : ‖⟪w, z⟫_ℂ‖ ≤ ((4 * C) * ‖v‖) * ‖w‖ := by
    calc
      _ = ‖∑ j ∈ I, ⟪w, polarized c s j (A j) v⟫_ℂ‖ := by simp only [z, inner_sum]
      _ ≤ ∑ j ∈ I, C * (‖P j w‖ * ‖P j v‖) := norm_sum_le_of_le _ fun j hj => hRowPair j hj w
      _ = C * ∑ j ∈ I, ‖P j w‖ * ‖P j v‖ := (Finset.mul_sum ..).symm
      _ ≤ C * (Real.sqrt (∑ j ∈ I, ‖P j w‖ ^ 2) * Real.sqrt (∑ j ∈ I, ‖P j v‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt I _ _) hC
      _ ≤ C * ((2 * ‖w‖) * (2 * ‖v‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (hProj w) (hProj v) (Real.sqrt_nonneg _) (by positivity)) hC
      _ = _ := by ring
  by_cases hZero : ‖z‖ = 0
  · rw [hZero]
    positivity
  · have h := hTest z
    rw [inner_self_eq_norm_sq_to_K] at h
    have hSq : ‖z‖ ^ 2 ≤ ((4 * C) * ‖v‖) * ‖z‖ := by simpa using h
    exact le_of_mul_le_mul_right (by simpa only [pow_two] using hSq)
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hZero))

end QG.Scalar.Integration.RegisteredSplitting.ColourSeries
