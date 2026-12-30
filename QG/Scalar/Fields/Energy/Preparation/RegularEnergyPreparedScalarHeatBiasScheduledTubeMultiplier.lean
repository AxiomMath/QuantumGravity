import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledMultiplier
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeAperture

/-! Global fixed-probe prices for the native multiplier. -/

noncomputable section

open Filter Function Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Boson QG.Canonical.BH.FractionSymbol
open QG.Scalar.Geometry NativeAperture NativeStageDifferentiation
open private pair_scalar from QG.Scalar.Geometry.CalibrationNative.NativeAperture
open private scheduled_amplitude_norm_le from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledGeometry
open private scheduled_probe_map scheduled_probe_map_pointwise scheduled_probe_map_apply
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledMultiplier

private theorem scheduledTube_multiplier_compact_price {s : Schedule} {j n : ℕ}
    (S : Stage s j) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ u : Fin n → ℂ,
      ‖iteratedFDeriv ℝ m (fun v : Fin n → ℂ =>
        S.cutoff (∑ i, ‖v i‖ ^ 2) / (∑ i, ‖v i‖ ^ 2) ^ 2) u‖ ≤ C := by
  let P (u : Fin n → ℂ) := ∑ i, ‖u i‖ ^ 2
  let G (u : Fin n → ℂ) := S.cutoff (P u) / (P u) ^ 2
  have hP (u : Fin n → ℂ) : ‖u‖ ^ 2 ≤ P u := by
    have h : ‖u‖ ≤ Real.sqrt (P u) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg (P u))).mpr
      (fun i => Real.le_sqrt_of_sq_le
        (Finset.single_le_sum (f := fun l => ‖u l‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)))
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq
      (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hPcont : Continuous P :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).norm).pow 2
  have hG : ContDiff ℝ m G :=
    (cutoff_div_sq_contDiff S m).comp
      (ContDiff.sum fun i _ => (contDiff_apply ℝ ℂ i).norm_sq ℂ)
  let R := Real.sqrt (2 * S.edge) + 1
  have hR : 0 < R := by dsimp only [R]; positivity
  have hRE : 2 * S.edge < R ^ 2 := by
    have hE : 0 ≤ 2 * S.edge := mul_nonneg (by norm_num) S.edgePositive.le
    dsimp only [R]
    nlinarith only [Real.sq_sqrt hE, Real.sqrt_nonneg (2 * S.edge)]
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : Fin n → ℂ) R).image
    (hG.continuous_iteratedFDeriv le_rfl).norm).bddAbove
  refine ⟨max C 0, le_max_right _ _, fun u => ?_⟩
  have hCompact (v : Fin n → ℂ) (hv : ‖v‖ ≤ R) :
      ‖iteratedFDeriv ℝ m G v‖ ≤ max C 0 :=
    (hC ⟨v, mem_closedBall_zero_iff.mpr hv, rfl⟩).trans (le_max_left _ _)
  by_cases h : ‖u‖ ≤ R
  · exact hCompact _ h
  have hU : 0 < ‖u‖ := hR.trans (lt_of_not_ge h)
  let t := R / ‖u‖
  have ht : 0 < t := div_pos hR hU
  have ht₁ : t ≤ 1 := (div_le_one hU).mpr (le_of_lt (lt_of_not_ge h))
  let T : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) := t • ContinuousLinearMap.id ℝ _
  have hTU : ‖T u‖ = R := by
    change ‖t • u‖ = R
    rw [norm_smul, Real.norm_of_nonneg ht.le, div_mul_cancel₀ _ hU.ne']
  have hTN : ‖T‖ ≤ 1 := by
    change ‖t • ContinuousLinearMap.id ℝ (Fin n → ℂ)‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    exact (mul_le_of_le_one_right ht.le ContinuousLinearMap.norm_id_le).trans ht₁
  have hHi (v : Fin n → ℂ) (hv : 2 * S.edge < P v) : G v = 1 / (P v) ^ 2 := by
    simp only [G, S.cutoffStep.2.2.2.2 _ hv.le]
  have hE1 : ∀ᶠ v in 𝓝 u, 2 * S.edge < P v :=
    (hPcont.continuousAt (x := u)).eventually (eventually_gt_nhds
      (hRE.trans_le ((pow_le_pow_left₀ hR.le (le_of_lt (lt_of_not_ge h)) 2).trans (hP u))))
  have hE2 : ∀ᶠ v in 𝓝 u, 2 * S.edge < P (T v) :=
    ((hPcont.comp T.continuous).continuousAt (x := u)).eventually (eventually_gt_nhds
      (hRE.trans_le (by simpa only [Function.comp_apply, hTU] using hP (T u))))
  have hEq : G =ᶠ[𝓝 u] (fun v => t ^ 4 * (G ∘ T) v) := by
    filter_upwards [hE1, hE2] with v hv htv
    rw [hHi v hv]
    change 1 / P v ^ 2 = t ^ 4 * G (T v)
    rw [hHi _ htv]
    have hPT : P (T v) = t ^ 2 * P v := by
      change (∑ i, ‖t • v i‖ ^ 2) = t ^ 2 * ∑ i, ‖v i‖ ^ 2
      simp only [norm_smul, Real.norm_of_nonneg ht.le, mul_pow, Finset.mul_sum]
    rw [hPT, mul_pow, ← pow_mul]
    have hvpos : 0 < P v := (mul_pos (by norm_num : (0 : ℝ) < 2) S.edgePositive).trans hv
    field_simp
  change ‖iteratedFDeriv ℝ m G u‖ ≤ _
  rw [(hEq.iteratedFDeriv ℝ m).eq_of_nhds]
  have hScale : (fun v => t ^ 4 * (G ∘ T) v) = (fun v => t ^ 4 • (G ∘ T) v) := rfl
  rw [hScale, iteratedFDeriv_const_smul_apply' (hG.comp T.contDiff).contDiffAt, norm_smul,
    Real.norm_of_nonneg (by positivity), T.iteratedFDeriv_comp_right hG u le_rfl]
  have hComp := (iteratedFDeriv ℝ m G (T u)).norm_compContinuousLinearMap_le (fun _ => T)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hComp
  calc
    _ ≤ t ^ 4 * (‖iteratedFDeriv ℝ m G (T u)‖ * ‖T‖ ^ m) :=
      mul_le_mul_of_nonneg_left hComp (by positivity)
    _ ≤ max C 0 := by
      exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ ht.le ht₁)).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hTN)).trans
          (hCompact (T u) hTU.le))

private theorem scheduledTube_multiplier_deriv_le {s : Schedule} {j : ℕ} (S : Stage s j)
    {n : ℕ} (hCount : S.count = n) (cut : ℝ → ℝ) (hCut : S.cutoff = cut)
    (m : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hProfile : ∀ u : Fin n → ℂ, ‖iteratedFDeriv ℝ m (fun v : Fin n → ℂ =>
      cut (∑ i, ‖v i‖ ^ 2) / (∑ i, ‖v i‖ ^ 2)^2) u‖ ≤ C) (p : Coeff S) :
    ‖iteratedFDeriv ℝ m (regularHeatNativeMultiplier S) p‖ ≤
      C * ((∑ i, normAmp (S.probe i)) * (S.modes.d : ℝ))^m := by
  subst n cut
  let P (u : Fin S.count → ℂ) := ∑ i, ‖u i‖ ^ 2
  let G (u : Fin S.count → ℂ) := S.cutoff (P u) / (P u)^2
  let K := ∑ i, normAmp (S.probe i)
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  let A := scheduled_probe_map S S.probe
  have hA : ‖A‖ ≤ K * (S.modes.d : ℝ) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK (Nat.cast_nonneg _))
    intro q
    exact (scheduled_probe_map_pointwise _ (fun i => (S.probes i).1.1) q).trans
      ((mul_le_mul_of_nonneg_left (scheduled_amplitude_norm_le S q) hK).trans_eq (mul_assoc ..).symm)
  have hEq : regularHeatNativeMultiplier S = G ∘ A := by
    funext q
    change S.cutoff (probePower S.probe (amplitude S q)) /
      (probePower S.probe (amplitude S q))^2 = G (A q)
    have hPower : probePower S.probe (amplitude S q) = P (A q) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show A q i = _ from scheduled_probe_map_apply _ (fun i => (S.probes i).1.1) q i,
        pair_scalar (S.probes i).2]
    rw [hPower]
  have hG : ContDiff ℝ m G :=
    (cutoff_div_sq_contDiff S m).comp
      (ContDiff.sum fun i _ => (contDiff_apply ℝ ℂ i).norm_sq ℂ)
  rw [hEq, A.iteratedFDeriv_comp_right hG p le_rfl]
  calc
    _ ≤ ‖iteratedFDeriv ℝ m G (A p)‖ * ‖A‖^m := by
      simpa using (iteratedFDeriv ℝ m G (A p)).norm_compContinuousLinearMap_le (fun _ => A)
    _ ≤ _ := mul_le_mul (hProfile (A p)) (pow_le_pow_left₀ (norm_nonneg _) hA _)
      (pow_nonneg (norm_nonneg _) _) hC

/-- The native multiplier has a global derivative price on stages with
the same scalar probe count and cutoff. The price depends on the sum
of the actual probe norms and the rank of the installed mesh. -/
theorem regularHeatScheduledTube_multiplier_fixed_cutoff (S : ∀ j, Stage s j)
    {n : ℕ} (hCount : ∀ j, (S j).count = n) (hCut : ∀ j, (S j).cutoff = (S 0).cutoff) :
    ∃ C : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧
      ∀ j m (p : Coeff (S j)),
        ‖iteratedFDeriv ℝ m (regularHeatNativeMultiplier (S j)) p‖ ≤
          C m * ((∑ i, normAmp ((S j).probe i)) * ((S j).modes.d : ℝ)) ^ m := by
  choose C hC hProfile using fun m => scheduledTube_multiplier_compact_price (n := n) (S 0) m
  exact ⟨C, hC, fun j m => scheduledTube_multiplier_deriv_le (S j) (hCount j)
    (S 0).cutoff (hCut j) m (hC m) (hProfile m)⟩

/-- At a preselected depth the exact cutoff and its squared-power quotient
have one finite price. Any stage with this template's count and cutoff
inherits the price, independently of its mesh and probe locations. -/
theorem regularHeatScheduledTube_template_cutoff_price {s₀ : Schedule} {i : ℕ}
    (T : Stage s₀ i) (k : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ {s : Schedule} {j : ℕ} (S : Stage s j),
      S.count = T.count → S.cutoff = T.cutoff →
      (∀ m, 1 ≤ m → m ≤ k → ∀ u : Fin S.count → ℂ,
        ‖iteratedFDeriv ℝ m (fun v : Fin S.count → ℂ =>
          S.cutoff (∑ l, ‖v l‖ ^ 2)) u‖ ≤ C) ∧
      (∀ m ≤ k, ∀ p : Coeff S,
        ‖iteratedFDeriv ℝ m (regularHeatNativeMultiplier S) p‖ ≤
          C * ((∑ l, normAmp (S.probe l)) * (S.modes.d : ℝ)) ^ m) := by
  classical
  choose A hA hCutoff using fun m : Fin k =>
    regularHeatScheduled_aperture_cutoff_profile (n := T.count) T.edgePositive T.cutoffStep
      (m.val + 1) (Nat.le_add_left 1 m.val)
  choose B hB hMultiplier using fun m : Fin (k + 1) =>
    scheduledTube_multiplier_compact_price (n := T.count) T m.val
  let C := 1 + (∑ m, A m) + ∑ m, B m
  have hASum : 0 ≤ ∑ m, A m := Finset.sum_nonneg fun m _ => hA m
  have hBSum : 0 ≤ ∑ m, B m := Finset.sum_nonneg fun m _ => hB m
  have hC : 1 ≤ C := by dsimp [C]; linarith
  refine ⟨C, hC, fun S hCount hSame => ⟨?_, ?_⟩⟩
  · intro m hm₁ hm u
    let l : Fin k := ⟨m - 1, by omega⟩
    have hl : l.val + 1 = m := by dsimp [l]; omega
    have h := hCutoff l
    rw [hl, ← hCount, ← hSame] at h
    have hA' := Finset.single_le_sum (fun t _ => hA t) (Finset.mem_univ l)
    exact (h u).trans (by dsimp [C]; linarith only [hA', hBSum])
  · intro m hm p
    let l : Fin (k + 1) := ⟨m, by omega⟩
    have hB' := Finset.single_le_sum (fun t _ => hB t) (Finset.mem_univ l)
    refine (scheduledTube_multiplier_deriv_le S hCount T.cutoff hSame m (hB l)
      (hMultiplier l) p).trans ?_
    exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith only [hB', hASum])
      (pow_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
        (Nat.cast_nonneg _)) _)

/-- Fixed probes and a fixed cutoff give a derivative profile on every
coefficient vector. Only the mesh dimension enters the stage dependence. -/
theorem regularHeatScheduledTube_multiplier_global (S : ∀ j, Stage s j) (probe : Fin n → Amp)
    {e : ℝ} (he : 0 < e)
    (hp : ∀ i, Annular (probe i) ∧ scalar (probe i) = probe i ∧ radialScalar (probe i)) :
    let T (j : ℕ) := stageWithNativeProbes (S j) (S 0) probe he hp
    ∃ C : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧
      ∀ j m (p : Coeff (T j)),
        ‖iteratedFDeriv ℝ m (regularHeatNativeMultiplier (T j)) p‖ ≤
          C m * ((∑ i, normAmp (probe i)) * ((S j).modes.d : ℝ)) ^ m := by
  intro T
  exact regularHeatScheduledTube_multiplier_fixed_cutoff T (fun _ => rfl) (fun _ => rfl)

end QG.Scalar.Fields
