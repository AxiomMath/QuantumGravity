import QG.Scalar.Geometry.CalibrationNative.NativePlacedStageValidity
import QG.Scalar.Geometry.CalibrationNative.NeighbouringActivation
import QG.Scalar.Geometry.Dirichlet.StrongBounds

/-! Compact continuation dates in the completed energy coordinates. -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped FourierTransform Topology

namespace QG.Scalar.Geometry.NativeCoefficientPlacedCover
open QG.ScalarModel QG.Geometry QG.Canonical QG.Canonical.BH Dirichlet
open QG.Canonical.SmallBranch
open QG.Canonical.BH.RegularFlow (coordinates)
open QG.ScalarModel.BH (units)
open private compact_profile_spatial_decay compact_physicalEnergy_frequency_bound bracket_ge_one
  from QG.Scalar.Geometry.Radial.Mesh.RadialCompactFourierTail
open private radialDecayWeight radialDecayWeight_integrable
  from QG.Scalar.Geometry.Radial.Mesh.RadialCompactFourierEuler
open private sliceProfile physicalEnergy physicalEnergy_eq from QG.Scalar.Geometry.Radial.Evolution.RadialFourierEuler
open private angularUnit angularFactor from QG.Scalar.Geometry.Dirichlet.Plancherel
open private physicalForward from QG.Scalar.Geometry.Radial.Mesh.RadialReferenceInfrared
open private continuation_centre_scalar_reading_continuousAt scalarSliceReading
  from QG.Scalar.Geometry.Radial.Evolution.RadialADMPhysicalFloor
open private lpNorm_two_sq_complex from QG.Scalar.Geometry.Radial.Mesh.RadialPlacedOverlap

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private theorem compactDate_physicalEnergy_continuous
    (A : Continuation g J) {K : Set ℝ} (hK : IsCompact K) (k : Space3) :
    Continuous (fun t : K => physicalEnergy (A.y t) k) := by
  obtain ⟨B, _, hB⟩ := compact_profile_spatial_decay A hK 0
  have hBd (t : K) (q : Option Axis) (x : Space3) :
      ‖(sliceProfile (A.y t) q x : ℂ)‖ ≤ B * radialDecayWeight x := by
    rw [Complex.norm_real, Real.norm_eq_abs, radialDecayWeight, ← div_eq_mul_inv]
    simpa only [spatialDerivative, List.foldr_nil, Nat.add_zero] using
      hB t t.property q [] rfl x
  have hReading (t : ℝ) (q : Option Axis) (x : Space3) :
      scalarSliceReading q (A.y t) x = sliceProfile (A.y t) q x := by
    cases q <;> rfl
  have hTc (q : Option Axis) (x : Space3) :
      Continuous (fun t : K => (sliceProfile (A.y t) q x : ℂ)) := by
    apply Complex.continuous_ofReal.comp
    apply continuous_iff_continuousAt.mpr
    intro t
    have h := (continuation_centre_scalar_reading_continuousAt A q (t : ℝ) x).comp
      (f := fun t : K => ((t : ℝ), x))
      (continuous_subtype_val.prodMk continuous_const).continuousAt
    simpa only [hReading, Function.comp_def] using h
  have hXc (t : K) (q : Option Axis) :
      Continuous (fun x => (sliceProfile (A.y t) q x : ℂ)) := by
    apply Complex.continuous_ofReal.comp
    apply continuous_iff_continuousAt.mpr
    intro x
    have h := (continuation_centre_scalar_reading_continuousAt A q (t : ℝ) x).comp
      (f := fun z : Space3 => ((t : ℝ), z))
      (continuous_const.prodMk continuous_id).continuousAt
    simpa only [hReading, Function.comp_def] using h
  have hFourier (q : Option Axis) (u : Space3) :
      Continuous (fun t : K => 𝓕 (fun x => (sliceProfile (A.y t) q x : ℂ)) u) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    simp only [Real.fourier_eq']
    apply tendsto_integral_filter_of_dominated_convergence (B * radialDecayWeight ·)
    · have hPhase : Continuous (fun x : Space3 =>
          Complex.exp (↑(-2 * Real.pi * inner ℝ x u) * Complex.I)) := by
        fun_prop
      exact .of_forall fun s => (hPhase.smul (hXc s q)).aestronglyMeasurable
    · exact .of_forall fun s => .of_forall fun x => by
        rw [norm_smul, Complex.norm_exp]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im,
          Complex.I_im, mul_zero, zero_mul, zero_sub, neg_zero, Real.exp_zero, one_mul]
        exact hBd s q x
    · exact radialDecayWeight_integrable.const_mul B
    · exact .of_forall fun x => tendsto_const_nhds.mul (hTc q x).continuousAt.tendsto
  have hForward (q : Option Axis) : Continuous (fun t : K => physicalForward (sliceProfile (A.y t) q) k) := by
    unfold physicalForward
    exact (hFourier q (angularUnit⁻¹ • k)).const_smul
      (angularFactor⁻¹ * (angularUnit ^ 3)⁻¹)
  unfold physicalEnergy
  exact continuous_const.mul ((hForward none).sub
    (continuous_finsetSum _ fun i _ => continuous_const.mul (hForward (some i))))

private theorem compactDate_weightedFourier_bound
    (A : Continuation g J) {K : Set ℝ} (hK : IsCompact K) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ t : K, ∀ k : Space3,
      ‖ScalarModel.bracket k ^ m • physicalEnergy (A.y t) k‖ ≤ C * radialDecayWeight k := by
  obtain ⟨B, hB, hFreq⟩ := compact_physicalEnergy_frequency_bound A hK
  let n := m + 4
  let C := 2 ^ n * (B 0 + B n)
  have hC : 0 ≤ C := mul_nonneg (by positivity) (add_nonneg (hB 0) (hB n))
  refine ⟨C, hC, fun t k => ?_⟩
  have hb : 0 < ScalarModel.bracket k := zero_lt_one.trans_le (bracket_ge_one k)
  have hBound (v : ℝ) (hv : 0 ≤ v) (hle : ScalarModel.bracket k ≤ 2 * v)
      (hY : v ^ n * ‖physicalEnergy (A.y t) k‖ ≤ B 0 + B n) :
      ScalarModel.bracket k ^ n * ‖physicalEnergy (A.y t) k‖ ≤ C := by
    calc
      _ ≤ (2 * v) ^ n * ‖physicalEnergy (A.y t) k‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le hle n) (norm_nonneg _)
      _ ≤ C := by
        rw [mul_pow, mul_assoc]
        exact mul_le_mul_of_nonneg_left hY (by positivity)
  have hd : ScalarModel.bracket k ^ n * ‖physicalEnergy (A.y t) k‖ ≤ C := by
    by_cases h : ‖k‖ ≤ 1
    · apply hBound 1 zero_le_one
      · unfold ScalarModel.bracket
        apply (Real.sqrt_le_iff).2
        constructor <;> nlinarith [mul_le_mul_of_nonneg_right h (norm_nonneg k)]
      · simpa only [one_pow, one_mul, pow_zero] using
          (hFreq t t.property 0 k).trans (le_add_of_nonneg_right (hB n))
    · apply hBound ‖k‖ (norm_nonneg _)
      · unfold ScalarModel.bracket
        apply (Real.sqrt_le_iff).2
        constructor <;> nlinarith [mul_le_mul_of_nonneg_right (le_of_not_ge h) (norm_nonneg k)]
      · exact (hFreq t t.property n k).trans (le_add_of_nonneg_left (hB 0))
  rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hb.le _), radialDecayWeight, ← div_eq_mul_inv]
  apply (le_div_iff₀ (pow_pos hb _)).2
  rwa [mul_right_comm, ← pow_add]

/-- The actual scalar continuation is continuous in each completed
Fourier energy norm on every compact date set. -/
theorem continuation_date_coordinates_continuousOn
    (A : Continuation g J) {K : Set ℝ} (hK : IsCompact K) (m : ℕ) :
    ContinuousOn (fun t => coordinates m (A.y t)) K := by
  rw [continuousOn_iff_continuous_domRestrict]
  obtain ⟨C, hC, hBound⟩ := compactDate_weightedFourier_bound A hK m
  let F (t : K) (k : Space3) := ScalarModel.bracket k ^ m • physicalEnergy (A.y t) k
  have hEq (t : K) : F t =ᵐ[volume] fun k => xWeight m (A.y t) k sc := by
    filter_upwards [physicalEnergy_eq A t] with k hk
    simp only [F, xWeight, weightedAmp, Pi.smul_apply, hk]
  have hf (t : K) : MemLp (F t) 2 volume :=
    (((A.lift t).2.1 m).1 sc).ae_eq (hEq t).symm
  have hScalar (t : K) : coordinates m (A.y t) sc = (hf t).toLp (F t) := by
    rw [coordinates, dite_eq_left (((A.lift t).2.1 m).1 sc)]
    exact MemLp.toLp_congr _ _ (hEq t).symm
  have hTT (t : K) (i j : Axis) : coordinates m (A.y t) (tt i j) = 0 := by
    rw [coordinates, dite_eq_left (((A.lift t).2.1 m).1 (tt i j))]
    apply Lp.ext
    filter_upwards [(((A.lift t).2.1 m).1 (tt i j)).coeFn_toLp, (A.lift t).1,
      Lp.coeFn_zero (E := ℂ) (p := 2) (μ := volume)] with k hk hTk hZero
    rw [hk, hZero]
    simp only [xWeight, weightedAmp, Pi.smul_apply, hTk i j, smul_zero, Pi.zero_apply]
  apply continuous_pi
  intro i
  rcases i with ⟨i, j⟩ | ⟨⟩
  · exact continuous_const.congr (fun t => (hTT t i j).symm)
  · have hCont : Continuous (fun t : K => (hf t).toLp (F t)) := by
      apply continuous_iff_continuousAt.mpr
      intro t
      rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
      have hInt : Integrable (fun k => (2 * C * radialDecayWeight k) ^ 2) := by
        have hn : ∀ k, 0 ≤ radialDecayWeight k := by intro k; unfold radialDecayWeight; positivity
        have hle (k : Space3) : radialDecayWeight k ≤ 1 := by
          unfold radialDecayWeight
          exact inv_le_one_of_one_le₀ (one_le_pow₀ (bracket_ge_one k))
        apply (radialDecayWeight_integrable.const_mul ((2 * C) ^ 2)).mono'
          ((radialDecayWeight_integrable.aestronglyMeasurable.const_mul _).pow 2)
        exact .of_forall fun k => by
          change ‖(2 * C * radialDecayWeight k) ^ 2‖ ≤ _
          rw [norm_pow, Real.norm_of_nonneg (mul_nonneg (by positivity) (hn k)), mul_pow]
          exact mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_right (hle k) (hn k)])
            (sq_nonneg _)
      have hlim : Tendsto (fun s : K => ∫ k, ‖F s k - F t k‖ ^ 2) (𝓝 t) (𝓝 0) := by
        rw [← integral_zero]
        refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun s =>
          ((hf s).aestronglyMeasurable.sub (hf t).aestronglyMeasurable).norm.pow 2)
          (.of_forall fun s => .of_forall fun k => ?_) hInt (.of_forall fun k => ?_)
        · rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
            ((add_le_add (hBound s k) (hBound t k)).trans_eq (by ring))) 2
        · have h := (compactDate_physicalEnergy_continuous A hK k).continuousAt (x := t).tendsto
          have h' := ((tendsto_const_nhds (x := ScalarModel.bracket k ^ m)).smul h).sub (tendsto_const_nhds (x := F t k))
          simpa only [F, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using h'.norm.pow 2
      have hDist (s : K) :
          dist ((hf s).toLp (F s)) ((hf t).toLp (F t)) = Real.sqrt (∫ k, ‖F s k - F t k‖ ^ 2) := by
        rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp, toReal_eLpNorm]
        change lpNorm (F s - F t) 2 volume = √(∫ k, ‖(F s - F t) k‖ ^ 2)
        rw [← lpNorm_two_sq_complex ((hf s).aestronglyMeasurable.sub (hf t).aestronglyMeasurable),
          Real.sqrt_sq lpNorm_nonneg]
      have h := (Real.continuous_sqrt.tendsto 0).comp hlim
      rw [Real.sqrt_zero] at h
      exact h.congr fun s => (hDist s).symm
    exact hCont.congr fun t => (hScalar t).symm

/-- A finite collection of selected entrance dates covers a common
order-six width around every date in a compact continuation set.
The chart radii can be chosen separately at each date. -/
theorem continuation_compact_selected_charts
    (A : Continuation g J) {K : Set ℝ} (hK : IsCompact K) (hNe : K.Nonempty)
    (radius : K → ℝ) (hRadius : ∀ τ, 0 < radius τ) :
    ∃ ε > (0 : ℝ), ∃ U : Finset K, ∀ t : K, ∃ τ ∈ U, ∀ Y : Amp, SmoothEnergy Y →
      xNorm 6 (Y - A.y t) < ε → xNorm 6 (Y - A.y τ) < radius τ := by
  let D := max 1 (Real.sqrt (Fintype.card Component))
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  let I := QG.Canonical.BH.RegularFlow.Phase
  let f (t : K) := coordinates 6 (A.y t)
  have hf : Continuous f :=
    continuousOn_iff_continuous_domRestrict.mp (continuation_date_coordinates_continuousOn A hK 6)
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let U (t : K) : Set I := ball (f t) (radius t / (2 * D))
  obtain ⟨F, hF⟩ := (isCompact_range hf).elim_finite_subcover U (fun _ => isOpen_ball)
    (fun _ ⟨t, ht⟩ => ht ▸ mem_iUnion.mpr ⟨t, mem_ball_self (div_pos (hRadius t) (by positivity))⟩)
  have hFne : F.Nonempty := by
    obtain ⟨t, ht⟩ := hNe
    obtain ⟨τ, hτ, _⟩ := mem_iUnion₂.mp (hF (mem_range_self (⟨t, ht⟩ : K)))
    exact ⟨τ, hτ⟩
  let d (τ : K) := radius τ / (2 * D)
  let ε := F.inf' hFne d
  have hε : 0 < ε := (Finset.lt_inf'_iff _).2 (fun τ _ => div_pos (hRadius τ) (by positivity))
  refine ⟨ε, hε, F, fun t => ?_⟩
  obtain ⟨τ, hτ, hDist⟩ := mem_iUnion₂.mp (hF (mem_range_self t))
  refine ⟨τ, hτ, fun Y hY hNear => ?_⟩
  have hNorm (s : K) : dist (coordinates 6 Y) (f s) = ‖coordinates 6 (Y - A.y s)‖ := by
    rw [dist_eq_norm, show coordinates 6 (Y - A.y s) = coordinates 6 Y - f s from
      coordinates_sub (hY 6) ((A.lift s).2.1 6)]
  have hYT : dist (coordinates 6 Y) (f t) < d τ := by
    rw [hNorm t]
    exact (coordinates_norm_le_xNorm (x_sub (hY 6) ((A.lift t).2.1 6))).trans_lt
      (hNear.trans_le (Finset.inf'_le d hτ))
  have hYτ := (dist_triangle (coordinates 6 Y) (f t) (f τ)).trans_lt
    (add_lt_add hYT (show dist (f t) (f τ) < d τ from hDist))
  rw [hNorm τ, ← two_mul] at hYτ
  have hPrice : D * ‖coordinates 6 (Y - A.y τ)‖ < radius τ := by
    have eq : 2 * d τ = radius τ / D := by dsimp only [d]; field_simp
    rw [eq] at hYτ
    simpa only [mul_comm D] using (lt_div_iff₀ hD).1 hYτ
  exact (xNorm_le_coordinates (x_sub (hY 6) ((A.lift τ).2.1 6))).trans_lt
    ((mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)).trans_lt hPrice)

end QG.Scalar.Geometry.NativeCoefficientPlacedCover
