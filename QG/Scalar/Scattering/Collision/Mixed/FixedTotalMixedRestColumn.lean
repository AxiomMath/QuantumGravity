import QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestColumnShape
import QG.Scalar.Scattering.Collision.Mixed.MixedRestExitBound
import QG.Scalar.Scattering.Collision.Generators.OrdinaryMixedRestWeightedLimit

/-! The ordinary and added marked mixed columns in one screened rest sum. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel

local notation "RestHilbert" => fixedTotalOccupationSumHilbert (1,0) unitOccupationTotal_future
private abbrev ExitColumn := Lp (RestHilbert).E 2 angularPhase

private def fixedTotalOrdinaryRestColumnTerm (A : CollisionData) (c : Constants)
    (P : Four) (n : ℕ) : ExitColumn :=
  (fixedTotalRestColumnInclusion n).compLp (ordinaryMixedRestColumnLp A c n P)

/-- The mixed column in scalar-first angular coordinates. Each outgoing
chart column is projected onto the corresponding screened Bose sector. -/
def fixedTotalMixedRestColumnLp (A : CollisionData) (c : Constants) (P : Four) : ExitColumn :=
  (∑' n, fixedTotalOrdinaryRestColumnTerm A c P n) +
    (fixedTotalRestColumnInclusion 1).compLp (markedPhysicalRestColumnLp A c P)

private theorem norm_fixedTotalOrdinaryRestColumnTerm_sub_le (A : CollisionData) (c : Constants)
    (P Q : Four) (n : ℕ) :
    ‖fixedTotalOrdinaryRestColumnTerm A c P n - fixedTotalOrdinaryRestColumnTerm A c Q n‖ ≤
      ‖ordinaryMixedRestColumnLp A c n P - ordinaryMixedRestColumnLp A c n Q‖ := by
  unfold fixedTotalOrdinaryRestColumnTerm
  let F := (fixedTotalRestColumnInclusion n).compLpL 2 angularPhase
  change ‖F (ordinaryMixedRestColumnLp A c n P) - F (ordinaryMixedRestColumnLp A c n Q)‖ ≤ _
  rw [← map_sub]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) ((ContinuousLinearMap.norm_compLpL_le _).trans
      (norm_fixedTotalRestColumnInclusion_le n)))

set_option maxHeartbeats 800000 in
theorem exists_continuousAt_fixedTotalMixedRestColumnLp (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (A : CollisionData), (∀ d, A.R d ≤ R d) → ∀ (c : Constants),
        A.Rs ≤ 1/2 → ∀ {Q : Four}, Q ∈ futureCone → c.vertex * invariantMass Q < 1 →
        ContinuousAt (fixedTotalMixedRestColumnLp A c) Q := by
  obtain ⟨R₀, _, hR₀p, hR₀c, hsum⟩ := exists_ordinaryMixedRestColumnLp_weighted_sum cap hcap
  obtain ⟨R, hRanti, hRp, hRc, hlim⟩ :=
    exists_continuousAt_ordinaryMixedRestWeightedDistance R₀ hR₀p
  refine ⟨R,hRanti,hRp,fun d => (hRc d).trans (hR₀c d), ?_⟩
  intro A hA c hRs Q hQ hQz
  have hB {P : Four} (hP : P ∈ futureCone) (hPz : c.vertex * invariantMass P ≤ 1) :
      Summable (fun n => ‖ordinaryMixedRestColumnLp A c n P‖) := by
    obtain ⟨C,hC,hS⟩ := hsum 0 le_rfl
    simpa only [zero_mul, Real.exp_zero, one_mul] using
      (hS A (fun d => (hA d).trans (hRc d)) c hP hPz).1
  let F (P : Four) := ∑' n, fixedTotalOrdinaryRestColumnTerm A c P n
  have hFs {P : Four} (hP : P ∈ futureCone) (hPz : c.vertex * invariantMass P ≤ 1) :
      Summable (fixedTotalOrdinaryRestColumnTerm A c P) := by
    apply (hB hP hPz).of_norm_bounded
    intro n
    exact (ContinuousLinearMap.norm_compLp_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_fixedTotalRestColumnInclusion_le n))
  have hZ : Continuous (fun P : Four => c.vertex * invariantMass P) := by
    unfold invariantMass minkowski
    fun_prop
  have hloc : ∀ᶠ P in 𝓝 Q, P ∈ futureCone ∧ c.vertex * invariantMass P < 1 :=
    (show ∀ᶠ P in 𝓝 Q, P ∈ futureCone from isOpen_futureCone.mem_nhds hQ).and (hZ.continuousAt.eventually (Iio_mem_nhds hQz))
  let D (P : Four) := ∑' n, ‖ordinaryMixedRestColumnLp A c n P - ordinaryMixedRestColumnLp A c n Q‖
  have hzero : Tendsto D (𝓝 Q) (𝓝 0) := by
    have h := hlim A hA c 0 le_rfl hQ hQz hQ hQz.le
    simpa [ContinuousAt, D] using h
  have hF : ContinuousAt F Q := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hzero
    filter_upwards [hloc] with P hP
    dsimp only [F]
    rw [← (hFs hP.1 hP.2.le).tsum_sub (hFs hQ hQz.le)]
    have hbd := norm_fixedTotalOrdinaryRestColumnTerm_sub_le A c P Q
    have hD : Summable (fun n =>
        ‖ordinaryMixedRestColumnLp A c n P - ordinaryMixedRestColumnLp A c n Q‖) :=
      ((hB hP.1 hP.2.le).add (hB hQ hQz.le)).of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun _ => norm_sub_le _ _)
    have hdiff := hD.of_nonneg_of_le (fun _ => norm_nonneg _) hbd
    exact (norm_tsum_le_tsum_norm hdiff).trans (hdiff.tsum_le_tsum hbd hD)
  exact hF.add (((fixedTotalRestColumnInclusion 1).compLpL 2 angularPhase).continuous.continuousAt.comp
    (continuousAt_markedPhysicalRestColumnLp A c hRs hQ hQz))

set_option maxHeartbeats 800000 in
/-- The projected scalar-first mixed column has the cubic Hilbert–Schmidt mass bound,
uniformly in the laboratory boost and in every collision with the
selected ordinary ceilings and the allowed added-mark scale. -/
theorem exists_fixedTotalMixedRestColumnLp_cubic (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (c : Constants), ∃ C ≥ (0 : ℝ), ∃ b : ℕ,
        ∀ (A : CollisionData), (∀ d, A.R d ≤ R d) → A.Rs ≤ 1/2 →
          ∀ {P : Four}, P ∈ futureCone →
            let z := c.vertex * invariantMass P
            z < 1 → ‖fixedTotalMixedRestColumnLp A c P‖ ≤ C * z^3 * (1 + Real.log (1/z))^b := by
  obtain ⟨R, hRa, hRp, hRc, hSum⟩ := exists_ordinaryMixedRestColumnLp_weighted_sum cap hcap
  obtain ⟨C, hC, hOrd⟩ := hSum 0 le_rfl
  refine ⟨R, hRa, hRp, hRc, fun c => ?_⟩
  obtain ⟨D, hD, b, hMark⟩ := exists_markedPhysicalRestColumnLp_cubic c
  refine ⟨C + D, add_nonneg hC hD, max 15 b, ?_⟩
  intro A hA hRs P hP z hz
  have hz₀ : 0 < z := mul_pos (vertex_pos c) (invariantMass_pos_of_future P hP)
  let ell := 1 + Real.log (1/z)
  have hEll : 1 ≤ ell :=
    le_add_of_nonneg_right (Real.log_nonneg ((le_div_iff₀ hz₀).mpr (by simpa using hz.le)))
  have hNorm (n : ℕ) :
      ‖fixedTotalOrdinaryRestColumnTerm A c P n‖ ≤ ‖ordinaryMixedRestColumnLp A c n P‖ :=
    (ContinuousLinearMap.norm_compLp_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_fixedTotalRestColumnInclusion_le n))
  obtain ⟨hSummable, hBudget⟩ :
      Summable (fun n => ‖ordinaryMixedRestColumnLp A c n P‖) ∧
        (∑' n, ‖ordinaryMixedRestColumnLp A c n P‖) ≤ C * z^3 * ell^15 := by
    simpa only [zero_mul, Real.exp_zero, one_mul] using hOrd A hA c hP hz.le
  have hSumNorm := hSummable.of_nonneg_of_le (fun _ => norm_nonneg _) hNorm
  have hTerm :
      ‖(fixedTotalRestColumnInclusion 1).compLp (markedPhysicalRestColumnLp A c P)‖ ≤
        ‖markedPhysicalRestColumnLp A c P‖ :=
    (ContinuousLinearMap.norm_compLp_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_fixedTotalRestColumnInclusion_le 1))
  classical
  calc
    _ ≤ (∑' n, ‖ordinaryMixedRestColumnLp A c n P‖) + ‖markedPhysicalRestColumnLp A c P‖ := by
      unfold fixedTotalMixedRestColumnLp
      exact (norm_add_le _ _).trans (add_le_add
        ((norm_tsum_le_tsum_norm hSumNorm).trans (hSumNorm.tsum_le_tsum hNorm hSummable)) hTerm)
    _ ≤ C * z^3 * ell^15 + D * z^3 * ell^b := add_le_add hBudget (hMark A P hRs hP hz)
    _ ≤ C * z^3 * ell^(max 15 b) + D * z^3 * ell^(max 15 b) := by
      gcongr
      · exact le_max_left _ _
      · exact le_max_right _ _
    _ = _ := by ring

end QG.Scalar.Scattering
