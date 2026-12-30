import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeActivation
import QG.Scalar.Geometry.Radial.Evolution.RadialProjectedProbeTail

/-! Projected active reads and the actual placed translation measure. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Boson QG.Canonical.BH.FractionSymbol
open QG.Scalar.Geometry
open private amplitude_translated normAmp_translate_exact projected_probePower_sub_bound
  from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private scalar_probe_pair_project_swap from QG.Scalar.Geometry.Radial.Evolution.RadialProjectedProbeTail

variable {s : Schedule} {j : ℕ}

/-- Move the installed projection to a fixed scalar probe before bounding
the error. The estimate is uniform over the entire placement space. -/
theorem regularHeatScheduledTube_projected_probe_error (S : Stage s j)
    {z : Amp} (hz : Amplitude z) (i : Fin S.count) (y : Space3) :
    ‖pairAmp (S.probe i) (scalar (S.project (DS.translate y z))) -
      pairAmp (S.probe i) (scalar (DS.translate y z))‖ ≤
      normAmp (scalar (S.project (S.probe i)) - S.probe i) * normAmp (scalar z) := by
  let p := S.probe i
  let q := scalar (S.project p)
  let v := scalar (DS.translate y z)
  have hp : Amplitude p := (S.probes i).1.1
  have hq : Amplitude q := amplitude_scalar_part (stage_project_amplitude _ _)
  have hv : Amplitude v := amplitude_scalar_part (amplitude_translated hz y)
  have hSub : pairAmp q v - pairAmp p v = pairAmp (q - p) v := by
    rw [← ampLp_inner hq hv, ← ampLp_inner hp hv, ← ampLp_inner (amplitude_sub hq hp) hv,
      ampLp_sub hq hp, inner_sub_left]
  rw [scalar_probe_pair_project_swap S hp (S.probes i).2 (amplitude_translated hz y)]
  change ‖pairAmp q v - pairAmp p v‖ ≤ _
  rw [hSub]
  exact (pair_bound (amplitude_sub hq hp) hv).trans_eq (by
    dsimp only [q, p, v]
    rw [scalar_translate, normAmp_translate_exact])

/-- A pointwise margin on the unprojected reference probes, together with
mesh and fitted/reference error margins, excludes all strictly active
projected reads outside the prescribed ball. -/
theorem regularHeatScheduledTube_read_radius_of_probe_tail (S : Stage s j)
    {z w : Amp} (hz : Amplitude z) (hw : Amplitude w) (H : ℝ) (η : Fin S.count → ℝ)
    (hTail : ∀ y ∉ closedBall (0 : Space3) H, ∀ i,
      ‖pairAmp (S.probe i) (scalar (DS.translate y w))‖ +
        normAmp (scalar (S.project (S.probe i)) - S.probe i) * normAmp (scalar w) ≤ η i)
    (hMargin :
      let D := lpNorm (fun k => z k sc - w k sc) 2 volume
      let B := lpNorm (fun k => w k sc) 2 volume
      let C := ∑ i, (lpNorm (fun k => S.probe i k sc) 2 volume) ^ 2
      (∑ i, η i ^ 2) + D * (2 * B + D) * C ≤ S.edge) :
    ∀ y, S.edge < probePower S.probe (S.project (DS.translate y z)) →
      y ∈ closedBall (0 : Space3) H := by
  intro y hA
  by_contra hOut
  have hReference : probePower S.probe (S.project (DS.translate y w)) ≤ ∑ i, η i ^ 2 := by
    apply Finset.sum_le_sum
    intro i _
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    let v := pairAmp (S.probe i) (scalar (S.project (DS.translate y w)))
    let u := pairAmp (S.probe i) (scalar (DS.translate y w))
    have hTri : ‖v‖ ≤ ‖v - u‖ + ‖u‖ := by
      calc
        ‖v‖ = ‖(v - u) + u‖ := by rw [sub_add_cancel]
        _ ≤ ‖v - u‖ + ‖u‖ := norm_add_le _ _
    have hError : ‖v - u‖ ≤
        normAmp (scalar (S.project (S.probe i)) - S.probe i) * normAmp (scalar w) :=
      regularHeatScheduledTube_projected_probe_error S hw i y
    exact hTri.trans ((add_le_add hError (le_refl ‖u‖)).trans
      ((add_comm _ ‖u‖).trans_le (hTail y hOut i)))
  let D := lpNorm (fun k => z k sc - w k sc) 2 volume
  let B := lpNorm (fun k => w k sc) 2 volume
  let C := ∑ i, (lpNorm (fun k => S.probe i k sc) 2 volume) ^ 2
  have hDifference : probePower S.probe (S.project (DS.translate y z)) -
      probePower S.probe (S.project (DS.translate y w)) ≤ D * (2 * B + D) * C :=
    (le_abs_self _).trans (projected_probePower_sub_bound S hz hw y)
  have hBound : probePower S.probe (S.project (DS.translate y z)) ≤ S.edge := by
    calc
      _ ≤ D * (2 * B + D) * C + probePower S.probe (S.project (DS.translate y w)) :=
        sub_le_iff_le_add.mp hDifference
      _ ≤ D * (2 * B + D) * C + ∑ i, η i ^ 2 := add_le_add le_rfl hReference
      _ = (∑ i, η i ^ 2) + D * (2 * B + D) * C := add_comm _ _
      _ ≤ _ := hMargin
  exact hA.not_ge hBound

/-- The actual cutoff weight on the complement of the prescribed ball
costs at most its original first moment divided by the radius. This is
a bound on the unnormalized placed measure in spatial Lebesgue measure. -/
theorem regularHeatScheduledTube_placed_tail_le (S : Stage s j) (hValid : S.valid)
    {z : Amp} (hz : z ∈ S.tube) {H : ℝ} (hH : 0 < H) :
    (∫ y in (closedBall (0 : Space3) H)ᶜ, weight S.probe S.cutoff z y) ≤
      (∫ y, ‖weight S.probe S.cutoff z y • y‖) / H := by
  let W := weight S.probe S.cutoff z
  obtain ⟨_, _, _, _, _, hLaw⟩ := hValid
  obtain ⟨_, hW, hMoment, _⟩ := hLaw z hz
  have hW₀ (y : Space3) : 0 ≤ W y := by
    have h0 : S.cutoff 0 = 0 := S.cutoffStep.2.2.2.1 _ S.edgePositive.le
    change 0 ≤ S.cutoff (probePower S.probe (DS.translate y z))
    rw [← h0]
    exact S.cutoffStep.2.2.1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hBd (y : Space3) (hy : y ∈ (closedBall (0 : Space3) H)ᶜ) :
      W y ≤ (H⁻¹ : ℝ) * ‖W y • y‖ := by
    have hyR : H ≤ ‖y‖ := le_of_lt (lt_of_not_ge
      (fun h => hy (mem_closedBall_zero_iff.mpr h)))
    rw [norm_smul, Real.norm_of_nonneg (hW₀ y)]
    calc
      W y = H⁻¹ * (W y * H) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hyR (hW₀ y))
        (inv_nonneg.mpr hH.le)
  calc
    _ ≤ ∫ y in (closedBall (0 : Space3) H)ᶜ, H⁻¹ * ‖W y • y‖ := by
      exact setIntegral_mono_on hW.integrableOn (hMoment.norm.const_mul _).integrableOn
        measurableSet_closedBall.compl hBd
    _ ≤ ∫ y, H⁻¹ * ‖W y • y‖ := by
      exact setIntegral_le_integral (hMoment.norm.const_mul _) (.of_forall fun _ => by positivity)
    _ = _ := by rw [integral_const_mul, div_eq_inv_mul]

end QG.Scalar.Fields
