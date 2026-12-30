import QG.Scalar.Measurements.NullFaces.Flux.FaceRadialPrimitive
import QG.Scalar.Measurements.NullFaces.Flux.FaceWardDensity

/-! A common finite angular core for both physical affine energy forms. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel
open QG.ScalarModel.Null QG.Scalar.Laboratory
open Filter MeasureTheory Set
open scoped ENNReal Topology ContDiff Interval
open private compact_derivatives from QG.Scalar.Measurements.Area.Focusing.AreaProbe
open private radialDerivative_le_energy halfEnergyConstant_lt_top smoothEnergyForm_lt_top
  from QG.Scalar.Measurements.NullFaces.Flux.FaceWardDensity

set_option autoImplicit false

variable {B ε : ℝ} {positive : Bool} {F G : Profile}

private theorem smoothList_finite (s : Finset ModeIndex)
    (hs : ∀ j ∉ s, G j = 0)
    (hg : ∀ j, ContDiff ℝ ∞ (G j)) (ht : ∀ j, tsupport (G j) ⊆ Ioo 0 B) :
    smoothList G (Ioo 0 B) := by
  have hc (j) : HasCompactSupport (G j) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure ((ht j).trans Ioo_subset_Icc_self)
  refine ⟨⟨⋃ j ∈ s, tsupport (G j), s.isCompact_biUnion (fun j _ => hc j),
    iUnion₂_subset fun j _ => ht j, ?_⟩, fun j _ => (hg j).of_le (by simp), ?_⟩
  · intro j
    by_cases hj : j ∈ s
    · exact subset_iUnion₂_of_subset j hj Subset.rfl
    · simp [hs j hj]
  intro n m
  rw [tsum_eq_sum (s := s)]
  · refine ENNReal.sum_lt_top.mpr fun j _ => ?_
    have hi : Integrable (fun t => (iteratedDeriv n (G j) t)^2) := by
      apply (((hg j).continuous_iteratedDeriv n (by simp)).pow 2).integrable_of_hasCompactSupport
      simpa only [pow_two] using (compact_derivatives (hc j) n).mul_right
        (f' := iteratedDeriv n (G j))
    exact (ofReal_integral_eq_lintegral_ofReal (hi.const_mul (((j.degree:ℝ)+1)^m))
      (Eventually.of_forall fun _ => by positivity)).symm.trans_lt ENNReal.ofReal_lt_top
  · intro j hj
    simp [hs j hj]

private def modeEnergy (positive : Bool) (B : ℝ) (F : Profile) (j : ModeIndex) : ℝ≥0∞ :=
  let n := (order positive j : ℝ)
  ∫⁻ t in Ioo 0 B, ENNReal.ofReal ((deriv (F j) t)^2 + n*(n+1)*(F j t/t)^2)

private theorem derivative_lt_top (he : energyForm positive B F < ⊤) (j : ModeIndex) :
    (∫⁻ t in Ioo 0 B, ENNReal.ofReal ((deriv (F j) t)^2)) < ⊤ :=
  ((radialDerivative_le_energy (positive := positive) j).trans
    (ENNReal.le_tsum (f := modeEnergy positive B F) j)).trans_lt he

/-- The smooth finite-mode approximation in the canonical energy uses
the shifted order on precisely the two low modes on positive cones. -/
theorem faceEnergy_core (hb : 0 < B)
    (hm : ∀ j, Measurable (F j) ∧ ∀ t ∉ Ioo 0 B, F j t = 0)
    (ha : ∀ j, AbsolutelyContinuousOnInterval (F j) 0 B)
    (he : energyForm positive B F < ⊤) (hε : 0 < ε) :
    ∃ G : Profile, (Function.support G).Finite ∧ smoothList G (Ioo 0 B) ∧
      energyForm positive B (F-G) < ENNReal.ofReal ε := by
  let E := modeEnergy positive B
  have ht := ENNReal.tendsto_tsum_compl_atTop_zero (f := E F) he.ne
  obtain ⟨s, hs⟩ := (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hε)))).exists
  let δ := (ε/2)/(s.card+1:ℝ)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  choose g hg hsg herr using fun j : ModeIndex =>
    faceRadial_core hb (hm j).1 (ha j) ((hm j).2 0 (by simp)) ((hm j).2 B (by simp))
      (derivative_lt_top he j) (order positive j) hδ
  let G : Profile := fun j => if j ∈ s then g j else 0
  have hz (j) (hj : j ∉ s) : G j = 0 := ite_eq_right hj
  have hsm (j) : ContDiff ℝ ∞ (G j) := by
    by_cases hj : j ∈ s
    · simpa only [G, ite_eq_left hj] using hg j
    · rw [hz _ hj]; exact contDiff_const
  have hsub (j) : tsupport (G j) ⊆ Ioo 0 B := by
    by_cases hj : j ∈ s
    · simpa only [G, ite_eq_left hj] using hsg j
    · simp [hz _ hj]
  refine ⟨G, s.finite_toSet.subset (fun j hj => Classical.byContradiction fun h => hj (hz j h)),
    smoothList_finite s hz hsm hsub, ?_⟩
  have hhead : ∑ j ∈ s, E (F-G) j ≤ ENNReal.ofReal (ε/2) := calc
    _ ≤ ∑ _j ∈ s, ENNReal.ofReal δ := Finset.sum_le_sum fun j hj => by
      simpa only [E, modeEnergy, Pi.sub_apply, G, ite_eq_left hj] using (herr j).le
    _ = ENNReal.ofReal (s.card * δ) := by
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    _ ≤ _ := by
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp [δ]
      rw [← mul_div_assoc]
      exact (div_le_iff₀ (by positivity : (0:ℝ) < s.card+1)).mpr (by nlinarith)
  have htail : (∑' j : {j // j ∉ s}, E (F-G) j) < ENNReal.ofReal (ε/2) := by
    refine lt_of_eq_of_lt (tsum_congr fun j => ?_) hs
    simp only [E, modeEnergy, Pi.sub_apply, hz _ j.property, Pi.zero_apply, sub_zero]
  change (∑' j, E (F-G) j) < _
  rw [← ENNReal.sum_add_tsum_compl s (E (F-G))]
  refine (ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hhead)
    hhead htail).trans_eq ?_
  rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
private theorem half_le_energy_before_completion (hb : 0 < B)
    (hm : ∀ j, Measurable (F j) ∧ ∀ t ∉ Ioo 0 B, F j t = 0)
    (ha : ∀ j, AbsolutelyContinuousOnInterval (F j) 0 B)
    (he : energyForm positive B F < ⊤) :
    halfSq F ≤ halfEnergyConstant B * energyForm positive B F := by
  have hbound (j) := (radialHalf_le_dirichlet hb (hm j).1 (ha j) (hm j).2
    (derivative_lt_top he j)).trans (mul_le_mul_of_nonneg_left
      (radialDerivative_le_energy (positive := positive) j) bot_le)
  unfold halfSq
  change ENNReal.ofReal (1/(2*Real.pi)) * (∑' j,
    ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (((F j p.1-F j p.2)/(p.1-p.2))^2)
      ∂(volume : Measure ℝ).prod volume) ≤ _
  refine (mul_le_mul_of_nonneg_left (ENNReal.tsum_le_tsum hbound) bot_le).trans_eq ?_
  rw [ENNReal.tsum_mul_left]
  unfold halfEnergyConstant energyForm
  simp only [mul_assoc]

private theorem smoothList_measurable_zero (hG : smoothList G (Ioo 0 B)) (j : ModeIndex) :
    Measurable (G j) ∧ ∀ t ∉ Ioo 0 B, G j t = 0 := by
  obtain ⟨K, _, hK, hsub⟩ := hG.1
  exact ⟨(hG.2.1 j 0).continuous.measurable, fun _ ht =>
    image_eq_zero_of_notMem_tsupport fun h => ht (hK (hsub j h))⟩

/-- Finite Dirichlet energy implies the full completion condition, with
the whole-line half norm of the zero extension on the original interval. -/
theorem faceEnergyDomain_of_finite (hb : 0 < B)
    (hm : ∀ j, Measurable (F j) ∧ ∀ t ∉ Ioo 0 B, F j t = 0)
    (ha : ∀ j, AbsolutelyContinuousOnInterval (F j) 0 B)
    (he : energyForm positive B F < ⊤) : energyDomain positive B F := by
  let K := halfEnergyConstant B
  have hK : K < ⊤ := halfEnergyConstant_lt_top B
  refine ⟨⟨hm, (half_le_energy_before_completion hb hm ha he).trans_lt
    (ENNReal.mul_lt_top hK he), ?_⟩, ha, he⟩
  intro ε hε
  let δ := ε/(1+K.toReal)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨G, _, hG, he'⟩ := faceEnergy_core hb hm ha he hδ
  have hms (j) := smoothList_measurable_zero hG j
  have hmd (j) : Measurable ((F-G) j) ∧ ∀ t ∉ Ioo 0 B, (F-G) j t = 0 :=
    ⟨(hm j).1.sub (hms j).1, fun t ht => by simp [(hm j).2 t ht, (hms j).2 t ht]⟩
  have had (j) := (ha j).sub ((hG.2.1 j 1).contDiffOn.absolutelyContinuousOnInterval
    (a := (0:ℝ)) (b := B))
  refine ⟨G, hG, ((half_le_energy_before_completion hb hmd had (he'.trans ENNReal.ofReal_lt_top)).trans
    (mul_le_mul_of_nonneg_left he'.le bot_le)).trans_lt ?_⟩
  change K * ENNReal.ofReal δ < _
  rw [← ENNReal.ofReal_toReal hK.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  apply (ENNReal.ofReal_lt_ofReal_iff hε).mpr
  dsimp [δ]
  rw [← mul_div_assoc]
  exact (div_lt_iff₀ (by positivity : 0 < 1+K.toReal)).mpr (by linarith)

/-- Every smooth list on the open affine segment is in either energy domain. -/
theorem faceEnergyDomain_smooth (hb : 0 < B) (hF : smoothList F (Ioo 0 B)) :
    energyDomain positive B F :=
  faceEnergyDomain_of_finite hb (smoothList_measurable_zero hF)
    (fun j => (hF.2.1 j 1).contDiffOn.absolutelyContinuousOnInterval) (smoothEnergyForm_lt_top hF)

end QG.Scalar.Measurements.Stations
