import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosurePhysicalInterval

/-! The white configuration subspace on the original Cartesian screen. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null
open QG.Boson QG.Scalar.Barriers QG.Scalar.Evaporation.TerminalAngularTranslation
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory.Enlargement

open private dialScreenPoint from QG.Scalar.Laboratory.Dials.DialOrderedSector

/-- The actual zero-shift displacement map uses the white configuration
from the ordinary Weyl construction, including its scalar phase. -/
def whiteConfigurationScreen : realFrameSpace →ₗᵢ[ℝ] dialScreen where
  toFun u := dialScreenPoint (configuration u) (config_valid u)
  map_add' u v := by
    apply Subtype.ext
    change ampLp (configuration (u + v)) = ampLp (configuration u) + ampLp (configuration v)
    rw [← ampLp_add (config_valid u) (config_valid v)]
    exact ampLp_congr (config_valid _) (amplitude_add (config_valid _) (config_valid _)) (config_add _ _)
  map_smul' r u := by
    apply Subtype.ext
    change ampLp (configuration (r • u)) = (r : ℂ) • ampLp (configuration u)
    rw [← ampLp_smul _ (config_valid u)]
    exact ampLp_congr (config_valid _) (amplitude_smul _ (config_valid _)) (config_smul _ _)
  norm_map' u := by
    change ‖ampLp (configuration u)‖ = ‖u‖
    have h0 : ampLp (configuration (0 : realFrameSpace)) = 0 := by
      apply frameRep_ext
      exact (frameRep_ampLp (config_valid 0)).trans (config_zero.trans realFrame_rep_zero.symm)
    simpa only [h0, dist_zero_right] using config_isometry.dist_eq u 0

theorem whiteConfigurationScreen_rep (u : realFrameSpace) :
    frameRep (whiteConfigurationScreen u : RealFrameAmbient) =ᵐ[volume] configuration u :=
  frameRep_ampLp (config_valid u)

/-- Exact white configuration range restricted by the actual physical low
momentum projection. No auxiliary choice of a conjugation is needed. -/
def screenWhiteBand (R : ℝ) : Submodule ℝ dialScreen :=
  whiteConfigurationScreen.toLinearMap.range ⊓
    LinearMap.ker (((areaEnclosureScreenMomentum.P (Iic R)).toLinearMap -
      LinearMap.id).restrictScalars ℝ)

private theorem low_eq_of_mem_screenWhiteBand {R : ℝ} {v : dialScreen} (hv : v ∈ screenWhiteBand R) :
    areaEnclosureScreenMomentum.P (Iic R) v = v :=
  sub_eq_zero.mp (LinearMap.mem_ker.mp hv.2)

theorem screenWhiteBand_closed (R : ℝ) : IsClosed (screenWhiteBand R : Set dialScreen) := by
  have he : (screenWhiteBand R : Set dialScreen) =
      range whiteConfigurationScreen ∩ {v | areaEnclosureScreenMomentum.P (Iic R) v = v} := by
    ext v
    change (∃ u, whiteConfigurationScreen u = v) ∧
        areaEnclosureScreenMomentum.P (Iic R) v - v = 0 ↔ _
    rw [sub_eq_zero]
    rfl
  rw [he]
  exact whiteConfigurationScreen.isometry.isClosedEmbedding.isClosed_range.inter
    (isClosed_eq (areaEnclosureScreenMomentum.P (Iic R)).continuous continuous_id)

theorem screenWhiteBand_isotropic (R : ℝ) : Isotropic (screenWhiteBand R) := by
  intro v hv w hw
  obtain ⟨u, rfl⟩ := hv.1
  obtain ⟨z, rfl⟩ := hw.1
  change (⟪ampLp (configuration u), ampLp (configuration z)⟫_ℂ).im = 0
  rw [ampLp_inner (config_valid _) (config_valid _), config_pair, Complex.ofReal_im]

theorem screenWhiteBand_high_zero (R : ℝ) (v : dialScreen) (hv : v ∈ screenWhiteBand R) :
    areaEnclosureScreenMomentum.P (Ioi R) v = 0 :=
  highCut_zero_of_lowCut_fixed areaEnclosureScreenMomentum R (low_eq_of_mem_screenWhiteBand hv)

private theorem configuration_point_zero_iff (u : realFrameSpace) (k : Space3) :
    configuration u k = 0 ↔ frameRep (u : RealFrameAmbient) k = 0 := by
  constructor
  · intro h
    funext i
    have hi := congrFun h i
    by_cases hsc : i = sc
    · subst i
      simp only [configuration, undoScalar, ite_true, Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
    · simpa only [configuration, undoScalar, hsc, ite_false] using hi
  · intro h
    funext i
    have hi := congrFun h i
    by_cases hsc : i = sc
    · subst i
      simp only [Pi.zero_apply] at hi
      simp [configuration, undoScalar, hi]
    · simpa [configuration, undoScalar, hsc] using hi

/-- The low projection is exactly the almost-everywhere support condition
for the original white configuration. The support constraint retains R. -/
theorem screenWhiteBand_mem_iff {R : ℝ} {v : dialScreen} :
    v ∈ screenWhiteBand R ↔ ∃ u : realFrameSpace, whiteConfigurationScreen u = v ∧
      ∀ᵐ k ∂volume, R < ‖k‖ → frameRep (u : RealFrameAmbient) k = 0 := by
  let S := (fun k : Space3 => ‖k‖) ⁻¹' Iic R
  have hS : MeasurableSet S := continuous_norm.measurable measurableSet_Iic
  have hRep (u : realFrameSpace) :
      frameRep (areaEnclosureScreenMomentum.P (Iic R) (whiteConfigurationScreen u) : RealFrameAmbient)
        =ᵐ[volume] S.indicator (frameRep (whiteConfigurationScreen u : RealFrameAmbient)) := by
    rw [areaEnclosureScreenMomentum_mask (Iic R) measurableSet_Iic]
    exact dialScreenMask_rep hS (whiteConfigurationScreen u)
  constructor
  · intro hv
    obtain ⟨u,rfl⟩ := hv.1
    refine ⟨u, rfl, ?_⟩
    change whiteConfigurationScreen u ∈ screenWhiteBand R at hv
    have he := hRep u
    rw [low_eq_of_mem_screenWhiteBand hv] at he
    filter_upwards [he, whiteConfigurationScreen_rep u] with k hk hConfig hCut
    have hkS : k ∉ S := not_le_of_gt hCut
    rw [indicator_of_notMem hkS, hConfig] at hk
    exact (configuration_point_zero_iff u k).mp hk
  · rintro ⟨u,rfl,hSupport⟩
    refine ⟨⟨u,rfl⟩,?_⟩
    apply LinearMap.mem_ker.mpr
    change areaEnclosureScreenMomentum.P (Iic R) (whiteConfigurationScreen u) -
      whiteConfigurationScreen u = 0
    apply sub_eq_zero.mpr
    apply Subtype.ext
    apply frameRep_ext
    filter_upwards [hRep u, whiteConfigurationScreen_rep u, hSupport] with k hk hConfig hCut
    by_cases hkS : k ∈ S
    · exact hk.trans (indicator_of_mem hkS _)
    · have hgt : R < ‖k‖ := lt_of_not_ge hkS
      rw [indicator_of_notMem hkS] at hk
      exact hk.trans (hConfig.trans ((configuration_point_zero_iff u k).mpr (hCut hgt))).symm

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {H : Harmonics} {I : Band}

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- Exact Gaussian enlargement of the supplied physical chiral interval
by the installed low-band white configurations. -/
theorem physical_enlargement (B : FlatInverse e H I) (t R : ℝ) (hR : 1 ≤ R) :
    let K := screenInterval B t
    let C_R := screenWhiteBand R
    let H_R := K ⊔ C_R
    Disjoint K C_R ∧ IsClosed (H_R : Set dialScreen) ∧ Separated H_R ∧
    IsClosed (tomitaGraph H_R) ∧ Dense (Prod.fst '' tomitaGraph H_R) ∧
    ∀ ⦃v w w' : dialScreen⦄,
      (v, w) ∈ tomitaGraph H_R → (v, w') ∈ tomitaGraph H_R → w = w' := by
  obtain ⟨A, _, hProp⟩ := screenInterval_complexPropagation B t
  let _ : CompleteSpace dialScreen := areaEnclosureScreenHilbert.complete
  exact standard_sum (E := areaEnclosureScreenHilbert.E) areaRadialPropagationExponent_mem.1 areaRadialPropagationExponent_mem.2.le
    (screenInterval_closed B t) (screenWhiteBand_closed R) (screenInterval_separated B t)
    (screenInterval_complexDomain_dense B t) (screenWhiteBand_isotropic R)
    (hProp R hR) (screenWhiteBand_high_zero R)

end QG.Scalar.Laboratory.Enlargement
