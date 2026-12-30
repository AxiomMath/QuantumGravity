import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureChiralDensity
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureScreenCoordinates

/-! The completed chiral Hilbert sum on the physical Cartesian screen. -/

noncomputable section

open Filter Function MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Canonical.Null
open QG.Scalar.Barriers QG.Scalar.Evaporation.TerminalAngularTranslation
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Laboratory

private abbrev PositiveRadial := Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))

private theorem radialMeasure_coe : MeasurePreserving
    (Subtype.val : Ioi (0 : ℝ) → ℝ) areaRadialMeasure (volume.restrict (Ioi (0 : ℝ))) :=
  measurePreserving_subtype_coe measurableSet_Ioi

private def radialSubtypeIsometry : PositiveRadial →ₗᵢ[ℂ] AreaRadialLp :=
  Lp.compMeasurePreservingₗᵢ ℂ Subtype.val radialMeasure_coe

private theorem radialSubtypeIsometry_surjective : Surjective radialSubtypeIsometry := by
  intro v
  let F := Function.extend Subtype.val (v : Ioi (0 : ℝ) → ℂ) (fun _ => 0)
  have hF : F ∘ Subtype.val = (v : Ioi (0 : ℝ) → ℂ) :=
    funext fun y => Subtype.val_injective.extend_apply (v : Ioi (0 : ℝ) → ℂ) (fun _ => 0) y
  have hLp : MemLp F 2 (volume.restrict (Ioi (0 : ℝ))) := by
    rw [← radialMeasure_coe.map_eq, (MeasurableEmbedding.subtype_coe measurableSet_Ioi).memLp_map_measure_iff, hF]
    exact Lp.memLp v
  refine ⟨hLp.toLp F, ?_⟩
  change Lp.compMeasurePreserving Subtype.val radialMeasure_coe (hLp.toLp F) = v
  rw [Lp.toLp_compMeasurePreserving]
  apply Lp.ext
  simpa only [hF] using (MemLp.coeFn_toLp (hLp.comp_measurePreserving radialMeasure_coe))

private def radialSubtypeEquiv : PositiveRadial ≃ₗᵢ[ℂ] AreaRadialLp :=
  LinearIsometryEquiv.ofSurjective radialSubtypeIsometry radialSubtypeIsometry_surjective

private theorem radialSubtypeEquiv_ae (f : PositiveRadial) :
    radialSubtypeEquiv f =ᵐ[areaRadialMeasure] (f : ℝ → ℂ) ∘ Subtype.val :=
  Lp.coeFn_compMeasurePreserving f radialMeasure_coe

private theorem two_toReal_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

private def angularSubtypeCoordinates (v : AreaAngularChiral ModeIndex) : AreaScreenCoordinates :=
  ⟨fun j => radialSubtypeEquiv (v j), memℓp_gen (by
    simpa only [LinearIsometryEquiv.norm_map] using Memℓp.summable two_toReal_pos (lp.memℓp v))⟩

private def angularSubtypeIsometry : AreaAngularChiral ModeIndex →ₗᵢ[ℂ] AreaScreenCoordinates where
  toFun := angularSubtypeCoordinates
  map_add' v w := lp.ext (funext fun j => radialSubtypeEquiv.map_add (v j) (w j))
  map_smul' r v := lp.ext (funext fun j => radialSubtypeEquiv.map_smul r (v j))
  norm_map' v := by
    change ‖angularSubtypeCoordinates v‖ = ‖v‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have h₁ := lp.norm_rpow_eq_tsum two_toReal_pos (angularSubtypeCoordinates v)
    have h₂ := lp.norm_rpow_eq_tsum two_toReal_pos v
    simp only [show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num, Real.rpow_two] at h₁ h₂
    rw [h₁, h₂]
    exact tsum_congr fun j => congrArg (fun r : ℝ => r^2) (radialSubtypeEquiv.norm_map (v j))

private theorem angularSubtypeIsometry_apply (v : AreaAngularChiral ModeIndex) (j : ModeIndex) :
    angularSubtypeIsometry v j = radialSubtypeEquiv (v j) := rfl

private def angularSubtypeEquiv : AreaAngularChiral ModeIndex ≃ₗᵢ[ℂ] AreaScreenCoordinates :=
  LinearIsometryEquiv.ofSurjective angularSubtypeIsometry (by
    intro w
    refine ⟨⟨fun j => radialSubtypeEquiv.symm (w j), memℓp_gen ?_⟩, ?_⟩
    · simpa only [LinearIsometryEquiv.norm_map] using Memℓp.summable two_toReal_pos (lp.memℓp w)
    · apply lp.ext
      funext j
      rw [angularSubtypeIsometry_apply]
      exact radialSubtypeEquiv.apply_symm_apply _)

/-- The full signed logit Hilbert sum and the physical screen at the
assigned date are isometrically equivalent by the exact compact
interval chiral map in each original angular mode. -/
def areaEnclosureChiralScreenEquiv {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
    {H : Harmonics} {J : Band} (B : FlatInverse e H J) (t : ℝ) :
    AreaAngularLogit ModeIndex c ≃ₗᵢ[ℂ] dialScreen :=
  ((LinearIsometryEquiv.ofSurjective (areaEnclosureAngularChiralIsometry B ModeIndex)
    (areaEnclosureAngularChiralIsometry_surjective B ModeIndex)).trans angularSubtypeEquiv).trans
      (areaEnclosureScreenCoordinates t).symm

theorem areaEnclosureChiralScreenEquiv_apply_ae {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {J : Band} (B : FlatInverse e H J)
    (t : ℝ) (v : AreaAngularLogit ModeIndex c) (j : ModeIndex) :
    areaEnclosureScreenCoordinates t (areaEnclosureChiralScreenEquiv B t v) j
      =ᵐ[areaRadialMeasure]
      (areaEnclosureChiralLogitIsometry B (v j) : ℝ → ℂ) ∘ Subtype.val := by
  rw [show areaEnclosureScreenCoordinates t (areaEnclosureChiralScreenEquiv B t v) =
    angularSubtypeIsometry (areaEnclosureAngularChiralIsometry B ModeIndex v) from
      (areaEnclosureScreenCoordinates t).apply_symm_apply _,
    angularSubtypeIsometry_apply, areaEnclosureAngularChiralIsometry_apply]
  exact radialSubtypeEquiv_ae _

/-- The graph of the original real interval on the physical screen. -/
def areaEnclosureChiralScreenTomita {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
    {H : Harmonics} {J : Band} (B : FlatInverse e H J) (t : ℝ) : Set (dialScreen × dialScreen) :=
  let E := areaEnclosureChiralScreenEquiv B t
  Prod.map E E '' areaAngularLogitTomitaGraph ModeIndex c

theorem areaEnclosureChiralScreenTomita_closed {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {J : Band} (B : FlatInverse e H J) (t : ℝ) :
    IsClosed (areaEnclosureChiralScreenTomita B t) := by
  let E := areaEnclosureChiralScreenEquiv B t
  have hE : Isometry (Prod.map E E) := Isometry.of_dist_eq fun v w => by
    simp only [Prod.dist_eq, Prod.map_fst, Prod.map_snd, E.dist_map]
  exact hE.isClosedEmbedding.isClosedMap _ (areaAngularLogitTomita_closed ModeIndex c)

theorem areaEnclosureChiralScreenTomita_dense_domain {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {J : Band} (B : FlatInverse e H J) (t : ℝ) :
    Dense (Prod.fst '' areaEnclosureChiralScreenTomita B t) := by
  classical
  let E := areaEnclosureChiralScreenEquiv B t
  rw [areaEnclosureChiralScreenTomita, image_image]
  change Dense ((E ∘ Prod.fst) '' areaAngularLogitTomitaGraph ModeIndex c)
  have he : (E ∘ Prod.fst) '' areaAngularLogitTomitaGraph ModeIndex c =
      E '' (Prod.fst '' areaAngularLogitTomitaGraph ModeIndex c) := by rw [image_image]; rfl
  rw [he]
  intro y
  obtain ⟨v, rfl⟩ := E.surjective y
  exact image_closure_subset_closure_image E.continuous
    ⟨v, areaAngularLogitTomita_dense_domain ModeIndex c v, rfl⟩

private theorem screenTomita_mem_iff {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
    {H : Harmonics} {J : Band} (B : FlatInverse e H J) (t : ℝ)
    {v w : AreaAngularLogit ModeIndex c} :
    let E := areaEnclosureChiralScreenEquiv B t
    (E v,E w) ∈ areaEnclosureChiralScreenTomita B t ↔
      (v,w) ∈ areaAngularLogitTomitaGraph ModeIndex c := by
  dsimp only
  let E := areaEnclosureChiralScreenEquiv B t
  constructor
  · rintro ⟨⟨a,b⟩, h, he⟩
    have ha : a = v := E.injective (congrArg Prod.fst he)
    have hb : b = w := E.injective (congrArg Prod.snd he)
    simpa only [ha, hb] using h
  · intro h
    exact ⟨(v,w),h,rfl⟩

set_option maxHeartbeats 1200000 in
/-- The signed modular multiplier gives the form on the entire physical
screen for the closed Tomita graph at the assigned date. -/
theorem areaEnclosureChiralScreen_delta_iff_form {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {J : Band} (B : FlatInverse e H J) (t : ℝ)
    (v z : AreaAngularLogit ModeIndex c) :
    let E := areaEnclosureChiralScreenEquiv B t
    (v,z) ∈ areaAngularLogitMulGraph ModeIndex c areaMonopoleLogitDelta ↔
      ∃ a, (E v,a) ∈ areaEnclosureChiralScreenTomita B t ∧
        ∀ y b : dialScreen, (y,b) ∈ areaEnclosureChiralScreenTomita B t →
          ⟪a,b⟫_ℂ = ⟪y,E z⟫_ℂ := by
  classical
  dsimp only
  let E := areaEnclosureChiralScreenEquiv B t
  rw [areaAngularLogitDelta_graph_iff_tomita_form]
  constructor
  · rintro ⟨a,ha,h⟩
    refine ⟨E a,(screenTomita_mem_iff B t).mpr ha,?_⟩
    intro y b hy
    obtain ⟨y', rfl⟩ := E.surjective y
    obtain ⟨b', rfl⟩ := E.surjective b
    have hy' := (screenTomita_mem_iff B t).mp hy
    change ⟪E a, E b'⟫_ℂ = ⟪E y', E z⟫_ℂ
    rw [E.inner_map_map, E.inner_map_map]
    exact h y' b' hy'
  · rintro ⟨a,ha,h⟩
    obtain ⟨a', rfl⟩ := E.surjective a
    refine ⟨a',(screenTomita_mem_iff B t).mp ha,fun y b hy => ?_⟩
    have h' : ⟪E a', E b⟫_ℂ = ⟪E y, E z⟫_ℂ :=
      h (E y) (E b) ((screenTomita_mem_iff B t).mpr hy)
    rwa [E.inner_map_map, E.inner_map_map] at h'

end QG.Scalar.Laboratory
