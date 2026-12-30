import QG.Scalar.Geometry.MassVariation.MassRayTranslatedRateFields
import QG.Scalar.Geometry.MassVariation.MassRayStrongShift
import QG.Scalar.Geometry.MassVariation.MassRayEntranceStrongPairing

/-! The physical entrance residual with joint spatial translation, ray
date, and all eight strong auxiliary increments as independent inputs. -/

noncomputable section
open Set Filter
open scoped ContDiff InnerProductSpace Topology
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open private continuationCentreValue_memLp_six from QG.Scalar.Geometry.MassVariation.MassRayEntranceStrongResidual
open private auxiliarySlot_shiftAuxFields from QG.Scalar.Geometry.Dirichlet.VariationOrbit
open private compactAux_shift from QG.Scalar.Geometry.MassVariation.MassRayHessianTranslation
open private dense_includeCompactWeak from QG.Scalar.Geometry.MassVariation.MassRayWideWeakInverse

@[reducible] private local instance translatedEntranceWeakNormed : NormedSpace ℝ WeakAuxiliary :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : AuxiliarySlot => ScalarCompletion 0)
@[reducible] private local instance translatedEntranceWeakInner : InnerProductSpace ℝ WeakAuxiliary :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : AuxiliarySlot => ScalarCompletion 0)

private theorem translate_add_smul (x : Space3) (y w : Amp) (r : ℝ) :
    DS.translate x (y + r • w) = DS.translate x y + r • DS.translate x w := by
  funext k
  simp only [DS.translate, Pi.add_apply, Pi.smul_apply, smul_add]
  congr 1
  exact smul_comm _ _ _

private theorem translate_zero (y : Amp) : DS.translate 0 y = y := by
  funext k
  simp [DS.translate, cis]

private theorem shiftAuxFields_zero (a : Aux) : shiftAuxFields 0 a = a := by
  have h (q : AuxiliarySlot) : auxiliarySlot (shiftAuxFields 0 a) q = auxiliarySlot a q := by
    rw [auxiliarySlot_shiftAuxFields]
    simp
  exact Prod.ext (Prod.ext (h (false,none)) (funext fun i => h (false,some i)))
    (Prod.ext (h (true,none)) (funext fun i => h (true,some i)))

private theorem nativeAuxiliaryIncrement_zero' : nativeAuxiliaryIncrement 0 = 0 := by
  simp [nativeAuxiliaryIncrement]
  rfl

theorem translatedStrongRayFree_shift (y w : Amp) (z : StrongTranslatedRayParameter) :
    translatedStrongRayFree y w z = DS.translate (-z.1) (y + z.2.1 • w) :=
  (translate_add_smul _ _ _ _).symm

theorem translatedStrongRayAuxiliary_shift (a : Aux) (z : StrongTranslatedRayParameter) :
    translatedStrongRayAuxiliary a z = shiftAuxFields z.1
      (strongRayAuxiliary a (z.2.1, strongAuxiliaryShift (-z.1) z.2.2)) := by
  unfold translatedStrongRayAuxiliary strongRayAuxiliary
  rw [shiftAuxFields_add, nativeAuxiliaryIncrement_shift, shiftAuxFields_cancel]

theorem translatedStrongRayAuxiliary_push (a : Aux) (x : Space3) (z : StrongRayParameter) :
    translatedStrongRayAuxiliary a (x,(z.1,strongAuxiliaryShift x z.2)) =
      shiftAuxFields x (strongRayAuxiliary a z) := by
  unfold translatedStrongRayAuxiliary strongRayAuxiliary
  rw [shiftAuxFields_add, nativeAuxiliaryIncrement_shift]

@[simp] theorem translatedStrongRayFree_at_zero (y w : Amp) (z : StrongRayParameter) :
    translatedStrongRayFree y w (0,z) = y + z.1 • w := by
  simp only [translatedStrongRayFree, neg_zero, translate_zero]

@[simp] theorem translatedStrongRayAuxiliary_at_zero (a : Aux) (z : StrongRayParameter) :
    translatedStrongRayAuxiliary a (0,z) = strongRayAuxiliary a z := by
  simp only [translatedStrongRayAuxiliary, shiftAuxFields_zero]

/-- Compact weak tests are equivalent after a common physical shift of
the free and auxiliary fields. -/
theorem weakVariation_stationary_shift_iff (c : Constants) (y : Amp) (a : Aux) (x : Space3) :
    (∀ v, QG.ScalarModel.variation v → weakVariation c (DS.translate (-x) y) (shiftAuxFields x a) v = 0) ↔
      (∀ v, QG.ScalarModel.variation v → weakVariation c y a v = 0) := by
  constructor
  · intro h v hv
    obtain ⟨b,rfl⟩ := exists_testAux hv
    have H := h (testAux (shiftTestAux x b)) (compactAux_shift x b hv)
    rw [testAux_shiftTestAux, weakVariation_shift] at H
    exact H
  · intro h v hv
    obtain ⟨b,rfl⟩ := exists_testAux hv
    have H := h (testAux (shiftTestAux (-x) b)) (compactAux_shift (-x) b hv)
    rw [← weakVariation_shift c y a _ x, ← testAux_shiftTestAux, shiftTestAux_cancel_neg] at H
    exact H

/-- The actual translated entrance residual is Cⁿ on the product of the
full translation space and a common order-six ball. It pairs with the
original physical weak variation and has the same zero set there. -/
private theorem continuationCentre_translatedStrongResidual_uniform
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) (w : Amp) (hw : SmoothEnergy w) :
    ∃ r > (0 : ℝ), ∀ (n : ℕ), ∃ F : StrongTranslatedRayParameter → (AuxiliarySlot → ScalarCompletion 6),
      ContDiffOn ℝ n F ((univ : Set Space3) ×ˢ Metric.ball 0 r) ∧ F 0 = 0 ∧
      (∀ z : StrongTranslatedRayParameter, z.2 ∈ Metric.ball 0 r →
        ∀ v : TestAux, compactAux v →
          ⟪strongAuxiliaryForget (F z), includeWeakAux v⟫_ℝ =
            weakVariation units (translatedStrongRayFree (A.y t) w z)
              (translatedStrongRayAuxiliary (A.a t) z) (testAux v)) ∧
      (∀ z : StrongTranslatedRayParameter, z.2 ∈ Metric.ball 0 r →
        (F z = 0 ↔ ∀ v, QG.ScalarModel.variation v → weakVariation units
          (translatedStrongRayFree (A.y t) w z) (translatedStrongRayAuxiliary (A.a t) z) v = 0)) := by
  obtain ⟨_,hy,_,_,_,hstat,_⟩ := A.lift t
  obtain ⟨r,hr,m,M,hm,hM,hdet⟩ := continuationStrongRay_det_range A t w hw
  refine ⟨r,hr,fun n => ?_⟩
  let B := Metric.ball (0 : StrongRayParameter) r
  let U : Set StrongTranslatedRayParameter := univ ×ˢ B
  let S : Set StrongTranslatedRayParameter := univ ×ˢ (B ∩ SchwartzAuxiliaryParameters)
  have hS (z : StrongTranslatedRayParameter) (hz : z ∈ S) : z.2 ∈ SchwartzAuxiliaryParameters :=
    hz.2.2
  have hfdet (z : StrongTranslatedRayParameter) (hz : z.2 ∈ B) (x : Space3) :
      let d := (baseDensityValues units (translatedStrongRayFree (A.y t) w z)
        (translatedStrongRayAuxiliary (A.a t) z) x).metric.det
      m ≤ d ∧ d ≤ M := by
    let p : StrongRayParameter := (z.2.1, strongAuxiliaryShift (-z.1) z.2.2)
    have hp : ‖p‖ < r := by
      simp only [B, Metric.mem_ball, dist_zero_right] at hz
      simpa only [p, Prod.norm_def, norm_strongAuxiliaryShift] using hz
    simpa only [translatedStrongRayFree_shift, translatedStrongRayAuxiliary_shift,
      baseDensityValues_shift, p] using hdet p hp (x+z.1)
  obtain ⟨hV,hTop,h₆⟩ := translatedStrongRayValue_jets hy hw (A.a t)
    (continuation_centre_value_spatialJetMemLp A t) (continuationCentreValue_memLp_six A t)
    (U := U) hS n
  have hs (q : AuxiliarySlot) (m : ℕ) : ContDiff ℝ m (auxiliarySlot (A.a t) q) :=
    (hstat.regular _ (auxiliarySlot_mem (A.a t) q)).1 m
  have hA (q : AuxiliarySlot) (i : Axis) : SpatialJetMemLp 2 (partialD (auxiliarySlot (A.a t) q) i) := by
    refine ⟨fun n => partialD_smooth (hs q (n+1)) i, fun l => ?_⟩
    simpa only [spatialDifferentialWord_real, spatialDerivative, List.foldr_append, List.foldr_cons,
      List.foldr_nil] using
      continuation_centre_auxiliary_spatialDerivative_memLp_two A t q (l ++ [i]) (by simp)
  obtain ⟨hR,hRmem⟩ := translatedStrongRayRate_jets hy hw (A.a t) hs hA (U := U) hS n
  obtain ⟨F,hF,hpair,hzero⟩ := canonicalStrongResidual_of_value_coordinates units
    (translatedStrongRayFree (A.y t) w) (translatedStrongRayAuxiliary (A.a t)) hm hM
    (fun z hz x => hfdet z hz.2.1 x) hV hTop h₆ hR
    (fun z hz i => (hRmem z hz i).1) (fun z hz i => (hRmem z hz i).2)
  have hbase : (0 : StrongTranslatedRayParameter) ∈ S := ⟨mem_univ _,
    Metric.mem_ball_self hr, ⟨fun _ => 0, fun q => by rw [map_zero]; rfl⟩⟩
  have hF₀ : F 0 = 0 := by
    apply hzero 0 hbase
    · change Energy.Stationary units (translatedStrongRayFree (A.y t) w (0,0)) 0
        (translatedStrongRayAuxiliary (A.a t) (0,0))
      simpa only [translatedStrongRayFree_at_zero, translatedStrongRayAuxiliary_at_zero,
        Prod.fst_zero, Prod.snd_zero, strongRayAuxiliary, zero_smul, nativeAuxiliaryIncrement_zero',
        add_zero] using hstat
    · change SmoothEnergy (translatedStrongRayFree (A.y t) w (0,0))
      simpa only [translatedStrongRayFree_at_zero, Prod.fst_zero, zero_smul, add_zero] using hy
  have hfull (x : Space3) (z : StrongRayParameter) (hz : z ∈ B) (v : TestAux) (hv : compactAux v) :
      ⟪strongAuxiliaryForget (F (x,z)), includeWeakAux v⟫_ℝ =
        weakVariation units (translatedStrongRayFree (A.y t) w (x,z))
          (translatedStrongRayAuxiliary (A.a t) (x,z)) (testAux v) := by
    have hsl : ContinuousOn (fun z : StrongRayParameter => F (x,z)) B :=
      hF.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hz => ⟨mem_univ _,hz⟩)
    have hAs (q : AuxiliarySlot) : ContDiff ℝ 2 (auxiliarySlot (shiftAuxFields x (A.a t)) q) := by
      rw [auxiliarySlot_shiftAuxFields]
      exact (hs q 2).comp (contDiff_id.add contDiff_const)
    have hVs : Continuous (fun y =>
        (baseDensityValues units (DS.translate (-x) (A.y t)) (shiftAuxFields x (A.a t)) y).coords) := by
      simp only [baseDensityValues_shift]
      exact (((continuation_centre_value_spatialJetMemLp A t).smooth 0).continuous).comp
        (continuous_id.add continuous_const)
    have hc := weakVariation_continuousOn_strongRay (smoothEnergy_translate hy (-x))
      (smoothEnergy_translate hw (-x)) (shiftAuxFields x (A.a t))
      hAs hVs (U := B) hm hM (fun z hz => hfdet (x,z) hz) v hv
    exact strongResidual_pairing_extend Metric.isOpen_ball (fun z => F (x,z)) hsl _ hc v
      (fun _ hz hs => hpair _ ⟨mem_univ _,hz,hs⟩ v hv) z hz
  refine ⟨F,hF,hF₀,fun z => hfull z.1 z.2,?_⟩
  rintro ⟨x,z⟩ hz
  exact strongResidual_zero_iff_weakVariation (F (x,z)) (hfull x z hz)

private theorem strongResidual_eq_of_weakPairing
    (u w : AuxiliarySlot → ScalarCompletion 6) (h : ∀ v : TestAux, compactAux v →
      ⟪strongAuxiliaryForget u, includeWeakAux v⟫_ℝ =
      ⟪strongAuxiliaryForget w, includeWeakAux v⟫_ℝ) : u = w := by
  apply strongAuxiliaryForget_injective
  apply ext_inner_right ℝ
  intro v
  refine dense_includeCompactWeak.induction_on v
    (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) ?_
  exact fun b => h b.val b.property

/-- The residual is smooth to all orders on the same determinant ball.
Exact weak pairings uniquely determine the strong residual there. -/
theorem continuationCentre_translatedStrongResidual_smooth
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) (w : Amp) (hw : SmoothEnergy w) :
    ∃ r > (0 : ℝ), ∃ F : StrongTranslatedRayParameter → (AuxiliarySlot → ScalarCompletion 6),
      ContDiffOn ℝ ∞ F ((univ : Set Space3) ×ˢ Metric.ball 0 r) ∧ F 0 = 0 ∧
      (∀ z : StrongTranslatedRayParameter, z.2 ∈ Metric.ball 0 r →
        ∀ v : TestAux, compactAux v →
          ⟪strongAuxiliaryForget (F z), includeWeakAux v⟫_ℝ =
            weakVariation units (translatedStrongRayFree (A.y t) w z)
              (translatedStrongRayAuxiliary (A.a t) z) (testAux v)) ∧
      (∀ z : StrongTranslatedRayParameter, z.2 ∈ Metric.ball 0 r →
        (F z = 0 ↔ ∀ v, QG.ScalarModel.variation v → weakVariation units
          (translatedStrongRayFree (A.y t) w z) (translatedStrongRayAuxiliary (A.a t) z) v = 0)) := by
  obtain ⟨r,hr,H⟩ := continuationCentre_translatedStrongResidual_uniform A t w hw
  obtain ⟨F,_,hF₀,hpair,hzero⟩ := H 1
  refine ⟨r,hr,F,contDiffOn_infty.mpr ?_,hF₀,hpair,hzero⟩
  intro n
  obtain ⟨G,hG,_,hGpair,_⟩ := H n
  refine hG.congr fun z hz => ?_
  exact strongResidual_eq_of_weakPairing (F z) (G z) fun v hv =>
    (hpair z hz.2 v hv).trans (hGpair z hz.2 v hv).symm

/-- The finite-order form of the smooth translated entrance residual. -/
theorem continuationCentre_translatedStrongResidual
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) (w : Amp) (hw : SmoothEnergy w) (n : ℕ) :
    ∃ r > (0 : ℝ), ∃ F : StrongTranslatedRayParameter → (AuxiliarySlot → ScalarCompletion 6),
      ContDiffOn ℝ n F ((univ : Set Space3) ×ˢ Metric.ball 0 r) ∧ F 0 = 0 ∧
      (∀ z : StrongTranslatedRayParameter, z.2 ∈ Metric.ball 0 r →
        ∀ v : TestAux, compactAux v →
          ⟪strongAuxiliaryForget (F z), includeWeakAux v⟫_ℝ =
            weakVariation units (translatedStrongRayFree (A.y t) w z)
              (translatedStrongRayAuxiliary (A.a t) z) (testAux v)) ∧
      (∀ z : StrongTranslatedRayParameter, z.2 ∈ Metric.ball 0 r →
        (F z = 0 ↔ ∀ v, QG.ScalarModel.variation v → weakVariation units
          (translatedStrongRayFree (A.y t) w z) (translatedStrongRayAuxiliary (A.a t) z) v = 0)) := by
  obtain ⟨r,hr,H⟩ := continuationCentre_translatedStrongResidual_uniform A t w hw
  exact ⟨r,hr,H n⟩

end QG.Scalar.Geometry.Dirichlet
