import QG.Scalar.Geometry.MassVariation.MassRayPhaseSixValueJets
import QG.Scalar.Geometry.MassVariation.MassRayEntranceStrongResidual
import QG.Scalar.Geometry.MassVariation.MassRayEntranceStrongPairing
import QG.Scalar.Geometry.Dirichlet.Descent

/-! The stationary residual on a completed order-six neighborhood of
the physical entrance. Its weak pairing uses the canonical auxiliary
variables and compact tests on the physical comparison set. -/

noncomputable section
open Filter Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal InnerProductSpace BoundedContinuousFunction
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Approximation QG.Canonical.BH.RegularFlow

set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open private phaseSixValueBoundedMap from QG.Scalar.Geometry.MassVariation.MassRayPhaseSixValueJets
open private continuationCentreValue_memLp_six from QG.Scalar.Geometry.MassVariation.MassRayEntranceStrongResidual

@[reducible] private local instance : NormedSpace ℝ WeakAuxiliary :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : AuxiliarySlot => ScalarCompletion 0)
@[reducible] private local instance : InnerProductSpace ℝ WeakAuxiliary :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : AuxiliarySlot => ScalarCompletion 0)

/-- One completed ball has a common positive determinant interval at
every point in space, including for completed inputs with no smooth representative. -/
theorem phaseSixCompletedValue_det_range_family {ι : Type*} {y : ι → Amp} {a : ι → Aux}
    (hA : ∀ t, SpatialJetMemLp ∞ (fun x => (baseDensityValues units (y t) (a t) x).coords))
    {R m : ℝ} (hm : 0 < m)
    (hmargin : ∀ t x, ‖(baseDensityValues units (y t) (a t) x).coords‖ ≤ R ∧
      m ≤ (baseDensityValues units (y t) (a t) x).metric.det) :
    ∃ r > (0 : ℝ), ∃ m' M : ℝ, 0 < m' ∧ m' ≤ M ∧
      ∀ t, ∀ z ∈ Metric.ball (0 : StrongPhaseSixParameter) r, ∀ x,
        let D := (DensityValues.ofCoords (phaseSixCompletedValue (hA t) z x)).metric.det
        m' ≤ D ∧ D ≤ M := by
  let det (v : ValueCoordinates) := (DensityValues.ofCoords v).metric.det
  let K := Metric.closedBall (0 : ValueCoordinates) (R + 1)
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨e,he,hunif⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous valueCoord_det_continuous.continuousOn) (m / 2) (half_pos hm)
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn valueCoord_det_continuous.continuousOn
  let B := phaseSixValueBoundedMap [] (by simp)
  let r := min 1 e / (‖B‖ + 1)
  have hr : 0 < r := div_pos (lt_min zero_lt_one he) (by positivity)
  refine ⟨r,hr,m / 2,max (m / 2) M,half_pos hm,le_max_left _ _,fun t z hz x => ?_⟩
  let V₀ (x : Space3) := (baseDensityValues units (y t) (a t) x).coords
  let V (z : StrongPhaseSixParameter) := phaseSixCompletedValue (hA t) z
  have hdiff (z : StrongPhaseSixParameter) (x : Space3) :
      ‖V z x - V₀ x‖ ≤ ‖B‖ * ‖z‖ := by
    have heq : V z x = V₀ x + B z x := rfl
    rw [heq, add_sub_cancel_left]
    exact (BoundedContinuousFunction.norm_coe_le_norm (B z) x).trans (B.le_opNorm z)
  have h₀ : V₀ x ∈ K := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hmargin t x).1.trans (le_add_of_nonneg_right zero_le_one)
  have hz' : ‖z‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  have hsmall : ‖B‖ * ‖z‖ < min 1 e := by
    calc
      ‖B‖ * ‖z‖ ≤ (‖B‖ + 1) * ‖z‖ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
      _ < min 1 e := by
        rw [mul_comm]
        exact (lt_div_iff₀ (show 0 < ‖B‖ + 1 by positivity)).mp hz'
  have h₁ : V z x ∈ K := by
    rw [Metric.mem_closedBall, dist_zero_right]
    calc
      ‖V z x‖ = ‖V₀ x + (V z x - V₀ x)‖ := by rw [add_sub_cancel]
      _ ≤ R + 1 := (norm_add_le _ _).trans (add_le_add (hmargin t x).1
        ((hdiff z x).trans (hsmall.le.trans (min_le_left _ _))))
  have hnear := hunif (V z x) h₁ (V₀ x) h₀ (by
    rw [dist_eq_norm]
    exact (hdiff z x).trans_lt (hsmall.trans_le (min_le_right _ _)))
  change m / 2 ≤ det (V z x) ∧ det (V z x) ≤ max (m / 2) M
  have hfloor : m ≤ det (V₀ x) := (hmargin t x).2
  change dist (det (V z x)) (det (V₀ x)) < m / 2 at hnear
  rw [Real.dist_eq] at hnear
  have hupper : |det (V z x)| ≤ M := by simpa only [det, Real.norm_eq_abs] using hM _ h₁
  exact ⟨by linarith [(abs_lt.mp hnear).1], (le_abs_self _).trans (hupper.trans (le_max_right _ _))⟩

/-- One completed ball has a common positive determinant interval at
every point in space, including for completed inputs with no smooth representative. -/
theorem phaseSixCompletedValue_det_range {y : Amp} {a : Aux}
    (hA : SpatialJetMemLp ∞ (fun x => (baseDensityValues units y a x).coords))
    {R m : ℝ} (hm : 0 < m)
    (hmargin : ∀ x, ‖(baseDensityValues units y a x).coords‖ ≤ R ∧
      m ≤ (baseDensityValues units y a x).metric.det) :
    ∃ r > (0 : ℝ), ∃ m' M : ℝ, 0 < m' ∧ m' ≤ M ∧
      ∀ z ∈ Metric.ball (0 : StrongPhaseSixParameter) r, ∀ x,
        let D := (DensityValues.ofCoords (phaseSixCompletedValue hA z x)).metric.det
        m' ≤ D ∧ D ≤ M := by
  obtain ⟨r,hr,m',M,hm',hM,hdet⟩ := phaseSixCompletedValue_det_range_family
    (ι := Unit) (fun _ => hA) hm (fun _ => hmargin)
  exact ⟨r,hr,m',M,hm',hM,hdet ()⟩

private theorem nativeAuxiliaryIncrement_zero_phaseSix : nativeAuxiliaryIncrement 0 = 0 := by
  simp [nativeAuxiliaryIncrement]
  rfl

private theorem phaseSixAuxiliary_zero (a : Aux) : phaseSixAuxiliary a 0 = a := by
  rw [phaseSixAuxiliary, Prod.snd_zero, nativeAuxiliaryIncrement_zero_phaseSix, add_zero]

private theorem phaseSixSchwartzAuxiliary_zero : PhaseSixSchwartzAuxiliary 0 :=
  ⟨fun _ => 0, fun _ => by rw [map_zero]; rfl⟩

private theorem weakVariation_phaseSix_congr {Y W : Amp} (hY : SmoothEnergy Y) (hW : SmoothEnergy W)
    (he : coordinates 6 Y = coordinates 6 W) (a v : Aux) :
    weakVariation units Y a v = weakVariation units W a v := by
  have hae := SmallBranch.ae_eq_of_coordinates_eq (hY 6) (hW 6) he
  simp only [weakVariation, baseDensityValues, baseDensityRates, data_congr hae]

/-- Exact agreement of a strong residual with the physical weak pairing on a ball. -/
abbrev PhaseSixResidualOn (y : Amp) (a : Aux) (n : ℕ) (r : ℝ)
    (F : StrongPhaseSixParameter → AuxiliarySlot → ScalarCompletion 6) : Prop :=
  ContDiffOn ℝ n F (Metric.ball 0 r) ∧ F 0 = 0 ∧
  (∀ z ∈ Metric.ball (0 : StrongPhaseSixParameter) r,
    ∀ Y : Amp, SmoothEnergy Y → coordinates 6 y + z.1 = coordinates 6 Y →
    ∀ v : TestAux, compactAux v →
      ⟪strongAuxiliaryForget (F z), includeWeakAux v⟫_ℝ =
        weakVariation units Y (phaseSixAuxiliary a z) (testAux v)) ∧
  (∀ z ∈ Metric.ball (0 : StrongPhaseSixParameter) r,
    ∀ Y : Amp, SmoothEnergy Y → coordinates 6 y + z.1 = coordinates 6 Y →
    (F z = 0 ↔ ∀ v, QG.ScalarModel.variation v →
      weakVariation units Y (phaseSixAuxiliary a z) v = 0))

/-- The selected radial entrance has an order-six stationary residual
on a ball of independent completed free and auxiliary increments. Each
smooth representative of a completed free input gives the canonical weak
pairing on the full auxiliary fiber. -/
theorem continuationCentre_phaseSixStrongResidual_of_det_range
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) (n : ℕ)
    {r m' M : ℝ} (hr : 0 < r) (hm' : 0 < m') (hM : m' ≤ M)
    (hdet : ∀ z ∈ Metric.ball (0 : StrongPhaseSixParameter) r, ∀ x,
      let D := (DensityValues.ofCoords
        (phaseSixCompletedValue (continuation_centre_value_spatialJetMemLp A t) z x)).metric.det
      m' ≤ D ∧ D ≤ M) :
    ∃ F : StrongPhaseSixParameter → (AuxiliarySlot → ScalarCompletion 6),
      PhaseSixResidualOn (A.y t) (A.a t) n r F := by
  classical
  obtain ⟨_,hy,_,_,_,hstat,_⟩ := A.lift t
  have hA := continuation_centre_value_spatialJetMemLp A t
  let U := Metric.ball (0 : StrongPhaseSixParameter) r
  let Realizable (z : StrongPhaseSixParameter) :=
    ∃ Y : Amp, SmoothEnergy Y ∧ coordinates 6 (A.y t) + z.1 = coordinates 6 Y
  let S := {z ∈ U | PhaseSixSchwartzAuxiliary z ∧ Realizable z}
  let Y (z : StrongPhaseSixParameter) :=
    if z = 0 then A.y t else if h : Realizable z then h.choose else A.y t
  have hY (z : StrongPhaseSixParameter) (hz : z ∈ S) :
      SmoothEnergy (Y z) ∧ coordinates 6 (A.y t) + z.1 = coordinates 6 (Y z) := by
    by_cases h : z = 0
    · subst z
      simpa only [Y, ite_eq_left rfl, Prod.fst_zero, add_zero] using
        (show SmoothEnergy (A.y t) ∧ coordinates 6 (A.y t) = coordinates 6 (A.y t) from ⟨hy,rfl⟩)
    · have hz' : Realizable z := hz.2.2
      simpa only [Y, ite_eq_right h, dite_eq_left hz'] using hz'.choose_spec
  have hb (z : StrongPhaseSixParameter) (hz : z ∈ S) : PhaseSixSchwartzAuxiliary z := hz.2.1
  have hphysdet (z : StrongPhaseSixParameter) (hz : z ∈ S) (x : Space3) :
      m' ≤ (baseDensityValues units (Y z) (phaseSixAuxiliary (A.a t) z) x).metric.det ∧
        (baseDensityValues units (Y z) (phaseSixAuxiliary (A.a t) z) x).metric.det ≤ M := by
    have h := hdet z hz.1 x
    dsimp only at h
    rw [phaseSixCompletedValue_eq hy (hY z hz).1 hA (hY z hz).2 x] at h
    exact h
  have hs (q : AuxiliarySlot) (k : ℕ) : ContDiff ℝ k (auxiliarySlot (A.a t) q) :=
    (hstat.regular _ (auxiliarySlot_mem (A.a t) q)).1 k
  have hg (q : AuxiliarySlot) (i : Axis) : SpatialJetMemLp 2 (partialD (auxiliarySlot (A.a t) q) i) := by
    refine ⟨fun k => partialD_smooth (hs q (k+1)) i, fun l => ?_⟩
    simpa only [spatialDifferentialWord_real, spatialDerivative, List.foldr_append, List.foldr_cons,
      List.foldr_nil] using
      continuation_centre_auxiliary_spatialDerivative_memLp_two A t q (l ++ [i]) (by simp)
  obtain ⟨hV,hTop,h₆⟩ := phaseSixValue_jets hy (A.a t) hA (continuationCentreValue_memLp_six A t)
    (U := U) (fun z hz => (hY z hz).1) (fun z hz => (hY z hz).2) hb n
  obtain ⟨hRates,hRateMem⟩ := phaseSixRate_jets (A.y t) (A.a t) (U := U)
    (fun z hz => (hY z hz).1) (fun z hz => (hY z hz).2) hg hs hb n
  obtain ⟨F,hF,hpair,hzero⟩ := canonicalStrongResidual_of_value_coordinates
    units Y (phaseSixAuxiliary (A.a t)) hm' hM hphysdet hV hTop h₆ hRates
    (fun z hz i => (hRateMem z hz i).1) (fun z hz i => (hRateMem z hz i).2)
  have hz₀ : (0 : StrongPhaseSixParameter) ∈ S :=
    ⟨Metric.mem_ball_self hr, phaseSixSchwartzAuxiliary_zero, A.y t, hy, by rw [Prod.fst_zero, add_zero]⟩
  have hF₀ : F 0 = 0 := hzero 0 hz₀
    (by simpa only [Y, ite_eq_left rfl, phaseSixAuxiliary_zero] using hstat) (hY 0 hz₀).1
  have pair_all (z : StrongPhaseSixParameter) (hz : z ∈ U) (W : Amp) (hW : SmoothEnergy W)
      (he : coordinates 6 (A.y t) + z.1 = coordinates 6 W) (v : TestAux) (hv : compactAux v) :
      ⟪strongAuxiliaryForget (F z), includeWeakAux v⟫_ℝ =
        weakVariation units W (phaseSixAuxiliary (A.a t) z) (testAux v) := by
    let σ (p : StrongRayParameter) : StrongPhaseSixParameter := (z.1,p.2)
    let D := σ ⁻¹' U
    have hcσ : Continuous σ := continuous_const.prodMk continuous_snd
    have hD : IsOpen D := Metric.isOpen_ball.preimage hcσ
    have hdet' (p : StrongRayParameter) (hp : p ∈ D) (x : Space3) :
        m' ≤ (baseDensityValues units (W + p.1 • (0 : Amp))
          (strongRayAuxiliary (A.a t) p) x).metric.det ∧
        (baseDensityValues units (W + p.1 • (0 : Amp))
          (strongRayAuxiliary (A.a t) p) x).metric.det ≤ M := by
      have h := hdet (σ p) hp x
      dsimp only at h
      rw [phaseSixCompletedValue_eq hy hW hA (show coordinates 6 (A.y t) + (σ p).1 =
        coordinates 6 W from he) x] at h
      rw [smul_zero, add_zero]
      exact h
    have hWc : Continuous (fun x => (baseDensityValues units W (A.a t) x).coords) := by
      have h := (phaseSixCompletedValue hA (z.1,0)).continuous
      refine h.congr fun x => ?_
      rw [phaseSixCompletedValue_eq hy hW hA (z := (z.1,0)) he x,
        phaseSixAuxiliary, nativeAuxiliaryIncrement_zero_phaseSix, add_zero]
    have hc := weakVariation_continuousOn_strongRay hW x_zero (A.a t)
      (fun q => hs q 2) hWc hm' hM hdet' v hv
    have hPair := strongResidual_pairing_extend hD (F ∘ σ)
      (hF.continuousOn.comp hcσ.continuousOn (fun _ hp => hp)) _ hc v
      (fun p hp hpS => by
        have hs' : σ p ∈ S := ⟨hp,hpS,W,hW,he⟩
        have hh := (hpair (σ p) hs' v hv).trans
          (weakVariation_phaseSix_congr (hY (σ p) hs').1 hW ((hY (σ p) hs').2.symm.trans he) _ _)
        simpa only [Function.comp_apply, smul_zero, add_zero, phaseSixAuxiliary,
          strongRayAuxiliary, σ, Prod.snd] using hh)
      (0,z.2) (show (0,z.2) ∈ D from hz)
    simpa only [Function.comp_apply, Prod.fst, Prod.snd, zero_smul, add_zero,
      phaseSixAuxiliary, strongRayAuxiliary, σ, Prod.mk.eta] using hPair
  exact ⟨F,hF,hF₀,pair_all, fun z hz W hW he =>
    strongResidual_zero_iff_weakVariation (F z) (pair_all z hz W hW he)⟩

/-- The selected radial entrance has an order-six stationary residual
on a ball of independent completed free and auxiliary increments. Each
smooth representative of a completed free input gives the canonical weak
pairing on the full auxiliary fiber. -/
theorem continuationCentre_phaseSixStrongResidual
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) (n : ℕ) :
    ∃ r > (0 : ℝ), ∃ F : StrongPhaseSixParameter → (AuxiliarySlot → ScalarCompletion 6),
      PhaseSixResidualOn (A.y t) (A.a t) n r F := by
  obtain ⟨R,m,hm,hmargin⟩ := continuation_centre_value_margin A t
  obtain ⟨r,hr,m',M,hm',hM,hdet⟩ := phaseSixCompletedValue_det_range
    (continuation_centre_value_spatialJetMemLp A t) hm hmargin
  exact ⟨r,hr,continuationCentre_phaseSixStrongResidual_of_det_range A t n hr hm' hM hdet⟩

end QG.Scalar.Geometry.Dirichlet
