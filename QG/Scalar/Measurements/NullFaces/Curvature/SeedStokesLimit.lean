import QG.Scalar.Measurements.NullFaces.Charts.FaceIntegratedCurrent
import QG.Scalar.Measurements.NullFaces.Charts.FaceIntegratedCap
import QG.Scalar.Measurements.NullFaces.Curvature.SeedStokesSupport
import QG.Scalar.Measurements.NullFaces.Curvature.SeedStokesGraph

/-! Punctured Stokes and the vanishing cap for the original two-source current. -/

noncomputable section

open Filter MeasureTheory Metric Set QG.ScalarModel QG.Scalar.Fields
open QG.ScalarModel.Null (Completion Seed Param)
open QG.Canonical.Null (completeIn)
open QG.Geometry (UnitSphere surfaceFlux)
open QG.Scalar.Measurements.Stations (StationConeControl stationConeWait)
open scoped ContDiff Interval Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 2100000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- Stokes on the original physical upper graph, with the signed integrated spatial current in
the cap. The annular flux converges to minus the full equatorial Legendre pairing. -/
theorem SeedDiamondRawInputs.signedGreen_puncturedStokes_right
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    StationConeControl D →
    ∀ {J₁ J₂ R₁ R₂ A₁ A₂ : Source}, completeIn D J₂ →
      Green c D.g D.field D.slab J₁ R₁ true → Green c D.g D.field D.slab J₁ A₁ false →
      Green c D.g D.field D.slab J₂ R₂ true → Green c D.g D.field D.slab J₂ A₂ false →
      ∃ (V : Set ℝ) (T : ℝ → ℝ), IsOpen V ∧ Icc 0 b ⊆ V ∧ ContDiffOn ℝ ∞ T V ∧
        MapsTo T V D.slab ∧ T 0 = D.future ∧ T b = 0 ∧
        (∀ r ∈ Icc 0 b, T r ∈ Icc 0 D.future ∧ ∃ s ∈ Icc 0 D.rim, D.q (0,s) = (T r,r)) ∧
        (∀ s ∈ Icc 0 D.rim, (D.q (0,s)).2 ∈ Icc 0 b ∧ T (D.q (0,s)).2 = (D.q (0,s)).1) ∧
        let j := einsteinScalarLagrangeCurrent c D.g D.field (A₁-R₁) (A₂-R₂)
        let Ω := fullCanonicalForm (fun y => boundaryLegendreDirection c D.g D.field (A₁-R₁) (0,y))
          (fun y => boundaryLegendreDirection c D.g D.field (A₂-R₂) (0,y))
        let f : Function3 := fun y => T ‖y‖
        let timeFlux := ∫ y, j 0 (0,y)
        let graph (δ : ℝ) := ∫ y in ball (0 : Space3) b \ ball 0 δ,
          j 0 (f y,y) - ∑ i : Axis, partialD f i y * j i.succ (f y,y)
        let cap (δ : ℝ) := (∫ y in ball (0 : Space3) δ, j 0 (0,y)) -
          surfaceFlux (fun i y => ∫ t in (0 : ℝ)..f y, j i.succ (t,y)) δ
        Ω = -timeFlux ∧
        (∀ δ ∈ Ioc 0 b, timeFlux = graph δ + cap δ) ∧
        Tendsto cap (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        Tendsto graph (𝓝[>] (0 : ℝ)) (𝓝 timeFlux) := by
  intro D hCone J₁ J₂ R₁ R₂ A₁ A₂ hJ₂ hR₁ hA₁ hR₂ hA₂
  obtain ⟨V,T,hV,hB,hT,hTime,hTip,hRim,hGraph,hReverse⟩ := P.stokes_upperGraph hχ hz
  refine ⟨V,T,hV,hB,hT,hTime,hTip,hRim,hGraph,hReverse,?_⟩
  intro j Ω f timeFlux graph cap
  let O := {y : Space3 | y ≠ 0} ∩ (fun y : Space3 => ‖y‖) ⁻¹' V
  have hO : IsOpen O := isOpen_ne.inter (hV.preimage continuous_norm)
  have hf : ContDiffOn ℝ 1 f O := by
    intro y hy
    exact (((hT.contDiffAt (hV.mem_nhds hy.2)).comp y (contDiffAt_norm ℝ hy.1)).of_le
      (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffWithinAt
  have hfJ : MapsTo f O D.slab := fun _ hy => hTime hy.2
  have h0 : (0 : ℝ) ∈ D.slab := (stationConeWait D).time_mem
  have hField : ∀ i, ContDiffOn ℝ ∞ (j i) (Prod.fst ⁻¹' D.slab) :=
    (seedStokes_current_closed D hR₁ hA₁ hR₂ hA₂).1
  have hDiv : ∀ p : Four, p.1 ∈ D.slab → (∑ i, d4 (j i) i p) = 0 :=
    (seedStokes_current_closed D hR₁ hA₁ hR₂ hA₂).2
  have hSmooth (i : Index) : ContDiffOn ℝ 1 (j i) (D.slab ×ˢ (univ : Set Space3)) :=
    ((hField i).mono fun _ hp => hp.1).of_le (by simp)
  have hZero := P.signedGreen_equator_zero_germ hχ hz hCone hJ₂ hR₂ hA₂
  have hOutside (y : Space3) (hy : y ∉ ball (0 : Space3) b) (i : Index) : j i (0,y) = 0 :=
    einsteinScalarLagrangeCurrent_zero_of_germ (Or.inr (hZero y hy)) i
  have hTimeEq : (∫ y in ball (0 : Space3) b, j 0 (0,y)) = timeFlux :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => hOutside y hy 0
  have hΩ : Ω = -timeFlux := seedStokes_equator_current D hR₁ hA₁ hR₂ hA₂
    (isCompact_closedBall (0 : Space3) b) (fun y hy => hZero y (fun h => hy (ball_subset_closedBall h)))
  have hSphere (r : ℝ) (hr : 0 ≤ r) (n : UnitSphere) : ‖r • n.val‖ = r := by
    rw [norm_smul,Real.norm_of_nonneg hr,mem_sphere_zero_iff_norm.mp n.property,mul_one]
  have hRim₀ (n : UnitSphere) (i : Axis) (t : ℝ) (ht : t ∈ uIcc 0 (f (b • n.val))) :
      j i.succ (t,b • n.val) = 0 := by
    have hn := hSphere b P.radius_pos.le n
    have hDate : f (b • n.val) = 0 := by change T ‖b • n.val‖ = 0; rw [hn,hRim]
    rw [hDate,uIcc_self,mem_singleton_iff] at ht
    subst t
    exact hOutside _ (by simp only [mem_ball,dist_zero_right,hn,lt_irrefl,not_false_eq_true]) _
  have hStokes (δ : ℝ) (hδ : δ ∈ Ioc 0 b) : timeFlux = graph δ + cap δ := by
    have hBand : closedBall (0 : Space3) b \ ball 0 δ ⊆ O := by
      intro y hy
      have hy₀ : y ≠ 0 := fun h => hy.2 (h.symm ▸ mem_ball_self hδ.1)
      exact ⟨hy₀,hB ⟨norm_nonneg _,mem_closedBall_zero_iff.mp hy.1⟩⟩
    have h := faceWard_puncturedStokes_of_graph D.regular.1 hCone.interval j hSmooth h0 hO hf hfJ
      hδ.1 hδ.2 hBand
      (fun y hy t ht => hDiv (t,y) (hCone.interval.uIcc_subset h0
        (hfJ (hBand ⟨ball_subset_closedBall hy.1,hy.2⟩)) ht)) hRim₀
    exact hTimeEq.symm.trans h
  have hSmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioc 0 b := by
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
      (nhdsWithin_le_nhds (Iio_mem_nhds P.radius_pos) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Iio b)]
      with δ hδ hb
    exact ⟨hδ,hb.le⟩
  have hCont (i : Index) : ContinuousOn (j i) (Icc 0 D.future ×ˢ closedBall (0 : Space3) b) := by
    refine (hField i).continuousOn.mono fun _ hp => P.tips_subset ?_
    exact ⟨(neg_nonpos.mpr P.future_mem.1.le).trans hp.1.1,hp.1.2⟩
  have hCap : Tendsto cap (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    faceWard_integratedCap_tendsto j P.radius_pos ⟨le_rfl,P.future_mem.1.le⟩ hCont f
      (hSmall.mono fun δ hδ n => by
        change T ‖δ • n.val‖ ∈ Icc 0 D.future
        rw [hSphere δ hδ.1.le n]
        exact (hGraph δ (Ioc_subset_Icc_self hδ)).1)
  have hLimit : Tendsto (fun δ : ℝ => timeFlux - cap δ) (𝓝[>] (0 : ℝ)) (𝓝 timeFlux) := by
    simpa only [sub_zero] using ((tendsto_const_nhds (x := timeFlux)).sub hCap)
  refine ⟨hΩ,hStokes,hCap,hLimit.congr' ?_⟩
  filter_upwards [hSmall] with δ hδ
  linarith only [hStokes δ hδ]

/-- Two compact sources on the same graph. -/
theorem SeedDiamondRawInputs.signedGreen_puncturedStokes
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    StationConeControl D →
    ∀ {J₁ J₂ R₁ R₂ A₁ A₂ : Source}, completeIn D J₁ → completeIn D J₂ →
      Green c D.g D.field D.slab J₁ R₁ true → Green c D.g D.field D.slab J₁ A₁ false →
      Green c D.g D.field D.slab J₂ R₂ true → Green c D.g D.field D.slab J₂ A₂ false →
      ∃ (V : Set ℝ) (T : ℝ → ℝ), IsOpen V ∧ Icc 0 b ⊆ V ∧ ContDiffOn ℝ ∞ T V ∧
        MapsTo T V D.slab ∧ T 0 = D.future ∧ T b = 0 ∧
        (∀ r ∈ Icc 0 b, T r ∈ Icc 0 D.future ∧ ∃ s ∈ Icc 0 D.rim, D.q (0,s) = (T r,r)) ∧
        (∀ s ∈ Icc 0 D.rim, (D.q (0,s)).2 ∈ Icc 0 b ∧ T (D.q (0,s)).2 = (D.q (0,s)).1) ∧
        let j := einsteinScalarLagrangeCurrent c D.g D.field (A₁-R₁) (A₂-R₂)
        let Ω := fullCanonicalForm (fun y => boundaryLegendreDirection c D.g D.field (A₁-R₁) (0,y))
          (fun y => boundaryLegendreDirection c D.g D.field (A₂-R₂) (0,y))
        let f : Function3 := fun y => T ‖y‖
        let timeFlux := ∫ y, j 0 (0,y)
        let graph (δ : ℝ) := ∫ y in ball (0 : Space3) b \ ball 0 δ,
          j 0 (f y,y) - ∑ i : Axis, partialD f i y * j i.succ (f y,y)
        let cap (δ : ℝ) := (∫ y in ball (0 : Space3) δ, j 0 (0,y)) -
          surfaceFlux (fun i y => ∫ t in (0 : ℝ)..f y, j i.succ (t,y)) δ
        Ω = -timeFlux ∧
        (∀ δ ∈ Ioc 0 b, timeFlux = graph δ + cap δ) ∧
        Tendsto cap (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        Tendsto graph (𝓝[>] (0 : ℝ)) (𝓝 timeFlux) := by
  intro D hCone J₁ J₂ R₁ R₂ A₁ A₂ _ hJ₂
  exact P.signedGreen_puncturedStokes_right hχ hz hCone (J₁ := J₁) hJ₂

end QG.Scalar.Laboratory
