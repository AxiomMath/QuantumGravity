import QG.Scalar.Fields.Reconstruction.SourcedStationary
import QG.Scalar.Fields.Reconstruction.SourcedInverse
import QG.Scalar.Fields.Reconstruction.MetricSourceCoordinates
import QG.Scalar.Fields.Reconstruction.AuxiliaryStress

/-! The physical stationary lift for compact smooth spacetime sources. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields
open ScalarModel Canonical Canonical.BH.RegularFlow
open QG.Geometry QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000

/-- The strong working radius and inverse constant are fixed before the
source and time slice. The lift reduces to the given unsourced branch. -/
structure PhysicalSourcedLift {c : Constants} (B : StationaryEnergy c) (U : ℝ) where
  radius : ℝ
  positive : 0 < radius
  bound : ℝ
  bound_positive : 0 < bound
  lift : Phase × MetricSourceCoordinates → Auxiliary 2
  energy : Phase × MetricSourceCoordinates → ℝ
  lift_analytic : AnalyticOnNhd ℝ lift (Metric.ball 0 radius)
  energy_analytic : AnalyticOnNhd ℝ energy (Metric.ball 0 radius)
  unsourced : ∀ y, SmoothEnergy y → xNorm 2 y < radius →
    lift (coordinates 2 y,0) = B.w (coordinates 2 y)
  sourced : ∀ (m : Metric4) (hm : MetricSource m), ∃ α > 0,
    ∀ (t a : ℝ), |a| < α →
      ‖a • strongMetricSource hm t‖ < radius / 2 ∧
      ∀ y, SmoothEnergy y → xNorm 2 y < radius / 2 →
        let z := (coordinates 2 y,a • strongMetricSource hm t)
        let v := realizeAux (lift z)
        let s := fun r => a • m (t,r)
        Energy.Stationary c y s v ∧ SmallBranch.smallAux U v ∧
          InverseBound (Energy.action c y s) v bound ∧ energy z = Energy.action c y s v

/-- All strong and physical bounds for the compact source path hold on one
source-independent ball of the canonical data. -/
theorem physicalSourcedLift {c : Constants} (B : StationaryEnergy c) {U : ℝ} (hU : 0 < U) :
    Nonempty (PhysicalSourcedLift B U) := by
  obtain ⟨F,R,hF,⟨G⟩⟩ := physicalSourcedGraph B
  obtain ⟨A⟩ := physicalSourcedAction c
  obtain ⟨m,hm,hmarg⟩ := realizeAux_sourced_margins c
  obtain ⟨g,hg,hreg⟩ := realizeAux_regularPoint c
  obtain ⟨d,hd,C,hC,hinv⟩ := canonicalSourcedInverseBound_near_vacuum c
  let δ := min A.radius (min m (min g d))
  have hδ : 0 < δ := lt_min A.positive (lt_min hm (lt_min hg hd))
  have hδA : δ ≤ A.radius := min_le_left _ _
  have hδm : δ ≤ m := (min_le_right _ _).trans (min_le_left _ _)
  have hδg : δ ≤ g := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδd : δ ≤ d := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let N := (Fintype.card SmallBranch.AuxCoordinate : ℝ) + 1
  have hN : 0 < N := by dsimp [N]; positivity
  let T := min U (δ/2)
  have hT : 0 < T := lt_min hU (half_pos hδ)
  let τ := min (δ/2) (T/N)
  have hτ : 0 < τ := lt_min (half_pos hδ) (div_pos hT hN)
  have hwnear : ∀ᶠ z in 𝓝 (0 : Phase × MetricSourceCoordinates), ‖G.w z‖ < τ :=
    (G.analytic 0 (Metric.mem_ball_self G.positive)).continuousAt.norm.tendsto.eventually_lt_const
      (by simpa only [G.zero, norm_zero] using hτ)
  obtain ⟨b,hb,hball⟩ := Metric.eventually_nhds_iff.mp hwnear
  let ρ := min G.radius (min b (δ / 2))
  have hρ : 0 < ρ := lt_min G.positive (lt_min hb (half_pos hδ))
  have hρG : ρ ≤ G.radius := min_le_left _ _
  have hρb : ρ ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have hρδ : ρ ≤ δ/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hw (z : Phase × MetricSourceCoordinates) (hz : ‖z‖ < ρ) : ‖G.w z‖ < τ :=
    hball (by rw [dist_zero_right]; exact hz.trans_le hρb)
  have hGa : AnalyticOnNhd ℝ G.w (Metric.ball 0 ρ) :=
    G.analytic.mono (Metric.ball_subset_ball hρG)
  let E (z : Phase × MetricSourceCoordinates) := A.A ((z.1,G.w z),z.2)
  have hEa : AnalyticOnNhd ℝ E (Metric.ball 0 ρ) := by
    intro z hz
    have hzn : ‖z‖ < ρ := by simpa only [Metric.mem_ball,dist_zero_right] using hz
    have hcoord : (((z.1,G.w z),z.2) : StrongMetricInput) ∈ Metric.ball 0 A.radius := by
      rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,Prod.norm_def]
      have hρA := hρδ.trans ((half_le_self hδ.le).trans hδA)
      exact max_lt (max_lt (((norm_fst_le z).trans_lt hzn).trans_le hρA)
        ((hw z hzn).trans_le ((min_le_left _ _).trans ((half_le_self hδ.le).trans hδA))))
        (((norm_snd_le z).trans_lt hzn).trans_le hρA)
    have hg : AnalyticAt ℝ (fun z : Phase × MetricSourceCoordinates =>
        ((z.1,G.w z),z.2) : (Phase × MetricSourceCoordinates) → StrongMetricInput) z :=
      (analyticAt_fst.prod (hGa z hz)).prod analyticAt_snd
    exact (A.analytic _ hcoord).comp_of_eq hg rfl
  refine ⟨⟨ρ,hρ,C,hC,G.w,E,hGa,hEa,fun y hy hs => G.unsourced y hy (hs.trans_le hρG),?_⟩⟩
  intro M hM
  obtain ⟨η,hη,hI⟩ := hinv M hM
  obtain ⟨K,hK,hbounded⟩ := strongMetricSource_norm_bounded hM
  let α := min η ((ρ/2)/K)
  have hα : 0 < α := lt_min hη (div_pos (half_pos hρ) hK)
  refine ⟨α,hα,fun t a ha => ?_⟩
  let s := a • strongMetricSource hM t
  have hsn : ‖s‖ < ρ / 2 := by
    rw [show s = a • strongMetricSource hM t from rfl,norm_smul,Real.norm_eq_abs]
    exact ((mul_le_mul_of_nonneg_left (hbounded t) (abs_nonneg a)).trans_lt
      ((lt_div_iff₀ hK).mp (ha.trans_le (min_le_right _ _))))
  refine ⟨hsn,fun y hy hyN => ?_⟩
  let z := (coordinates 2 y,s)
  let p := G.w z
  have hdata : xNorm 2 y + ‖s‖ < ρ := by linarith only [hyN,hsn]
  have hz : ‖z‖ < ρ := by
    refine (max_le ?_ ?_).trans_lt hdata
    · exact (coordinates_norm_le_xNorm (hy 2)).trans (le_add_of_nonneg_right (norm_nonneg _))
    · exact le_add_of_nonneg_left (xNorm_nonneg _ _)
  have hp : ‖p‖ < τ := hw z hz
  have htotal : xNorm 2 y + ‖s‖ + ‖p‖ < δ := by
    linarith only [hdata.trans_le hρδ,hp.trans_le (min_le_left _ _)]
  have hbase : xNorm 2 y + ‖p‖ < δ := by linarith only [htotal,norm_nonneg s]
  have hgraph := hdata.trans_le hρG
  have hs (x : Space3) : metricSourceValue s x = a • M (t,x) := by
    rw [show s = a • strongMetricSource hM t from rfl,metricSourceValue_smul,strongMetricSource_value]
  have hregP : ∀ f ∈ auxFields (realizeAux p), ∀ n : ℕ, ContDiff ℝ n f := by
    apply G.smooth_realizeAux hy hgraph
    intro n
    have h := (strongMetricSource_translated_smooth hM).comp
      ((contDiff_const (c := t)).prodMk (contDiff_id : ContDiff ℝ ∞ (id : Space3 → Space3)))
    simpa only [Function.comp_def,id_eq,s,metricSourceShift_smul] using
      ((h.const_smul a).of_le (show (n : ℕ∞ω) ≤ ∞ by simp))
  have hr := hreg y p hy (hbase.trans_le hδg) hregP
  obtain ⟨hc,hcomp,hsym⟩ := metricSource_slice hM t
  have hmargins (x : Space3) := (hmarg y p s hy (htotal.trans_le hδm)
    (fun r => by rw [hs]; exact (hsym r).smul a) x).2.2
  have hStat := stationary_of_sourced_root A hF hy (htotal.trans_le hδA)
    (G.inRepresentation y s hy hgraph) hregP hr hmargins
    (by rw [funext hs]; exact hc.const_smul a)
    (by rw [funext hs]; exact hcomp.smul_left (f := fun _ : Space3 => a))
    (G.root y s hy hgraph)
  rw [funext hs] at hStat
  have haux : SmallBranch.smallAux T (realizeAux p) := by
    apply smallAux_realizeAux hregP
    have hpn := (lt_div_iff₀ hN).mp (hp.trans_le (min_le_right _ _))
    have hcard : (Fintype.card SmallBranch.AuxCoordinate : ℝ) ≤ N :=
      le_add_of_nonneg_right zero_le_one
    exact (mul_le_mul_of_nonneg_right hcard (norm_nonneg p)).trans_lt
      (by simpa only [mul_comm] using hpn)
  have hsize : xNorm 2 y + SmallBranch.auxNorm (realizeAux p) ≤ d := by
    have hα₀ := haux.2.trans_le (min_le_right _ _)
    have hy₀ : xNorm 2 y < δ / 2 := hyN.trans_le
      ((half_le_self hρ.le).trans hρδ)
    linarith only [hy₀,hα₀,hδd]
  refine ⟨hStat,⟨haux.1,haux.2.trans_le (min_le_left _ _)⟩,
    hI t a y _ T hy hStat haux hsize (ha.le.trans (min_le_left _ _)),?_⟩
  exact (A.exactAction y s p hy (htotal.trans_le hδA) hregP).trans
    (congrArg (fun f => Energy.action c y f (realizeAux p)) (funext hs))

end QG.Scalar.Fields
