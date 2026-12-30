import QG.Scalar.Fields.Reconstruction.SourcedLift
import QG.Scalar.Fields.Reconstruction.ReadingFields
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! A single nonvacuum stationary source supplier at every finite rank. -/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields
open ScalarModel Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c}

/-- The physical source graph supplies every rank on the same working
ball. The coefficient cutoff is identically one on the full closed rank
ball where the stationary identities are used. -/
theorem PhysicalSourcedLift.localStationarySource {B : StationaryEnergy c}
    {e : Canonical.Background x} (P : PhysicalSourcedLift B e.stationaryBranch.auxRadius)
    (hr : e.radius ≤ B.radius) (hl : e.lift = B.lift)
    {b : ℕ → Amp} (hb : XBasis b) {m : Metric4} (hm : MetricSource m)
    {R : ℝ} (hR : 0 < R) (hRe : R < e.radius) (hRP : R < P.radius / 2) :
    ∃ α > 0, ∀ n, Nonempty (LocalStationarySource B e b m R α P.bound n) := by
  obtain ⟨α,hα,hPhysical⟩ := P.sourced m hm
  refine ⟨α,hα,fun n => ?_⟩
  let r := min e.radius (P.radius / 2)
  have hRr : R < r := lt_min hRe hRP
  let T := (R+r)/2
  have hRT : R < T := by dsimp [T]; linarith
  have hTr : T < r := by dsimp [T]; linarith
  have hT : 0 < T := hR.trans hRT
  let Q (u : Fin n → ℝ) := ∑ j, (u j)^2
  have hQ : ContDiff ℝ ∞ Q := ContDiff.sum fun j _ => (contDiff_apply ℝ ℝ j).pow 2
  have hQpos (u : Fin n → ℝ) : 0 ≤ Q u := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hQeq (u : Fin n → ℝ) : Q u = (xNorm 2 (combination b u))^2 :=
    (combination_xNorm_two_sq hb u).symm
  let χ : ContDiffBump (0 : ℝ) :=
    ⟨R^2,T^2,by positivity,(sq_lt_sq₀ hR.le hT.le).2 hRT⟩
  let Z (q : (ℝ × ℝ) × (Fin n → ℝ)) : Phase × MetricSourceCoordinates :=
    (readingPhase b n q.2,q.1.1 • strongMetricSource hm q.1.2)
  have hZ : ContDiff ℝ ∞ Z :=
    ((readingPhase b n).contDiff.comp contDiff_snd).prodMk
      (contDiff_fst.fst.smul ((strongMetricSource_smooth hm).comp contDiff_fst.snd))
  let S (a t : ℝ) (u : Fin n → ℝ) :=
    χ (Q u) * (P.energy (Z ((a,t),u)) - B.e (readingPhase b n u))
  have hPhase (u : Fin n → ℝ) : ‖readingPhase b n u‖ ≤ xNorm 2 (combination b u) := by
    rw [readingPhase_eq hb]
    exact coordinates_norm_le_xNorm (combination_smoothEnergy hb u 2)
  have hZmem (q : (ℝ × ℝ) × (Fin n → ℝ)) (ha : |q.1.1| < α)
      (hu : xNorm 2 (combination b q.2) < P.radius/2) : Z q ∈ Metric.ball 0 P.radius := by
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def]
    have hp : P.radius/2 ≤ P.radius := half_le_self P.positive.le
    exact (max_lt ((hPhase _).trans_lt hu) (hPhysical q.1.2 q.1.1 ha).1).trans_le hp
  refine ⟨⟨S,?_,?_⟩⟩
  · intro q hq
    have ha : |q.1.1| < α := abs_lt.mpr hq.1.1
    by_cases hqu : Q q.2 < r^2
    · have hu : xNorm 2 (combination b q.2) < r := by
        rw [hQeq] at hqu
        exact (sq_lt_sq₀ (xNorm_nonneg _ _) (hR.trans hRr).le).1 hqu
      have hB : readingPhase b n q.2 ∈ Metric.ball 0 B.radius := by
        rw [Metric.mem_ball,dist_zero_right]
        exact ((hPhase _).trans_lt hu).trans_le ((min_le_left _ _).trans hr)
      have hE := (P.energy_analytic _ (hZmem q ha (hu.trans_le (min_le_right _ _)))).contDiffAt.comp q
        hZ.contDiffAt
      have hB' : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × (Fin n → ℝ) => B.e (readingPhase b n q.2)) q :=
        (B.energy_analytic _ hB).contDiffAt.comp q
        (((readingPhase b n).contDiff.comp contDiff_snd).contDiffAt)
      exact (((χ.contDiff.comp (hQ.comp contDiff_snd)).contDiffAt).mul (hE.sub hB')).contDiffWithinAt
    · have hdist : T^2 < Q q.2 := ((sq_lt_sq₀ hT.le (hR.trans hRr).le).2 hTr).trans_le (le_of_not_gt hqu)
      apply ContDiffAt.contDiffWithinAt
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [(((hQ.comp contDiff_snd).continuous.continuousAt).eventually
        (lt_mem_nhds hdist))] with p hp
      have hz : χ (Q p.2) = 0 := χ.zero_of_le_dist (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hQpos _)]
        exact hp.le)
      simp [S,hz]
  · intro t u hu
    let y := combination b u
    have hy := combination_smoothEnergy hb u
    have hsmall : xNorm 2 y < P.radius/2 := hu.trans_lt hRP
    let p (a : ℝ) := P.lift (Z ((a,t),u))
    have hpa : ContDiffOn ℝ ∞ p (Ioo (-α) α) := by
      have hparam : ContDiff ℝ ∞ (fun a : ℝ => ((a,t),u)) :=
        (contDiff_id.prodMk contDiff_const).prodMk contDiff_const
      intro a ha
      exact ((P.lift_analytic _ (hZmem ((a,t),u) (abs_lt.mpr ha) hsmall)).contDiffAt.comp a
        (hZ.comp hparam).contDiffAt).contDiffWithinAt
    have h0 : (0 : ℝ) ∈ Ioo (-α) α := ⟨neg_lt_zero.mpr hα,hα⟩
    have h0' : xNorm 2 y < P.radius := hsmall.trans_le (half_le_self P.positive.le)
    refine ⟨p,?_,((hpa.contDiffAt (isOpen_Ioo.mem_nhds h0)).differentiableAt (by simp)),
      hpa.continuousOn,fun a ha => ?_⟩
    · simpa only [p,Z,readingPhase_eq hb,zero_smul] using P.unsourced y hy h0'
    · obtain ⟨hs,hu',hI,hE⟩ := (hPhysical t a ha).2 y hy hsmall
      have hχ : χ (Q u) = 1 := χ.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg (hQpos _),hQeq]
        exact (sq_le_sq₀ (xNorm_nonneg _ _) hR.le).2 hu)
      have hye : inBall e.radius y := ⟨hy 2,hu.trans_lt hRe⟩
      have hBE : B.e (coordinates 2 y) = e.E y := by
        rw [(B.constrained y ⟨hy 2,hye.2.trans_le hr⟩ hy).2.2.1,
          (e.constrained y hye hy).2.2.1,hl]
        rfl
      have hz : Z ((a,t),u) = (coordinates 2 y,a • strongMetricSource hm t) := by
        change (readingPhase b n u, a • strongMetricSource hm t) = _
        rw [readingPhase_eq hb]
      refine ⟨by simpa only [p,hz] using hs,by simpa only [p,hz] using hu',
        by simpa only [p,hz] using hI,?_⟩
      change χ (Q u) * (P.energy (Z ((a,t),u)) - B.e (readingPhase b n u)) = _
      rw [hχ,one_mul,hz,readingPhase_eq hb,hBE,hE]
      simp only [p,hz,y]


/-- The constructed uniform sourced lift supplies the local path hypothesis
of the certified stress test on a matched background whose reached radius
fits inside the working ball. -/
theorem PhysicalSourcedLift.stressTest {e : Canonical.Background x} {H : HamiltonianBranch c}
    (P : PhysicalSourcedLift H.base e.stationaryBranch.auxRadius)
    (hr : e.radius ≤ H.radius) (hg : e.grad = H.gradient.grad) (hl : e.lift = H.base.lift)
    (hreach : e.bound * e.small < min e.radius (P.radius / 2))
    (w : Field x) (b : ℕ → Amp)
    (hfield : ∀ D, Canonical.GoodFamily e D → ∀ f, Probe c f →
      ∀ δ > 0, ∀ᶠ L in atTop, ∀ d ∈ D, MarkedFieldRms w e L δ d f) :
    Canonical.StressTest w e b := by
  apply stressTest_of_auxiliary_stationary_paths w e H hr hg hl b hfield
  intro m hm hb
  have hradius := lt_min e.positive.1 (half_pos P.positive)
  obtain ⟨R,hR₀,hR₁⟩ := exists_between (max_lt hradius hreach)
  have hR : 0 < R := (le_max_left _ _).trans_lt hR₀
  have hRe : R < e.radius := hR₁.trans_le (min_le_left _ _)
  have hRP : R < P.radius / 2 := hR₁.trans_le (min_le_right _ _)
  obtain ⟨α,hα,hlocal⟩ := P.localStationarySource (hr.trans (H.subset.trans H.gradient.subset))
    hl hb hm hR hRe hRP
  exact ⟨R,(le_max_right _ _).trans_lt hR₀,hRe,α,hα,P.bound,P.bound_positive.le,hlocal⟩

end QG.Scalar.Fields
