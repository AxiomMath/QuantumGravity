import QG.Scalar.Fields.Reconstruction.AuxiliaryAction
import QG.Scalar.Fields.Reconstruction.LocalStress
import QG.Scalar.Fields.Reconstruction.StressVariation

/-! The local source supplier in order-two auxiliary coordinates. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields
open ScalarModel Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open WaitRankStress
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c}

/-- A stationary source path represented in the order-two auxiliary space.
The source derivative is recovered from stationarity and the fixed-lift
stress variation. -/
structure LocalStationarySource (B : StationaryEnergy c) (e : Canonical.Background x)
    (b : ℕ → Amp) (m : Metric4) (R α C : ℝ) (n : ℕ) where
  symbol : ℝ → ℝ → (Fin n → ℝ) → ℝ
  smooth : ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ) × (Fin n → ℝ) => symbol p.1.1 p.1.2 p.2)
    ((Ioo (-α) α ×ˢ univ) ×ˢ stressRankBall e n)
  stationary : ∀ t u, xNorm 2 (combination b u) ≤ R →
    let y := combination b u
    ∃ p : ℝ → Auxiliary 2, p 0 = B.w (coordinates 2 y) ∧
      DifferentiableAt ℝ p 0 ∧ ContinuousOn p (Ioo (-α) α) ∧
      ∀ a, |a| < α →
        let ma := fun r => a • m (t,r)
        let v := realizeAux (p a)
        Canonical.Energy.Stationary c y ma v ∧
          Canonical.SmallBranch.smallAux e.stationaryBranch.auxRadius v ∧
          InverseBound (Canonical.Energy.action c y ma) v C ∧
          symbol a t u = Canonical.Energy.action c y ma v - e.E y

open scoped Matrix.Norms.Frobenius in
theorem metricSource_slice {m : Metric4} (hm : MetricSource m) (t : ℝ) :
    let s := fun r : Space3 => m (t,r)
    Continuous s ∧ HasCompactSupport s ∧ ∀ r, (s r).IsSymm := by
  intro s
  refine ⟨(hm.2.1 1).continuous.comp (continuous_const.prodMk continuous_id), ?_,
    fun r => hm.2.2 (t,r)⟩
  apply HasCompactSupport.intro (hm.1.image continuous_snd)
  intro r hr
  change m (t,r) = 0
  exact image_eq_zero_of_notMem_tsupport fun h => hr ⟨(t,r), h, rfl⟩

private theorem continuousOn_path_lift {y : Amp} (hy : SmoothEnergy y)
    {p : ℝ → Auxiliary 2} {J : Set ℝ} (hp : ContinuousOn p J) :
    ContinuousOn (fun q : ℝ × Space3 => liftMetric c y (realizeAux (p q.1)) q.2)
      (J ×ˢ (univ : Set Space3)) := by
  let T : Set (ℝ × Space3) := J ×ˢ univ
  let f : ℝ × Space3 → Auxiliary 2 × Space3 := fun q => (p q.1, q.2)
  let g : Auxiliary 2 × Space3 → Tensor := fun q => liftMetric c y (realizeAux q.1) q.2
  have hp' : ContinuousOn (fun q : ℝ × Space3 => p q.1) T :=
    hp.comp (f := Prod.fst) continuous_fst.continuousOn (fun _ hq => hq.1)
  have hf : ContinuousOn f T := hp'.prodMk continuous_snd.continuousOn
  have hg : Continuous g := auxiliary_liftMetric_continuous (c := c) hy
  change ContinuousOn (g ∘ f) T
  exact Continuous.comp_continuousOn (g := g) (f := f) hg hf

/-- The spatial stress derivative is automatic for a represented stationary
source path. -/
def LocalStationarySource.toStress {B : StationaryEnergy c} {e : Canonical.Background x}
    {b : ℕ → Amp} (hb : XBasis b) {m : Metric4} (hm : MetricSource m)
    {R α C : ℝ} {n : ℕ} (hr : e.radius ≤ B.radius) (hl : e.lift = B.lift)
    (hR : R < e.radius) (hα : 0 < α) (S : LocalStationarySource B e b m R α C n) :
    LocalStationaryStress e b m R α C n := by
  have hdata (u : Fin n → ℝ) (hu : xNorm 2 (combination b u) ≤ R) :
      inBall e.radius (combination b u) ∧ SmoothEnergy (combination b u) :=
    ⟨⟨combination_smoothEnergy hb u 2, hu.trans_lt hR⟩, combination_smoothEnergy hb u⟩
  have hzero {u : Fin n → ℝ} {p : ℝ → Auxiliary 2}
      (hp : p 0 = B.w (coordinates 2 (combination b u))) :
      realizeAux (p 0) = e.lift (combination b u) := by rw [hp, hl]; rfl
  have hmetric {u : Fin n → ℝ} {p : ℝ → Auxiliary 2}
      (hp : ContinuousOn p (Ioo (-α) α)) :
      ContinuousOn (fun q : ℝ × Space3 => liftMetric c (combination b u) (realizeAux (p q.1)) q.2)
        (Ioo (-α) α ×ˢ (univ : Set Space3)) :=
    continuousOn_path_lift (c := c) (combination_smoothEnergy hb u) hp
  refine ⟨S.symbol, S.smooth, ?_, ?_⟩
  · intro t u hu
    obtain ⟨p, hp₀, _, hpc, hp⟩ := S.stationary t u hu
    refine ⟨fun a => realizeAux (p a), hzero hp₀, fun r => ?_, hp⟩
    let f : ℝ → ℝ × Space3 := fun a => (a, r)
    have hf : Continuous f := continuous_id.prodMk continuous_const
    have hmap : MapsTo f (Ioo (-α) α) (Ioo (-α) α ×ˢ (univ : Set Space3)) :=
      fun _ ha => ⟨ha, mem_univ r⟩
    exact (hmetric (u := u) hpc).comp (f := f) hf.continuousOn hmap
  · intro t u hu
    let y := combination b u
    obtain ⟨hy, hyS⟩ := hdata u hu
    obtain ⟨p, hp₀, hpd, hpc, hp⟩ := S.stationary t u hu
    have hnear : ∀ᶠ a : ℝ in 𝓝 0, |a| < α :=
      continuous_abs.continuousAt.eventually (gt_mem_nhds (show |(0 : ℝ)| < α by simpa only [abs_zero] using hα))
    have hreg : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ f ∈ auxFields (realizeAux (p a)), ∀ k : ℕ, ContDiff ℝ k f := by
      filter_upwards [hnear] with a ha
      intro f hf
      exact ((hp a ha).1.regular f hf).1
    have hstationary := stationary_action_aux_path B ⟨hy.1, hy.2.trans_le hr⟩ hyS hp₀ hpd hreg
    obtain ⟨hmC, hmK, hmS⟩ := metricSource_slice hm t
    have hbase := Canonical.Energy.regularPoint_of_stationary (e.constrained y hy hyS).1 hyS
    have hmove := action_metric_source_stationary_envelope hyS hbase hmC hmK hmS (hzero hp₀)
      hstationary hα ((hmetric (u := u) hpc).mono (prod_mono_right (subset_univ _)))
    change HasDerivAt (fun a => S.symbol a t u) ((-(1 / 2) : ℝ) * sliceStress e m y t) 0
    apply (hmove.sub_const (e.E y)).congr_of_eventuallyEq
    filter_upwards [hnear] with a ha
    exact (hp a ha).2.2.2

/-- For matched backgrounds, constructing the local stationary source paths
and the physical marked estimates suffices for the certified stress test. -/
theorem stressTest_of_auxiliary_stationary_paths (w : Field x) (e : Canonical.Background x)
    (H : HamiltonianBranch c) (hr : e.radius ≤ H.radius) (hg : e.grad = H.gradient.grad)
    (hl : e.lift = H.base.lift) (b : ℕ → Amp)
    (hfield : ∀ D, Canonical.GoodFamily e D → ∀ f, Probe c f →
      ∀ δ > 0, ∀ᶠ L in atTop, ∀ d ∈ D, MarkedFieldRms w e L δ d f)
    (hlocal : ∀ m, MetricSource m → XBasis b →
      ∃ R, e.bound * e.small < R ∧ R < e.radius ∧ ∃ α > (0 : ℝ), ∃ C ≥ (0 : ℝ),
        ∀ n, Nonempty (LocalStationarySource H.base e b m R α C n)) :
    Canonical.StressTest w e b := by
  apply stressTest_of_local_stationary w e H hr hg hl b hfield
  intro m hm hb
  obtain ⟨R, hMR, hR, α, hα, C, hC, hpath⟩ := hlocal m hm hb
  refine ⟨R, hMR, hR, α, hα, C, hC, fun n => ?_⟩
  obtain ⟨S⟩ := hpath n
  exact ⟨S.toStress hb hm (hr.trans (H.subset.trans H.gradient.subset)) hl hR hα⟩

end QG.Scalar.Fields
