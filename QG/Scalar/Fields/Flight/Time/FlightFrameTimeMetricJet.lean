import QG.Scalar.Fields.Flight.Time.FlightFrameTimeMetricData
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeJetRate

/-! The spatial and mixed metric variations with their spatial jets
on a smooth stationary family. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

theorem flight_frame_time_metric_jet {c : Constants} (B : StationaryEnergy c)
    {E A Ξ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    {I : Set A} (hI : IsOpen I) {y : A → Amp}
    (hy : ∀ t ∈ I, inBall B.radius (y t) ∧ SmoothEnergy (y t))
    (hc : ∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ y) I)
    {K : Set E} {q : Ξ → E} {s : Ξ → ℝ} {T : ℝ} {j : ℕ}
    (hq : ∀ x, q x ∈ K) (hT : 0 < T)
    {d : E × ℝ → A} {z : E × ℝ → Space3}
    (hD : MapsTo d (K ×ˢ Icc 0 T) I)
    (hd : ∀ p ∈ K ×ˢ Icc 0 T, ContDiffAt ℝ ∞ d p)
    (hz : ∀ p ∈ K ×ˢ Icc 0 T, ContDiffAt ℝ ∞ z p)
    (w u : Ξ → ℝ → Amp)
    (hw : ∀ x, ∀ t ∈ Icc 0 T, SmoothEnergy (w x t))
    (hu : ∀ x, ∀ t ∈ Icc 0 T, SmoothEnergy (u x t)) (φ : Ξ → ℝ → ℂ) :
    let Y := fun x t => y (d (q x,t))
    let f := fun i (v : Ξ → ℝ → Amp) x t => flightFrameTimeValue B i (Y x t) (v x t)
    let M := fun (v : Ξ → ℝ → Amp) x t => sliceChartMetricTangent c
      (coordinates 2 (Y x t),B.w (coordinates 2 (Y x t)))
      (stationarySliceChartDirection B (Y x t) (v x t))
    (∀ i, FlightFrameTimeJetRate K q s T j z φ (fun x t r =>
      (f i w x t r : ℂ) + Complex.I * (f i u x t r : ℂ))) →
    ∀ (i : Index) (a : Axis), FlightFrameTimeJetRate K q s T j z φ (fun x t r =>
      (M w x t r i a.succ : ℂ) + Complex.I * (M u x t r i a.succ : ℂ)) := by
  intro Y f M h
  let Z := fun i x t r => (f i w x t r : ℂ) + Complex.I * (f i u x t r : ℂ)
  let H (i a : Axis) (x : Ξ) (t : ℝ) (r : Space3) :=
    (kr i a : ℂ) * Z (.inr (false,none)) x t r + (c.kappa : ℂ) * Z (.inl (tt i a)) x t r
  have hH (i a : Axis) : FlightFrameTimeJetRate K q s T j z φ (H i a) :=
    ((h (.inr (false,none))).mul hq hT hz
      (f := fun _ => (kr i a : ℂ)) (fun _ _ => contDiffAt_const)).add
        ((h (.inl (tt i a))).mul hq hT hz
          (f := fun _ => (c.kappa : ℂ)) (fun _ _ => contDiffAt_const)) hq hT
  have hY (x) (t) (ht : t ∈ Icc 0 T) : SmoothEnergy (Y x t) :=
    (hy _ (hD (show (q x,t) ∈ K ×ˢ Icc 0 T from ⟨hq x,ht⟩))).2
  obtain ⟨metric,shift⟩ := flight_frame_time_profile_data B hy hc
  let C (g : A × Space3 → ℝ) (p : (E × ℝ) × Space3) := (g (d p.1,p.2) : ℂ)
  have hC (g : A × Space3 → ℝ) (hg : ContDiffOn ℝ ∞ g (I ×ˢ univ))
      (p : E × ℝ) (hp : p ∈ K ×ˢ Icc 0 T) : ContDiffAt ℝ ∞ (C g) (p,z p) := by
    have h₀ : ContDiffAt ℝ ∞ g (d p,z p) :=
      hg.contDiffAt ((hI.prod isOpen_univ).mem_nhds ⟨hD hp,mem_univ _⟩)
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp _ (h₀.comp (f :=
      fun r : (E × ℝ) × Space3 => (d r.1,r.2)) _ (((hd p hp).comp _ contDiffAt_fst).prodMk
        contDiffAt_snd))
  intro i a
  cases i using Fin.cases with
  | succ i =>
    refine (hH i a).congr hT ?_
    intro x t ht r
    have h₁ := (flight_frame_time_metric_data B (hY x t ht) (hw x t ht) r).1 i a
    have h₂ := (flight_frame_time_metric_data B (hY x t ht) (hu x t ht) r).1 i a
    dsimp only [M,H,Z,f]
    rw [h₁,h₂]
    push_cast
    ring
  | zero =>
    let V (l : Axis) (p : A × Space3) := (B.lift (y p.1)).2.2 l p.2
    let D (l : Axis) (p : A × Space3) := spatialMetric c (y p.1) (B.lift (y p.1)) p.2 a l
    let term (l : Axis) (x : Ξ) (t : ℝ) (r : Space3) :=
      C (V l) ((q x,t),r) * H a l x t r +
        C (D l) ((q x,t),r) * Z (.inr (true,some l)) x t r
    have hterm (l) : FlightFrameTimeJetRate K q s T j z φ (term l) :=
      ((hH a l).mul hq hT hz (hC (V l) (shift l))).add
        ((h (.inr (true,some l))).mul hq hT hz (hC (D l) (metric a l))) hq hT
    refine (FlightFrameTimeJetRate.sum Finset.univ term (fun l _ => hterm l) hq hT).congr hT ?_
    intro x t ht r
    have h₁ := (flight_frame_time_metric_data B (hY x t ht) (hw x t ht) r).2 a
    have h₂ := (flight_frame_time_metric_data B (hY x t ht) (hu x t ht) r).2 a
    dsimp only [M]
    rw [h₁,h₂]
    push_cast
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    dsimp only [term,C,V,D,H,Z,f,Y]
    ring

end QG.Scalar.Fields
