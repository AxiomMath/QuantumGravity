import QG.Scalar.Fields.Flight.Time.FlightFrameTimeMetricJet

/-! Lapse, shift and full metric jets on the physical track. -/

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

theorem flight_frame_ward_metric_jet {c : Constants} (B : StationaryEnergy c)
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
    ∀ i a : Index, FlightFrameTimeJetRate K q s T j z φ (fun x t r =>
      (M w x t r i a : ℂ) + Complex.I * (M u x t r i a : ℂ)) := by
  intro Y f M h
  have hY (x) (t) (ht : t ∈ Icc 0 T) : SmoothEnergy (Y x t) :=
    (hy _ (hD (show (q x,t) ∈ K ×ˢ Icc 0 T from ⟨hq x,ht⟩))).2
  let C (g : A × Space3 → ℝ) (p : (E × ℝ) × Space3) := (g (d p.1,p.2) : ℂ)
  have hC (g : A × Space3 → ℝ) (hg : ContDiffOn ℝ ∞ g (I ×ˢ univ))
      (p : E × ℝ) (hp : p ∈ K ×ˢ Icc 0 T) : ContDiffAt ℝ ∞ (C g) (p,z p) := by
    have h₀ : ContDiffAt ℝ ∞ g (d p,z p) :=
      hg.contDiffAt ((hI.prod isOpen_univ).mem_nhds ⟨hD hp,mem_univ _⟩)
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp _ (h₀.comp (f :=
      fun r : (E × ℝ) × Space3 => (d r.1,r.2)) _ (((hd p hp).comp _ contDiffAt_fst).prodMk
        contDiffAt_snd))
  have hMixed := flight_frame_time_metric_jet B hI hy hc hq hT hD hd hz w u hw hu φ h
  intro i l
  cases l using Fin.cases
  case succ a => exact hMixed i a
  cases i using Fin.cases
  case succ a => exact hMixed 0 a
  let V (i : Axis) (p : A × Space3) := (B.lift (y p.1)).2.2 i p.2
  let g (i : Axis) (p : A × Space3) := liftMetric c (y p.1) (B.lift (y p.1)) p.2 0 i.succ
  let N (p : A × Space3) := -2 * (1+(B.lift (y p.1)).2.1 p.2)
  have hAux := (flight_frame_ward_profile_data B hy hc).2
  have hN : ContDiffOn ℝ ∞ N (I ×ˢ univ) :=
    contDiffOn_const.mul (contDiffOn_const.add (hAux (true,none)))
  have hV (i) : ContDiffOn ℝ ∞ (V i) (I ×ˢ univ) := hAux (true,some i)
  have hg (i) : ContDiffOn ℝ ∞ (g i) (I ×ˢ univ) :=
    (stationarySlice_family_contDiffOn B hy hc).1 0 i.succ
  let Z := fun i x t r => (f i w x t r : ℂ) + Complex.I * (f i u x t r : ℂ)
  let term (i : Axis) (x : Ξ) (t : ℝ) (r : Space3) :=
    C (V i) ((q x,t),r) * ((M w x t r 0 i.succ : ℂ) + Complex.I * (M u x t r 0 i.succ : ℂ)) +
      C (g i) ((q x,t),r) * Z (.inr (true,some i)) x t r
  have hTerm (i) : FlightFrameTimeJetRate K q s T j z φ (term i) :=
    ((hMixed 0 i).mul hq hT hz (hC (V i) (hV i))).add
      ((h (.inr (true,some i))).mul hq hT hz (hC (g i) (hg i))) hq hT
  refine (((h (.inr (true,none))).mul hq hT hz (hC N hN)).add
    (FlightFrameTimeJetRate.sum Finset.univ term (fun i _ => hTerm i) hq hT) hq hT).congr hT ?_
  intro x t ht r
  have entry (v : Ξ → ℝ → Amp) (hv : SmoothEnergy (v x t)) :
      M v x t r 0 0 = N (d (q x,t),r) * f (.inr (true,none)) v x t r +
        ∑ i : Axis, (M v x t r 0 i.succ * V i (d (q x,t),r) +
          g i (d (q x,t),r) * f (.inr (true,some i)) v x t r) := by
    let L := fderiv ℝ B.w (coordinates 2 (Y x t)) (coordinates 2 (v x t))
    have hSlot (i : AuxiliarySlot) : f (.inr i) v x t r = auxiliarySlot (realizeAux L) i r :=
      (congrFun (auxiliarySlot_realizeAux L i) r).symm
    simp_rw [hSlot]
    exact (flight_frame_ward_components_chart c (hY x t ht) hv
      (B.w (coordinates 2 (Y x t))) L r).2.2.2
  rw [entry w (hw x t ht),entry u (hu x t ht)]
  push_cast
  rw [mul_add Complex.I,Finset.mul_sum,add_add_add_comm,← Finset.sum_add_distrib]
  congr 1
  · dsimp only [C]
    ring
  · apply Finset.sum_congr rfl
    intro i _
    dsimp only [term,C,Z]
    ring

end QG.Scalar.Fields
