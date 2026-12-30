import QG.Scalar.Fields.Flight.Instruments.FlightPilotLines
import QG.Scalar.Fields.Flight.Instruments.FlightRimUniform

/-! The active physical rim arms and their returned fields agree uniformly at large scales. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Witness Canonical.Stations QG.Scalar.Measurements.Stations
open QG.Scalar.Geometry.DifferenceProof (mapValid)

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

private structure RimSetting (marks : Set Param) (τ : ℝ) (K : Set Amp) (l : ℝ) where
  scale_pos : 0 < l
  mark : marks
  date : Icc (-τ) τ
  axis : K
  tensor : TensorOnly axis.val

theorem flight_rim_active {c : Constants} {x : Realized c} {w : Field x}
    {S : History → Tangent} {e : Canonical.Background x} {χ : Test} {hχ : Completion χ}
    {b τ : ℝ} {p : Param} {B : SeedBox e hχ b τ p} {K : Set Amp}
    (h : FlightLines w S B K) (hv : ∀ f ∈ K, Amplitude f)
    (hτ : 0 < τ) {C : ℝ} {H : Harmonics}
    (A : ∀ θ ∈ Metric.closedBall p B.r, Canonical.Null.Inverse H (B.D θ) true C)
    (I : Band) (hI : I.B ≤ 7*b/8)
    (D : Canonical.PilotSettings.Design) (m : ℕ) (hm : 0 < m)
    {V : Set x.H.E} (hV : IsCompact V) :
    let P := B.prior hτ A I hI
    ∀ ε > (0:ℝ), ∀ᶠ l in atTop, ∀ {N : ℕ} {C₀ : ℝ} (T : PilotPlan w P N l C₀)
      (β : P.box) (i : Fin 6) (r : ScalarModel.Stations.Record),
      T.design = D → (T.arms i r).P = m →
      ∀ {f y p}, T.sites i r = .rim f y p →
      ∀ s ∈ tsupport (T.arms i r).h, (T.arms i r).axis s ∈ K → ∀ v ∈ V,
        let a := T.arms i r
        let U := (entrance w (P.z β.val) l).trans (x.wait (l*s))
        let X := pullOp U (a.cut s * a.generator s * a.cut s)
        let Y := stationRimField D w (Real.sqrt a.P) (returnedAxis S P a β.val s)
        ‖X v - Y v‖ ≤ ε ∧ ‖(X^2) v - (Y^2) v‖ ≤ ε := by
  intro P
  let α := RimSetting (Metric.closedBall p B.r) τ K
  let f (l : ℝ) (j : α l) := dilate l j.axis.val
  let g (l : ℝ) (j : α l) := (S [(B.z j.mark.val,j.date.val)]).inverse j.axis.val
  let U (l : ℝ) (j : α l) := (entrance w (B.z j.mark.val) l).trans (x.wait (l*j.date.val))
  have hf (l : ℝ) (j : α l) : Amplitude (f l j) :=
    dilate_valid j.scale_pos (hv j.axis.val j.axis.property)
  have hg (l : ℝ) (j : α l) : Amplitude (g l j) :=
    mapValid (S [(B.z j.mark.val,j.date.val)]).continuous.2 (hv j.axis.val j.axis.property)
  have hCompare (t : ℝ) (v : x.H.E) : ∀ ε > (0:ℝ), ∀ᶠ l in atTop, ∀ j : α l,
      ‖pullOp (U l j) (unitaryOp (w.W (t • f l j))) v - x.F.D (t • g l j) v‖ ≤ ε := by
    intro ε hε
    filter_upwards [h.tensor hv t (isCompact_singleton (x := v)) ε hε] with l hl j
    have hLine := (hl j.mark.val j.mark.property j.date.val j.date.property
      j.axis.val j.axis.property j.tensor v (mem_singleton v)).1
    change ‖(rotation (U l j)).pull (unitaryOp (w.W (t • f l j))) v -
      unitaryOp (x.F.D (t • g l j)) v‖ ≤ ε at hLine
    rw [rotationPull] at hLine
    exact hLine
  have hm' : 1 ≤ Real.sqrt (m : ℝ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast (Nat.succ_le_of_lt hm))
  have hUniform := flight_rim_uniform D w hm' hf hg U hCompare hV
  intro ε hε
  filter_upwards [hUniform ε hε, eventually_gt_atTop (0 : ℝ)] with l hLimit hPos
    N C₀ T β i r hDesign hLevels f₀ y₀ p₀ hSite s hs hAxis v hv'
  have hDate := T.limits.2.2 i r
  have ht := (T.arms i r).valid.2.1 hs
  have hs₀ := T.limits.1.trans (hDate.1.trans ht.1)
  have hsEnd : s < τ/2 := (ht.2.trans hDate.2.1).trans_lt T.limits.2.1
  let j : α l := ⟨hPos, ⟨β.val,β.property⟩,
    ⟨s,(neg_nonpos.mpr hτ.le).trans hs₀,(hsEnd.trans (half_lt_self hτ)).le⟩,
    ⟨(T.arms i r).axis s,hAxis⟩, Eventually.of_forall ((flight_pilot_tensor T i r).1 s hs)⟩
  have hWindow := hDate.2.2
  unfold Window at hWindow
  obtain ⟨_, _, _, _, _, hWindow⟩ := hWindow
  rw [hSite] at hWindow
  obtain ⟨_,hCut,_,_,_,_,hGenerator,_⟩ := hWindow
  dsimp only
  rw [hCut s, one_mul, mul_one, hGenerator s, hDesign, hLevels]
  exact hLimit j v hv'

end QG.Scalar.Fields
