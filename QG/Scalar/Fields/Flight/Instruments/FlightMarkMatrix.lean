import QG.Scalar.Fields.Flight.Instruments.FlightMarkCompact
import QG.Scalar.Fields.Flight.Instruments.FlightMarkOn
import QG.Scalar.Fields.Flight.Instruments.FlightUniformMatrix
import QG.Scalar.Fields.Flight.Instruments.FlightUniformIdle
import QG.Scalar.Fields.Flight.Instruments.FlightLabLift

/-! Uniform comparison of measured number matrices. The ordinary axes
are the original incident ones at the mark, including their actual
representatives before tangent transport. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Witness Recognition Canonical.StationFlags QG.Scalar.Measurements.Stations
open QG.Scalar.Geometry.DifferenceProof (mapValid)

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
    {b τ : ℝ} {p : Param} {e : Canonical.Background x} {χ : Test} {hχ : Completion χ}
    {B : SeedBox e hχ b τ p} {K : Set Amp}

private theorem markIncidentCompact (h : FlightLines w S B K) (hv : ∀ a ∈ K, Amplitude a) :
    ∃ D : Set Amp, IsCompact (ampLp '' D) ∧ (∀ a ∈ D, Amplitude a) ∧
      ∀ θ ∈ Metric.closedBall p B.r, ∀ t ∈ Icc (-τ) τ, ∀ g : Amp, Amplitude g →
        (S [(B.z θ,t)]).direct g ∈ K → g ∈ D := by
  let dates := ↥(Metric.closedBall p B.r) × ↥(Icc (-τ) τ)
  let A := fun (i : dates) => S [(B.z i.1.val,i.2.val)]
  let D₀ := {a : Amp | ∃ (i : dates) (f : Amp), f ∈ K ∧ a = (A i).inverse f}
  let D := {a : Amp | Amplitude a ∧ ampLp a ∈ ampLp '' D₀}
  have hImage : ampLp '' D = ampLp '' D₀ := by
    refine Subset.antisymm ?_ (image_mono ?_)
    · rintro _ ⟨a,ha,rfl⟩
      exact ha.2
    intro a ha
    refine ⟨?_,mem_image_of_mem _ ha⟩
    obtain ⟨i,f,hf,rfl⟩ := ha
    exact mapValid (A i).continuous.2 (hv f hf)
  refine ⟨D,by rw [hImage]; exact h.1,fun _ ha => ha.1,?_⟩
  intro θ hθ t ht g hg hK
  let U := S [(B.z θ,t)]
  exact ⟨hg,U.inverse (U.direct g),⟨(⟨θ,hθ⟩,⟨t,ht⟩),U.direct g,hK,rfl⟩,
    ampLp_congr (mapValid U.continuous.2 (hv _ hK)) hg (U.onto g hg).2⟩

private structure MarkSetting (w : Field x) (S : History → Tangent)
    (B : SeedBox e hχ b τ p) (K : Set Amp) (ι : Type) [Fintype ι] (l : ℝ) where
  θ : Metric.closedBall p B.r
  date : Icc (-τ) τ
  g : AxisIndex ι → Amp
  shift : Shift (fun i => g (i,false)) (fun i => g (i,true))
  supported : ∀ j, let f := (S [(B.z θ.val,date.val)]).direct (g j)
                   f ∈ K ∧ FlightZeroMean f
  T : OscFrame w ι
  axes : ∀ j, axis T j = dilate l ((S [(B.z θ.val,date.val)]).direct (g j))
  U : Unitary x.H x.H
  matchesAxes : ∀ j (t : ℝ) v, w.W (t • axis T j) (U v) = U (x.F.D (t • g j) v)

/-- Every occupation test from a strongly precompact family converges
on common compact columns. The reached ordinary images are precompact
as well, so they can enter the next operation. -/
theorem flight_mark_matrix (h : FlightLines w S B K) (hv : ∀ a ∈ K, Amplitude a)
    (a : Shear c) (F : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary F basis)
    {ι σ ρ : Type} [Fintype ι] [Countable σ] [Countable ρ] (d : (ι → ℕ) ≃ σ × ρ)
    {E : Set (Op (StationCountRegister σ))} (hE : FlightCompactOperators E)
    {I Y : Hilbert} (Q : Split x.H I Y) {V : Set Y.E} (hV : IsCompact V) :
    ∃ W : Set Y.E, IsCompact W ∧
    ∀ ε > (0:ℝ), ∀ᶠ l in atTop, ∀ θ ∈ Metric.closedBall p B.r, ∀ s ∈ Icc (-τ) τ,
      ∀ g : AxisIndex ι → Amp, Shift (fun i => g (i,false)) (fun i => g (i,true)) →
      (∀ j, let f := (S [(B.z θ,s)]).direct (g j)
            f ∈ K ∧ FlightZeroMean f) →
      ∀ T : OscFrame w ι, (∀ j, axis T j = dilate l ((S [(B.z θ,s)]).direct (g j))) →
      ∀ U : Unitary x.H x.H, (∀ j (t : ℝ) v,
        w.W (t • axis T j) (U v) = U (x.F.D (t • g j) v)) →
      ∀ G : StationColumnFactor T.toColumns d, ∀ X ∈ E, ∀ v ∈ V,
        let A := G.split.left.pull X
        let z := Q.left.pull (pullOp U A) v
        z ∈ W ∧ ‖Q.left.pull ((QG.Scalar.Laboratory.faceFlight w (B.z θ) l s).pull A) v - z‖ ≤ ε := by
  obtain ⟨D,hD,hd,hInc⟩ := markIncidentCompact h hv
  obtain ⟨W,hW,hOut⟩ := ((flight_mark_compact w d a F basis hx hD hd hE).idle Q).image hV
  obtain ⟨M,_,hM⟩ := hE.1
  let α := MarkSetting w S B K ι
  let R (l : ℝ) (i : α l) := (entrance w (B.z i.θ.val) l).trans (x.wait (l*i.date.val))
  let Z (l : ℝ) (i : α l) := stationPrefixIdleLift Q ((R l i).trans i.U.symm)
  have hValid (l : ℝ) (i : α l) (j : AxisIndex ι) : Amplitude (i.g j) := by
    obtain ⟨k,s⟩ := j
    cases s
    · exact (i.shift.1 k).1
    · exact (i.shift.1 k).2
  have hMem (l : ℝ) (i : α l) (j : AxisIndex ι) : i.g j ∈ D :=
    hInc i.θ.val i.θ.property i.date.val i.date.property _ (hValid l i j) (i.supported j).1
  have hIdle (l : ℝ) (i : α l) (X : Op I) :
      Commute (unitaryOp (Z l i)) (Q.right.pull X) := by
    rw [show unitaryOp (Z l i) = _ from stationPrefixIdleLift_op Q _]
    exact Records.split_commute Q _ X
  have hPull (l : ℝ) (i : α l) (A : Op x.H) :
      pullOp (Z l i) (Q.left.pull (pullOp i.U A)) =
        Q.left.pull ((QG.Scalar.Laboratory.faceFlight w (B.z i.θ.val) l i.date.val).pull A) := by
    rw [flight_idle_pull]
    apply congrArg Q.left.pull
    change pullOp (R l i) (pullOp i.U.symm (pullOp i.U A)) = (rotation (R l i)).pull A
    rw [rotationPull, show pullOp i.U.symm (pullOp i.U A) = A by
      simpa only [LinearIsometryEquiv.symm_symm] using cancelPull i.U.symm A]
  have hLine (j : AxisIndex ι) (t : ℝ) (v : Y.E) :
      ∀ ε > (0:ℝ), ∀ᶠ l in atTop, ∀ i : α l,
        let X := Q.left.pull (unitaryOp (x.F.D (t • i.g j)))
        ‖pullOp (Z l i) X v - X v‖ ≤ ε := by
    let A (l : ℝ) (i : α l) := unitaryOp (w.W (t • axis i.T j))
    let P (l : ℝ) (i : α l) := (QG.Scalar.Laboratory.faceFlight w (B.z i.θ.val) l i.date.val).pull (A l i)
    let O (l : ℝ) (i : α l) := unitaryOp (x.F.D (t • i.g j))
    have hb (l : ℝ) (i : α l) : ‖P l i - O l i‖ ≤ 2 :=
      (norm_sub_le _ _).trans ((add_le_add
        ((pullNorm (QG.Scalar.Laboratory.faceFlight w (B.z i.θ.val) l i.date.val).toOperation (A l i)).trans
          (stationUnitaryNorm _)) (stationUnitaryNorm _)).trans (by norm_num))
    have hw (u : x.H.E) : ∀ ε > (0:ℝ), ∀ᶠ l in atTop, ∀ i : α l, ‖P l i u - O l i u‖ ≤ ε := by
      intro ε hε
      filter_upwards [flight_mark_line h hv t u ε hε] with l hl i
      dsimp only [P,A]
      rw [i.axes]
      exact hl i.θ.val i.θ.property i.date.val i.date.property _ (hValid l i j)
        (i.supported j).1 (i.supported j).2
    intro ε hε
    filter_upwards [flight_uniform_idle Q P O hb hw v ε hε] with l hl i
    have hAxis : pullOp i.U (A l i) = O l i := by
      apply ContinuousLinearMap.ext
      intro u
      change i.U.symm (w.W (t • axis i.T j) (i.U u)) = x.F.D (t • i.g j) u
      rw [i.matchesAxes, i.U.symm_apply_apply]
    have he : pullOp (Z l i) (Q.left.pull (O l i)) = Q.left.pull (P l i) := by
      rw [← hAxis, hPull]
    change ‖pullOp (Z l i) (Q.left.pull (O l i)) v - Q.left.pull (O l i) v‖ ≤ ε
    rw [he]
    exact hl i
  refine ⟨W,hW,?_⟩
  intro ε hε
  have hAll := flight_uniform_matrix Q (α := α) (ι := ι) (fun _ i => i.g) (fun _ i => i.shift) hD hd hMem Z
    hIdle hLine hV hW M ε hε
  filter_upwards [hAll] with l hl θ hθ s hs g hg hK T hT U hU G X hX v hv'
  intro A z
  let i : α l := ⟨⟨θ,hθ⟩,⟨s,hs⟩,g,hg,hK,T,hT,U,hU⟩
  have hOrd : pullOp U A ∈ flightMarkOperators w d D E :=
    ⟨T,G,g,U,X,hg,hMem l i,hU,hX,rfl⟩
  have hz : z ∈ W := hOut _ (mem_image_of_mem _ hOrd) v hv'
  have hb : ‖Q.left.pull (pullOp U A)‖ ≤ M := (pullNorm Q.left.toOperation _).trans
    ((stationPullNorm _ _).trans ((pullNorm G.split.left.toOperation _).trans (hM X hX)))
  have hEst := hl i _ (flight_mark_on hU G X Q) hb v hv' hz
  exact ⟨hz,by rw [← hPull l i A]; exact hEst⟩

end QG.Scalar.Fields
