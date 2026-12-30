import QG.Scalar.Measurements.Stations.Writing.StationCopies
import QG.Scalar.Measurements.Stations.Readout.StationMarkAxes

/-! Copy the full ordinary mark frame and its bounded occupation moves. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open scoped Classical InnerProductSpace
open MeasureTheory QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Recognition QG.Witness QG.Boson QG.Spectral
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open private stationCopyAmp_pair from QG.Scalar.Measurements.Stations.Writing.StationCopyAmp
open private stationColumns_total from QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeColumns

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

variable {c : Constants} {x : Realized c}

/-- Weyl intertwining transports a scaled ordinary graph to the copied field on every product vector. -/
private theorem stationMarkCopyGraph (C : StationCopy x) (w : Field x) {f : Amp}
    (hf : Amplitude f) {u z : x.H.E} (v : C.K.E)
    (hz : Graph (w.freeΦ (Real.sqrt 2 • f)).operator u z) :
    Graph (w.freeΦ (Real.sqrt 2 • stationCopyAmp C.E f)).operator
      (C.J.pair u v) (C.J.pair z v) := by
  let J := pairWith C.J v
  have hOld := w.ordinary _ (amplitude_smul (Real.sqrt 2 : ℂ) hf)
  have hNew := w.ordinary _ (amplitude_smul (Real.sqrt 2 : ℂ) (stationCopyAmp_valid C.E hf).1)
  have hD := (J.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 ((hOld.2 _ _).mpr hz)
  change HasDerivAt (fun t => J (x.F.D (t • (Real.sqrt 2 • f)) u)) (J (Complex.I • z)) 0 at hD
  rw [map_smul] at hD
  apply (hNew.2 _ _).mp
  refine hD.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  change x.F.D (t • (Real.sqrt 2 • stationCopyAmp C.E f)) (C.J.pair u v) =
    C.J.pair (x.F.D (t • (Real.sqrt 2 • f)) u) v
  simp only [← mul_smul]
  change unitaryOp (x.F.D ((t * Real.sqrt 2) • stationCopyAmp C.E f)) (C.J.pair u v) =
    C.J.pair (unitaryOp (x.F.D ((t * Real.sqrt 2) • f)) u) v
  rw [← stationCopyAmp_weyl C.E x.F C.J C.weyl hf, C.J.first]

/-- The marked move on one copied port is the pull of the original move.
The two ordinary ladder tests at that port suffice for either a common or an individual copy. -/
theorem StationCopy.markMove {κ : Type} (C : StationCopy x) (w : Field x)
    (i : κ) {g h : AxisIndex κ → Amp}
    (hg : ∀ s, Amplitude (g (i,s)))
    (hh : ∀ s, h (i,s) = stationCopyAmp C.E (g (i,s)))
    (T T₀ : Columns x.H (κ → ℕ))
    (hT : ∀ s n (v : T.rem.E), Graph (w.freeΦ (Real.sqrt 2 • g (i,s))).operator (T.V n v)
      (stationMomentStep s (n i) true • T.V (changeNumber n i (n i+1)) v +
       stationMomentStep s (n i) false • T.V (changeNumber n i (n i-1)) v))
    (hT₀ : ∀ s n (v : T₀.rem.E), Graph (w.freeΦ (Real.sqrt 2 • h (i,s))).operator (T₀.V n v)
      (stationMomentStep s (n i) true • T₀.V (changeNumber n i (n i+1)) v +
       stationMomentStep s (n i) false • T₀.V (changeNumber n i (n i-1)) v)) :
    ∀ n m, stationMarkMove T₀ i n m = C.J.left.pull (stationMarkMove T i n m) := by
  intro n m
  apply onTotal (stationColumns_total T₀)
  rintro ⟨p,v⟩
  let f (t : ℕ) := T₀.V (changeNumber p i t) v
  have hBase : f (p i) = T₀.V p v := by
    simp only [f, changeNumber, Function.update_eq_self]
  have hUpdate (t u : ℕ) : changeNumber (changeNumber p i t) i u = changeNumber p i u := by
    simp only [changeNumber, Function.update_idem]
  have hMove := stationMarkMove_weak T C.J i f (fun t s r u b => by
    have hLeft := stationMarkCopyGraph C w (hg s) b (hT s r u)
    rw [← hh s] at hLeft
    have hRight := hT₀ s (changeNumber p i t) v
    have hAt : changeNumber p i t i = t := by
      simp only [changeNumber, Function.update_self]
    rw [hAt, hUpdate, hUpdate] at hRight
    have hWeak := symmetricPair (realSymmetric (w.freeΦ (Real.sqrt 2 • h (i,s)))
      (f := id) measurable_id) hLeft hRight
    change ⟪(pairWith C.J b) (_ + _), f t⟫_ℂ = ⟪C.J.pair (T.V r u) b, _⟫_ℂ at hWeak
    rw [map_add, map_smul, map_smul] at hWeak
    exact hWeak) n m (p i)
  rw [hBase] at hMove
  exact (stationMarkMove_apply T₀ i n m p v).trans hMove.symm

variable {N : ℕ} {k : Scale N}

/-- Assign each writer band its field copy and build the ordinary number frame for the entire list. -/
theorem stationMarkCopy (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b) (w : Field x)
    {ι : Type} {Z : ι → Submodule ℂ RealFrameAmbient} [∀ i, CompleteSpace (Z i)]
    (P₀ : StationCopies x Z) (row : Fin k.s → ι) (hrow : Function.Injective row)
    (g : AxisIndex k.Ports → Amp) (hg : Shift (fun i => g (i,false)) (fun i => g (i,true)))
    (T : Columns x.H (k.Ports → ℕ))
    (hT : ∀ i s n (v : T.rem.E), Graph (w.freeΦ (Real.sqrt 2 • g (i,s))).operator (T.V n v)
      (stationMomentStep s (n i) true • T.V (changeNumber n i (n i+1)) v +
       stationMomentStep s (n i) false • T.V (changeNumber n i (n i-1)) v)) :
    let h := fun j : AxisIndex k.Ports => stationCopyAmp (P₀.own (row j.1.2.1)).E (g j)
    Shift (fun i => h (i,false)) (fun i => h (i,true)) ∧
    ∃ T₀ : Columns x.H (k.Ports → ℕ),
      (∀ i s n (v : T₀.rem.E), Graph (w.freeΦ (Real.sqrt 2 • h (i,s))).operator (T₀.V n v)
        (stationMomentStep s (n i) true • T₀.V (changeNumber n i (n i+1)) v +
         stationMomentStep s (n i) false • T₀.V (changeNumber n i (n i-1)) v)) ∧
      ∀ (i : k.Ports) n m, stationMarkMove T₀ i n m =
        (P₀.own (row i.2.1)).J.left.pull (stationMarkMove T i n m) := by
  intro h
  have hgValid := stationAxis_valid hg
  have hh (j : AxisIndex k.Ports) := stationCopyAmp_valid (P₀.own (row j.1.2.1)).E (hgValid j)
  have hSame (i j : k.Ports) (hij : i.2.1 = j.2.1) (s t : Bool) :
      pairAmp (h (i,s)) (h (j,t)) = pairAmp (g (i,s)) (g (j,t)) := by
    change pairAmp (stationCopyAmp (P₀.own (row i.2.1)).E (g (i,s)))
      (stationCopyAmp (P₀.own (row j.2.1)).E (g (j,t))) = _
    rw [hij]
    exact stationCopyAmp_pair _ (hgValid (i,s)) (hgValid (j,t))
  have hApart (i j : k.Ports) (hij : i.2.1 ≠ j.2.1) (s t : Bool) :
      pairAmp (h (i,s)) (h (j,t)) = 0 := by
    have hi : Amplitude (h (i,s)) := (hh (i,s)).1
    have hj : Amplitude (h (j,t)) := (hh (j,t)).1
    have hcopy (r : AxisIndex k.Ports) :
        ampLp (h r) = ((P₀.own (row r.1.2.1)).E (Geometry.amplitudePoint (hgValid r)) :
          RealFrameAmbient) := (hh r).2.1
    rw [← ampLp_inner hi hj, hcopy, hcopy]
    exact P₀.orthogonal _ _ (fun eq => hij (hrow eq)) _ _
  have hShift : Shift (fun i => h (i,false)) (fun i => h (i,true)) := by
    refine ⟨fun i => ⟨(hh (i,false)).1,(hh (i,true)).1⟩, fun i j => ?_⟩
    by_cases hBand : i.2.1 = j.2.1
    · simpa only [hSame i j hBand] using hg.2 i j
    · have hPort : i ≠ j := fun eq => hBand (congrArg (fun p : k.Ports => p.2.1) eq)
      simp [hApart i j hBand, hPort]
  obtain ⟨T₀, _, hT₀⟩ := stationMarkOrdinary a S b hx w h hShift
  exact ⟨hShift,T₀,hT₀,fun i =>
    (P₀.own (row i.2.1)).markMove w i (fun s => hgValid (i,s)) (fun _ => rfl) T T₀ (hT i) (hT₀ i)⟩

end QG.Scalar.Measurements.Stations
