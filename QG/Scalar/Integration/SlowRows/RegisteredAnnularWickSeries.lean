import QG.Scalar.Integration.SlowRows.RegisteredOrderedTrialAnnular
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularSeriesWindow

/-! Bounded Wick sums on the actual registered annular cuts. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Integration

open ScalarModel Scattering
open Canonical Canonical.RadialDelay Canonical.RadialGroup Canonical.UpperClock
open QG.Scalar.Fields

set_option autoImplicit false

/-- The fixed annulus, divided ladder and two physical count switches of
one Wick component. The row bound is uniform in both spectator counts. -/
structure AnnularWickWindow where
  region : Set Space3
  measurable : MeasurableSet region
  outCount : ℕ
  inCount : ℕ
  radius : ℝ
  radius_ge : 1 ≤ radius
  ceiling : ℝ
  ceiling_nonneg : 0 ≤ ceiling
  switch : ℝ → ℝ
  switchBound : ∀ u, |switch u| ≤ 1
  switchSupport : ∀ u, ceiling < u → switch u = 0
  rowBound : ℝ
  rowBound_nonneg : 0 ≤ rowBound

namespace AnnularWickWindow

variable {c : Constants} {x : Realized c} (A : AnnularWickWindow)

abbrev Rows := TrialAnnularRowFamily A.region A.outCount A.inCount

def reverse : AnnularWickWindow :=
  { A with outCount := A.inCount, inCount := A.outCount }

def countWindow (x : Realized c) : Op x.H :=
  trialAnnularCountWindow x.F A.measurable A.switch A.radius

/-- The bounded series with the two literal count factors on the same original Fock
carrier. -/
def applied (x : Realized c) (T : A.Rows) (hT : ∀ s d, ‖T s d‖ ≤ A.rowBound) : Op x.H :=
  A.countWindow x * trialAnnularSeries x.F A.measurable A.outCount A.inCount A.radius_ge
    A.ceiling_nonneg A.rowBound_nonneg T hT * A.countWindow x

theorem applied_norm_le (T : A.Rows) (hT : ∀ s d, ‖T s d‖ ≤ A.rowBound) :
    ‖A.applied x T hT‖ ≤ trialAnnularRowPrice A.ceiling A.outCount A.inCount A.rowBound := by
  have hW : ‖A.countWindow x‖ ≤ 1 :=
    trialAnnularCountWindow_norm_le x.F A.measurable A.switch A.radius A.switchBound
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hW).trans ?_)
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hW).trans
    (trialAnnularSeries_norm_le x.F A.measurable A.outCount A.inCount A.radius_ge
      A.ceiling_nonneg A.rowBound_nonneg T hT))

/-- The auxiliary spectator cutoff disappears from the exact series
because the two physical switches have the specified support. -/
theorem applied_hasSum (T : A.Rows) (hT : ∀ s d, ‖T s d‖ ≤ A.rowBound) (v : x.H.E) :
    HasSum (fun z : ℕ × ℕ =>
      (A.switch (((z.1+A.outCount : ℕ) : ℝ) / A.radius^2) : ℂ) •
        ((A.switch (((z.1+A.inCount : ℕ) : ℝ) / A.radius^2) : ℂ) •
          trialAnnularFockSlice x.F A.measurable A.outCount A.inCount z.1 z.2 A.radius
            (T z.1 z.2) v))
      (A.applied x T hT v) :=
  trialAnnularSeries_window_hasSum x.F A.measurable A.outCount A.inCount A.radius_ge
    A.ceiling_nonneg A.rowBound_nonneg T hT A.switch A.switchBound A.switchSupport v

theorem applied_adjoint (T : A.Rows) (hT : ∀ s d, ‖T s d‖ ≤ A.rowBound)
    (T' : A.reverse.Rows) (hT' : ∀ s d, ‖T' s d‖ ≤ A.rowBound)
    (hAdj : ∀ s d, (T s d).adjoint = T' s d) :
    (A.applied x T hT).adjoint = A.reverse.applied x T' hT' := by
  let W := A.countWindow x
  have hW : star W = W :=
    (trialAnnularCountWindow_selfAdjoint x.F A.measurable A.switch A.radius A.switchBound).star_eq
  have h := trialAnnularSeries_adjoint x.F A.measurable A.outCount A.inCount A.radius_ge
    A.ceiling_nonneg A.rowBound_nonneg T hT T' A.rowBound_nonneg hT' hAdj
  change star (W * _ * W) = W * _ * W
  rw [star_mul, star_mul, hW, mul_assoc]
  congr 1
  exact congrArg (· * W) h

/-- Strong convergence on the actual labelled rows persists through the
full spectator sum and the two fixed count switches. -/
theorem applied_tendsto {α : Type*} {l : Filter α}
    (T : α → A.Rows) (hT : ∀ t s d, ‖T t s d‖ ≤ A.rowBound)
    (hlim : ∀ s d (u : TrialAnnularLabels A.region (s+A.inCount) d),
      Tendsto (fun t => T t s d u) l (𝓝 0)) (v : x.H.E) :
    Tendsto (fun t => A.applied x (T t) (hT t) v) l (𝓝 0) := by
  let W := A.countWindow x
  have h := trialAnnularSeries_tendsto x.F A.measurable A.outCount A.inCount A.radius_ge
    A.ceiling_nonneg A.rowBound_nonneg T hT (W v) hlim
  have hWindow : Tendsto (fun t => W (trialAnnularSeries x.F A.measurable A.outCount A.inCount
      A.radius_ge A.ceiling_nonneg A.rowBound_nonneg (T t) (hT t) (W v))) l (𝓝 (W 0)) :=
    (W.continuous.tendsto (0 : x.H.E)).comp h
  rw [map_zero] at hWindow
  exact hWindow

/-- An equality on the normalized incoming restrictions suffices to
attach the physical free phase to the full windowed series. -/
theorem applied_free
    (T T₀ : A.Rows) (hT : ∀ s d, ‖T s d‖ ≤ A.rowBound)
    (hT₀ : ∀ s d, ‖T₀ s d‖ ≤ A.rowBound) (t : ℝ) (v : x.H.E)
    (hRow : ∀ s d,
      let I := trialAnnularFockLabelledInput x.F A.measurable (s+A.inCount) d
      T s d (I v) = T₀ s d (I (x.F.free t v))) :
    A.applied x T hT v = A.applied x T₀ hT₀ (x.F.free t v) := by
  refine (A.applied_hasSum T hT v).unique ((A.applied_hasSum T₀ hT₀ (x.F.free t v)).congr_fun ?_)
  intro z
  simp only [trialAnnularFockSlice, smul_apply, ContinuousLinearMap.comp_apply]
  rw [hRow z.1 z.2]

end AnnularWickWindow

/-- A time-dependent split term with a fixed window and the uniform
strong row limit for all input fibres. -/
structure AnnularWickSplitTerm where
  window : AnnularWickWindow
  rows : ℝ → window.Rows
  uniform : ∀ t s d, ‖rows t s d‖ ≤ window.rowBound
  rowLimit : ∀ s d (u : TrialAnnularLabels window.region (s+window.inCount) d),
    Tendsto (fun t => rows t s d u) (cocompact ℝ) (𝓝 0)

/-- Exact free-phase decomposition of a finite compressed shell summand into the Wick sums,
with no change to its free input or energy cap. -/
structure AnnularWickShellDecay {c : Constants} (x : Realized c) (Q : Op x.H) where
  terms : ℕ
  component : Fin terms → AnnularWickSplitTerm
  exactFree : ∀ t v,
    (∑ k, (component k).window.applied x ((component k).rows t) ((component k).uniform t) v) =
      Q (x.F.free t v)

/-- The shell identification can be supplied at zero time along with
the exact row phase on each original incoming restriction. -/
def AnnularWickShellDecay.of_zero {c : Constants} {x : Realized c} {Q : Op x.H}
    {n : ℕ} (A : Fin n → AnnularWickSplitTerm)
    (hZero : (∑ k, (A k).window.applied x ((A k).rows 0) ((A k).uniform 0)) = Q)
    (hPhase : ∀ k t s d v,
      let W := (A k).window
      let I := trialAnnularFockLabelledInput x.F W.measurable (s+W.inCount) d
      (A k).rows t s d (I v) = (A k).rows 0 s d (I (x.F.free t v))) :
    AnnularWickShellDecay x Q where
  terms := n
  component := A
  exactFree t v := by
    calc
      _ = ∑ k, (A k).window.applied x ((A k).rows 0) ((A k).uniform 0) (x.F.free t v) :=
        Finset.sum_congr rfl fun k _ => (A k).window.applied_free
          ((A k).rows t) ((A k).rows 0) ((A k).uniform t) ((A k).uniform 0) t v (fun s d => hPhase k t s d v)
      _ = Q (x.F.free t v) := by rw [← sum_apply, hZero]

theorem AnnularWickShellDecay.decaysOnFree {c : Constants} {x : Realized c}
    {Q : Op x.H} (A : AnnularWickShellDecay x Q) : CellFrame.decaysOnFree x Q := by
  intro out v
  have h : Tendsto (fun t => ∑ k : Fin A.terms,
      (A.component k).window.applied x ((A.component k).rows t) ((A.component k).uniform t) v)
      (cocompact ℝ) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.univ : Finset (Fin A.terms))
      (fun k _ => (A.component k).window.applied_tendsto (A.component k).rows
        (A.component k).uniform (A.component k).rowLimit v)
  have hend : (if out then atTop else atBot : Filter ℝ) ≤ cocompact ℝ := by
    cases out
    · exact atBot_le_cocompact
    · exact atTop_le_cocompact
  exact (h.mono_left hend).congr (fun t => A.exactFree t v)

section Fit

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : LogMass.Cutoff}
  {d : Design c M} {V : CellReserve.Data x M ϑ}
  {scale price : ℝ} {C : ℕ → Op x.H}

local notation "edge(" e ")" => c.mass * M.edge e

/-- Supply the literal rounded-cut tests with the Wick shell sums. -/
theorem shellBoundaryTests_of_wickSeries (D : TrialShellBounds x.F.energy C scale price) (b : ℝ)
    (spatial : ∀ k ∈ coarseBoundaryShells D b,
      Commute (coarseBoundaryShell x C b k) (coarseSpatialCut x b))
    (rows : ∀ k ∈ coarseBoundaryShells D b, AnnularWickShellDecay x (coarseBoundaryShell x C b k)) :
    ShellBoundaryTests D b :=
  ⟨spatial, fun k hk => (rows k hk).decaysOnFree⟩

/-- If only the collision is represented by the Wick series, keep the ordinary part, hard
projection and both outer energy caps. -/
theorem shellBoundaryTests_of_orderedWickCollision
    (A : ℕ → MovingOrderedWaitShell x.H)
    (D : TrialShellBounds x.F.energy (fun k => (A k).interaction ((2 : ℝ)^k)) scale price)
    (b : ℝ)
    (spatial : ∀ k ∈ coarseBoundaryShells D b,
      Commute (coarseBoundaryShell x (fun k => (A k).interaction ((2 : ℝ)^k)) b k) (coarseSpatialCut x b))
    (hOrdinary : ∀ k ∈ coarseBoundaryShells D b,
      CellFrame.decaysOnFree x
        (((A k).strongGuard * (A k).massGate) * (A k).ordinary ((2 : ℝ)^k) *
          ((A k).massGate * (A k).strongGuard)))
    (hHard : ∀ k ∈ coarseBoundaryShells D b, ∀ t v,
      (A k).hardProjection (x.F.free t v) = x.F.free t ((A k).hardProjection v))
    (rows : ∀ k ∈ coarseBoundaryShells D b,
      AnnularWickShellDecay x ((A k).ordinaryWindow * (A k).collision * (A k).ordinaryWindow)) :
    ShellBoundaryTests D b := by
  refine ⟨spatial, fun k hk out v => ?_⟩
  let P := x.F.energy.P (Iic (32*b))
  let H := (A k).hardProjection
  let Q := (A k).ordinaryWindow * (A k).collision * (A k).ordinaryWindow
  have hC := (rows k hk).decaysOnFree out (H (P v))
  have hO := hOrdinary k hk out (P v)
  have hCH : Tendsto (fun t => H (Q (x.F.free t (H (P v))))) (times out) (𝓝 0) := by
    have h := (H.continuous.tendsto (0 : x.H.E)).comp hC
    rwa [map_zero] at h
  have hSum := hO.add hCH
  rw [add_zero] at hSum
  have hP := (P.continuous.tendsto (0 : x.H.E)).comp hSum
  rw [map_zero] at hP
  refine hP.congr fun t => ?_
  have hFree : P (x.F.free t v) = x.F.free t (P v) :=
    delayFreeCommutation_of_energyProjection x measurableSet_Iic t v
  simp only [Function.comp_apply, coarseBoundaryShell, MovingOrderedWaitShell.interaction,
    mul_apply_eq_comp, add_apply, ← hHard k hk, ← hFree, P, H, Q]

/-- Apply the Wick series at both physical fine-cell edges of the same ordered trial. The
fit, retained class, free reserve and polar completion are the registered ones. -/
theorem registeredOrderedTrial_annular_series_fit
    (A : ℕ → MovingOrderedWaitShell x.H)
    (D : TrialShellBounds x.F.energy (fun k => (A k).interaction ((2 : ℝ)^k)) scale price)
    {R : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower}
    (T : RegisteredShellFineTrial (d := d) (V := V) R D)
    (F : Fit d V) (hFlat : F.flat = T.joint) (j : ℕ) (m : Option ℕ)
    (sLower sUpper : ℝ)
    (spatial : ∀ e ∈ ({j, j+1} : Finset ℕ), ∀ k ∈ coarseBoundaryShells D edge(e),
      Commute (coarseBoundaryShell x (fun k => (A k).interaction ((2 : ℝ)^k)) edge(e) k)
        (coarseSpatialCut x edge(e)))
    (rows : ∀ e ∈ ({j, j+1} : Finset ℕ), ∀ k ∈ coarseBoundaryShells D edge(e),
      AnnularWickShellDecay x (coarseBoundaryShell x (fun k => (A k).interaction ((2 : ℝ)^k)) edge(e) k))
    (hMatch :
      let hl := shellBoundaryTests_of_wickSeries D edge(j) (spatial j (by simp)) (rows j (by simp))
      let hu := shellBoundaryTests_of_wickSeries D edge(j+1) (spatial (j+1) (by simp)) (rows (j+1) (by simp))
      let P := F.X * upperCountClass x V.blocks j m
      P * (installedUpperJointCut F edge(j+1) - (registeredShellBoundary D M (j+1) sUpper hu).cut) =
      P * (installedUpperJointCut F edge(j) - (registeredShellBoundary D M j sLower hl).cut))
    {massFloor high a : ℝ} (hm : M.B < massFloor) (hh : M.B < high)
    (hres : 1 ≤ V.blocks.Eres) (hTrial : TrialCellReserve F j m) (ha : a ∈ Ioo (0 : ℝ) 1)
    (hPolar :
      let X := fittedTrialWithoutReserve F j m
      let Z := fittedFreeWithoutReserve F j m
      let hX := fittedTrialWithoutReserve_projection F hres j m hTrial
      let hZ := fittedFreeWithoutReserve_projection F hres j m
      unitaryOp F.map * goodOverlap X Z hX hZ a = fittedPartial X Z hX hZ a) :
    ∃ B : RegisteredRoundedCell F j m,
      (let P := F.X * upperCountClass x V.blocks j m
       P * T.joint.P {p | max p.1 ‖p.2‖ ∈ Ico edge(j) edge(j+1)} =
         P * (B.upper.cut - B.lower.cut)) ∧
      ∀ (out : Bool) (v : x.H.E), registeredUpperFreeClass F j m v = v →
        Tendsto (fun t => freeTranslate x F.map t v - v) (times out) (𝓝 0) ∧
        Tendsto (fun t => freeTranslate x F.map.symm t v - v) (times out) (𝓝 0) := by
  let hl := shellBoundaryTests_of_wickSeries D edge(j) (spatial j (by simp)) (rows j (by simp))
  let hu := shellBoundaryTests_of_wickSeries D edge(j+1) (spatial (j+1) (by simp)) (rows (j+1) (by simp))
  let B := registeredShellRoundedCell D F j m sLower sUpper hl hu hMatch
  exact ⟨B, registeredAnnularRoundedCell_physicalEdges D F j m B T hFlat,
    registeredRounded_fit_tendsto F hm hh j m B hres hTrial ha hPolar⟩

end Fit

section Signed

variable {c : Constants} {x : Realized c} {ι : Type*} {l : Filter ι} [l.NeBot]
  {G H : Hilbert} (J : PhaseRealization l G x.H) (K : PhaseRealization l H x.H)

/-- The original forward and reverse phase charts compare the same retained compressed
shell against the Wick series at either edge. The finite comparisons and full-output tails
use those very charts. -/
theorem registeredAnnularSeries_signed
    {M : UpperMesh} {ϑ : LogMass.Cutoff} {d : Design c M} {V : CellReserve.Data x M ϑ}
    (F : Fit d V) (j : ℕ) (m : Option ℕ) (upper : Bool)
    {scale price : ℝ} {C : ℕ → Op x.H}
    (shells : TrialShellBounds x.F.energy C scale price)
    (k : coarseBoundaryShells shells (c.mass * M.edge (if upper then j+1 else j)))
    {count : ℕ} (W : Fin count → AnnularWickWindow)
    (T : ∀ i, (W i).Rows) (T' : ∀ i, (W i).reverse.Rows)
    (hT : ∀ i s d, ‖T i s d‖ ≤ (W i).rowBound)
    (hT' : ∀ i s d, ‖T' i s d‖ ≤ (W i).rowBound)
    (hAdj : ∀ i s d, (T i s d).adjoint = T' i s d)
    (hMatch : let P := F.X * upperCountClass x V.blocks j m
      (∑ i, (W i).applied x (T i) (hT i)) =
        P * coarseBoundaryShell x C (c.mass * M.edge (if upper then j+1 else j)) k * P.adjoint)
    (D D' : ℕ → Op x.H) (B : ℕ → G.E →L[ℂ] H.E) (B' : ℕ → H.E →L[ℂ] G.E)
    {N N' : ℝ} (hBound : ∀ n, ‖D n‖ ≤ N) (hBound' : ∀ n, ‖D' n‖ ≤ N')
    (hFinite : ∀ n, J.Intertwines K (D n) (B n))
    (hFinite' : ∀ n, K.Intertwines J (D' n) (B' n))
    (hTail : J.OutputTails (∑ i, (W i).applied x (T i) (hT i)) D)
    (hTail' : K.OutputTails (∑ i, (W i).reverse.applied x (T' i) (hT' i)) D') :
    let P := F.X * upperCountClass x V.blocks j m
    let A := P * coarseBoundaryShell x C (c.mass * M.edge (if upper then j+1 else j)) k * P.adjoint
    ∃ L : G.E →L[ℂ] H.E, ‖L‖ ≤ ‖A‖ ∧ J.Intertwines K A L ∧
      K.Intertwines J (∑ i, (W i).reverse.applied x (T' i) (hT' i)) L.adjoint ∧
      (∀ v, Tendsto (fun n => B n v) atTop (𝓝 (L v))) ∧
      (∀ w, Tendsto (fun n => B' n w) atTop (𝓝 (L.adjoint w))) := by
  have hReverse : (∑ i, (W i).applied x (T i) (hT i)).adjoint =
      ∑ i, (W i).reverse.applied x (T' i) (hT' i) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (W i).applied_adjoint (T i) (hT i) (T' i) (hT' i) (hAdj i)
  dsimp only at hMatch ⊢
  rw [← hMatch]
  rw [← hReverse] at hTail' ⊢
  exact J.exists_fullOutput_adjoint_intertwining K _ D B D' B'
    hBound hBound' hFinite hFinite' hTail hTail'

end Signed

end QG.Scalar.Integration
