import QG.Scalar.Dynamics.Einstein.Opening.OpeningSquareMatch
import QG.Scalar.Fields.Newton.Profiles.NewtonColourPosition
import QG.Scalar.Integration.LocalTests.RegisteredRawColours

/-! Agreement of the two installed interiors on the clipped small square window. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Recognition Scattering Fields QG.Spectral
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries (FromRows Position difference interior commonTerm)
open QG.Scalar.Integration.RegisteredSubtraction (band middle middle_project)
open Canonical.RadialDelay (Windows)
open Scattering.RadialRegistration (base)
open private outerSubtractionObservable from QG.Scalar.Fields.Returns.Closing.RareReturnOuterSubtractionGuard
open private guard guard_count from QG.Scalar.Integration.LocalTests.RegisteredColourInterior
open private colourGuard_event from QG.Scalar.Fields.Newton.Profiles.NewtonColourPosition
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private wickVertexDyadic_observable_event_comp from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowSector

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096

/-- At a common clipped position test with sufficiently small full square
transfer, the installed interiors agree after energy compression. -/
theorem opening_square_match_interior {c : Constants} {N j₀ visible first : ℕ}
    {η Ec δ a B₀ : ℝ} {W : Windows} {cube : WickVertexCubeFamily N}
    {Z : Choice c cube 25 η j₀ W} (Y : NewtonRows Z visible Ec δ a)
    (hδ : 0 < δ) (ha : 0 < a) (hW : TrialOnsets W) {s : Schedule}
    {near : ℕ → Op completedHilbert} {T₀ Tg : Bool → ℕ → Op completedHilbert}
    {U₀ Ug : Unitary completedHilbert completedHilbert}
    (installed₀ : FromRows c s visible first (fun k => W.stage (r k)) Y.K (Y.A false) near T₀ 1 B₀ U₀)
    (installedg : FromRows c s visible first (fun k => W.stage (r k)) Y.K (Y.A true) near Tg 1 B₀ Ug)
    (hNear : Position c first near) :
    ∀ᶠ j : ℕ in atTop, ∀ (_ : first ≤ j),
      let Q : Op completedHilbert := (base c).F.energy.P (Icc 0 (64*(c.mass*r j)))
      let B := Q * near j * Q
      let Sq := (relativeEntry_countSquareEnergy c.hbar).spectral completedSectors
      let T := (W.stage (r j) : ℝ)^(-11/16 : ℝ)
      ∀ {w : ℝ}, 0 < w → w ≤ T/2 →
        (∀ {s t : Set ℝ}, MeasurableSet s → MeasurableSet t →
          (∀ x ∈ s, ∀ y ∈ t, w ≤ |x - y|) → (Sq.P s).comp (B.comp (Sq.P t)) = 0) →
        ∀ (i : Bool) (n : ℕ) (x : completedHilbert.E), finiteCount (base c) n x →
          Q x = x → Sq.P (Iic (T/2)) x = x →
          Q (interior c visible (fun k => W.stage (r k)) near (T₀ i) j x) =
            Q (interior c visible (fun k => W.stage (r k)) near (Tg i) j x) := by
  filter_upwards [opening_square_match Y hδ ha hW] with j hMatch
  intro hj Q B Sq T w _hw hwHalf hTransfer i n x hCount hxQ hxSq
  let stage := fun k => W.stage (r k)
  let E : Spectrum completedHilbert := (base c).F.energy
  let D := 64*(c.mass*r j)
  let P := E.P (Iic D)
  let G := guard c visible stage j
  let M := middle c visible stage j
  let A := relativeEntry_countSquareEnergy c.hbar
  let Sg := outerSubtractionObservable c visible (r j) ((stage j : ℝ)^(-(3/4) : ℝ))
  have hMdecomp (v : completedHilbert.E) : M v = G (E.P (band c j) v) := by
    change outerSubtractionProjection completedSectors c visible (r j) ((stage j : ℝ)^(-3/4 : ℝ))
      (E.P (band c j) v) = _
    rw [neg_div]
    rfl
  have hQG : Function.Commute Q G := fun v =>
    DFunLike.congr_fun (colourGuard_event c visible stage j (I := Icc 0 D) measurableSet_Icc).eq.symm v
  have hSqG {I : Set ℝ} (hI : MeasurableSet I) (v : completedHilbert.E) :
      Sq.P I (G v) = G (Sq.P I v) := by
    have h := (shell_commute completedSectors A Sg hI (measurableSet_singleton (1 : ℝ))).eq
    change Sq.P I * G = G * Sq.P I at h
    exact DFunLike.congr_fun h v
  have hSqM {I : Set ℝ} (hI : MeasurableSet I) (v : completedHilbert.E) :
      Sq.P I (M v) = M (Sq.P I v) := by
    have h := wickVertexDyadic_observable_event_comp completedSectors A (ShellObservable.charge c.hbar)
      hI (measurable_fst (show MeasurableSet (band c j) from measurableSet_Icc))
    change (Sq.P I).comp (E.P (band c j)) = (E.P (band c j)).comp (Sq.P I) at h
    have hComm : Sq.P I (E.P (band c j) v) = E.P (band c j) (Sq.P I v) :=
      DFunLike.congr_fun h v
    rw [hMdecomp v, hSqG hI, hComm, ← hMdecomp]
  have hSub : band c j ⊆ Icc 0 D := by
    have hMass := mass_pos c
    have hRadius : 0 < r j := by unfold r; positivity
    apply Icc_subset_Icc
    · positivity
    · dsimp only [D]
      nlinarith only [mul_pos hMass hRadius]
  have hQM (v : completedHilbert.E) : Q (M v) = M v := by
    rw [hMdecomp v, hQG (E.P (band c j) v)]
    exact congrArg G (outer_projection_of_subset E measurableSet_Icc measurableSet_Icc hSub v)
  have hPM (v : completedHilbert.E) : P (M v) = M v := calc
    _ = P (Q (M v)) := congrArg P (hQM v).symm
    _ = Q (M v) := outer_projection_of_subset E measurableSet_Icc measurableSet_Iic
      (fun _ h => h.2) (M v)
    _ = M v := hQM v
  have hMself : IsSelfAdjoint M := (middle_project c visible stage j).1
  have hMQ (v : completedHilbert.E) : M (Q v) = M v := by
    have h : Q * M = M := ContinuousLinearMap.ext hQM
    have hAdj : M * Q = M := by
      have hQself : IsSelfAdjoint Q := E.symm _ measurableSet_Icc
      simpa only [star_mul, hQself.star_eq, hMself.star_eq] using congrArg star h
    exact DFunLike.congr_fun hAdj v
  have hMP (v : completedHilbert.E) : M (P v) = M v := by
    have h : P * M = M := ContinuousLinearMap.ext hPM
    have hAdj : M * P = M := by
      have hPself : IsSelfAdjoint P := E.symm _ measurableSet_Iic
      simpa only [star_mul, hPself.star_eq, hMself.star_eq] using congrArg star h
    exact DFunLike.congr_fun hAdj v
  let y := B (G x)
  have hGQ : Q (G x) = G x := (hQG x).trans (congrArg G hxQ)
  have hyCount : finiteCount (base c) n y :=
    (newton_colour_position_bound hNear hj).2 n _ (guard_count c visible stage j hCount)
  have hGhalf : Sq.P (Iic (T/2)) (G x) = G x :=
    (hSqG measurableSet_Iic x).trans (congrArg G hxSq)
  have hSep (b : ℝ) (hb : b ∈ (Iic T)ᶜ) (d : ℝ) (hd : d ∈ Iic (T/2)) :
      w ≤ |b - d| := by
    have hb' : T < b := lt_of_not_ge hb
    have hd' : d ≤ T/2 := hd
    exact (show w ≤ b-d by linarith only [hb', hd', hwHalf]).trans (le_abs_self _)
  have hZero := DFunLike.congr_fun
    (hTransfer measurableSet_Iic.compl measurableSet_Iic hSep) (G x)
  change Sq.P (Iic T)ᶜ (B (Sq.P (Iic (T/2)) (G x))) = 0 at hZero
  rw [hGhalf] at hZero
  change Sq.P (Iic T)ᶜ y = 0 at hZero
  have hySq : Sq.P (Iic T) y = y := by
    simpa only [hZero, add_zero] using outer_projection_compl Sq (D := Iic T) measurableSet_Iic y
  have hMySq : Sq.P (Iic T) (M y) = M y :=
    (hSqM measurableSet_Iic y).trans (congrArg M hySq)
  have hRow : P (Y.A false i n j (M y)) = P (Y.A true i n j (M y)) := by
    have h := hMatch i n (M y) hMySq
    change P (Y.A false i n j (P (M y))) = P (Y.A true i n j (P (M y))) at h
    rwa [hPM] at h
  have hRead₀ := installed₀.read i j hj n y hyCount
  have hReadg := installedg.read i j hj n y hyCount
  let hidden := ∑' k, if visible ≤ k then commonTerm c visible stage (Y.K i) n k (M y) else 0
  have hDiff : difference c visible stage (T₀ i) j y = difference c visible stage (Tg i) j y := by
    change difference c visible stage (T₀ i) j y =
      M (Y.A false i n j (M y) - hidden) at hRead₀
    change difference c visible stage (Tg i) j y =
      M (Y.A true i n j (M y) - hidden) at hReadg
    rw [hRead₀, hReadg, map_sub, map_sub]
    exact congrArg (fun v : completedHilbert.E => v - M hidden)
      ((hMP _).symm.trans ((congrArg M hRow).trans (hMP _)))
  have hInput (L : ℕ → Op completedHilbert) :
      difference c visible stage L j (near j (G x)) = difference c visible stage L j y := by
    change M (L j (M (near j (G x)))) = M (L j (M (Q (near j (Q (G x))))))
    rw [hGQ, hMQ]
  change Q (G (near j (difference c visible stage (T₀ i) j (near j (G x))))) =
    Q (G (near j (difference c visible stage (Tg i) j (near j (G x)))))
  rw [hInput (T₀ i), hInput (Tg i), hDiff]

end QG.Scalar.Dynamics.Einstein
