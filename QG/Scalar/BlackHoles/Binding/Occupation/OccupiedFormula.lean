import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedReleaseAxes

/-! Recover the signed old Fourier column in the two assigned product rows. -/

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.MovingProduct (Cell Old)
open QG.Canonical.ReleasedColumn (JointIndex workingFrequencies)
open scoped Classical

namespace QG.Scalar.Binding.OccupiedFormula

open GlobalTableSpectrum (floor)
open MovingDigitSupply (digits digits_pos)
open OccupiedAnalysis (Ordered bandAxes analyse analyse_apply)
open OccupiedReleaseAxes (reserveCoordinates)
open OccupiedStopped (StoppedRows CoefficientsMeasurable lineInput)
open OccupiedFourier (signedTransform)
open OccupiedExtract (MeasureAxis embed)
open OccupiedSection (sectionMap section_ae)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {J : ℝ} {F : Barrier} {B : Canonical.BH.System w f J F}
    (I : Canonical.BH.Inputs B)
    (common : ∀ R, (I.released.placement R).labelMeasure =
      (I.released.placement (r 0)).labelMeasure)
    {n : ℕ} (G : Ordered x.H (I.released.placement (r 0)).labelMeasure n)
    {b : Radius} {p : Body.Calibration b} {C τ : ℝ}
    (D : OccupiedReserve x p n C τ) (K : FixedCompression.Completion D.fixed f)
    (hC : 0 < C) (hτ : τ ∈ Ioc (0 : ℝ) (1 / 2048))
    {Q : ℕ → Op x.H} {O : Canonical.LateRanges.OldImage (FixedCompression.assignment D.fixed K) Q}
    (L : Old O (OccupiedReserve.product D K hC hτ) B.clock)

local notation "A₀" => OccupiedReserve.product D K hC hτ
local notation "M₀" => FixedCompression.assignment D.fixed K
local notation "base" => (volume : Measure (ℝ × Space3))

/-- The actual assigned coefficient read at its own dyad, before
restoring the phase. -/
def piece (a : Cell) (u : (B.clock.H a.dyad).E) (z : ℝ × Space3) :
    Lp x.H.E 2 (MeasureAxis I a.dyad) :=
  (reserveCoordinates I common G D K hC hτ (r a.dyad)).fibre a
    (((A₀).row a).product.fibre (L.analyse a u) z.1 z.2)

private theorem active_self (j : ℕ) : active (r j) j := by
  have h := OccupiedAnalysis.positive j
  exact ⟨by linarith, by linarith⟩

private theorem empty_piece (a : Cell) (ha : ¬a.band.Nonempty) (u : (B.clock.H a.dyad).E)
    (z : ℝ × Space3) : piece I common G D K hC hτ L a u z = 0 := by
  have he : ¬MovingReleaseFibre.eligible (M₀) (r a.dyad) a := fun h => ha h.2.2
  rw [piece, MovingReleaseFibre.Complement.fibre, dite_eq_right he, zero_apply]

variable [hfinite : ∀ j, SFinite (I.released.placement (r j)).labelMeasure]
    (rows : StoppedRows I)
    (hm : ∀ j hj hr side, CoefficientsMeasurable I rows j hj hr side)
    (hL : ∀ a u, L.analyse a u =
      D.fromState K hC hτ a
        (analyse I common G b rows hm a u))

include hfinite hL

/-- On every retained cell the extension and its adjoint are computed
on exactly the same section, including the actual travelling projection. -/
theorem piece_ae (a : Cell) (hj : B.clock.s.floor ≤ a.dyad) (hr : 0 < r a.dyad)
    (ha : floor n ≤ a.scaleIndex ∧ a.band.Nonempty) (u : (B.clock.H a.dyad).E) :
    ∀ᵐ z ∂base,
      let V := embed I a.dyad ((bandAxes I common G (r a.dyad) a ha).read a.parity)
      let y := signedTransform I a.dyad rows hj hr (hm _ hj hr) a.positive u
      piece I common G D K hC hτ L a u z =
        V (V.adjoint (sectionMap I a.dyad a b.b y z)) := by
  let W := (bandAxes I common G (r a.dyad) a ha).read a.parity
  let y := signedTransform I a.dyad rows hj hr (hm _ hj hr) a.positive u
  filter_upwards [OccupiedExtract.coefficient_ae I a.dyad W b.b a (floor n)
    (digits_pos a.scaleIndex) ha.1 ha.2 y,
    OccupiedReleaseAxes.fibre_ae I common G D K hC hτ _ a (active_self _) ha
      (analyse I common G b rows hm a u)] with z hz hf
  dsimp only
  rw [piece, hL, hf, analyse_apply I common G b rows hm a hj hr ha u]
  exact congrArg (embed I a.dyad W) hz

/-- Recover the screened field on a whole frequency cell, including
the clipped final interval and the empty cells above it. -/
theorem cell (a : Cell) (hj : B.clock.s.floor ≤ a.dyad) (hr : 0 < r a.dyad)
    (hfirst : floor n ≤ a.scaleIndex) (u : (B.clock.H a.dyad).E) :
    ∀ᵐ z ∂base, ∀ᵐ e ∂MeasureAxis I a.dyad,
      (if e.1.1.1 = a.dyad ∧ a.good z.1 e.2 then
        (I.released.placement (r a.dyad)).residual.right.pull (OccupiedTravel.cut x a z.1 z.2)
          (signedTransform I a.dyad rows hj hr (hm _ hj hr) a.positive u (e.1,z.1,e.2,z.2))
      else 0) =
        ∑ p : Bool, a.phase b.b z.1 • piece I common G D K hC hτ L {a with parity := p} u z e := by
  let y := signedTransform I a.dyad rows hj hr (hm _ hj hr) a.positive u
  let Y (p : Bool) := piece I common G D K hC hτ L {a with parity := p} u
  by_cases hband : a.band.Nonempty
  · have ha : floor n ≤ a.scaleIndex ∧ a.band.Nonempty := ⟨hfirst,hband⟩
    let V := bandAxes I common G (r a.dyad) a ha
    filter_upwards [piece_ae I common G D K hC hτ L rows hm hL {a with parity := false} hj hr ha u,
      piece_ae I common G D K hC hτ L rows hm hL {a with parity := true} hj hr ha u,
      OccupiedReleaseAxes.reconstruct I a.dyad a b.b rfl y V,
      section_ae I a.dyad a b.b rfl y] with z h₀ h₁ hrec hval
    have h : Y false z + Y true z = sectionMap I a.dyad a b.b y z :=
      (congrArg₂ (· + ·) h₀ h₁).trans hrec
    have hsum := Lp.coeFn_add (Y false z) (Y true z)
    rw [h] at hsum
    filter_upwards [hsum, hval] with e he hv
    rw [Fintype.sum_bool, add_comm, ← smul_add]
    exact hv.symm.trans (congrArg (a.phase b.b z.1 • ·) he)
  · apply ae_of_all
    intro z
    have hzero (p : Bool) : ∀ᵐ e ∂MeasureAxis I a.dyad, Y p z e = 0 := by
      unfold Y
      rw [empty_piece I common G D K hC hτ L {a with parity := p} hband]
      exact Lp.coeFn_zero _ _ _
    filter_upwards [ae_all_iff.mpr hzero] with e he
    have hg : ¬(e.1.1.1 = a.dyad ∧ a.good z.1 e.2) := fun h => hband ⟨_, h.2.1⟩
    rw [ite_eq_right hg]
    exact (Finset.sum_eq_zero fun p _ => (congrArg (a.phase b.b z.1 • ·) (he p)).trans (smul_zero _)).symm

/-- The equality event for the original product. No representatives
are changed in either evaluation. -/
def matchesAt (j : ℕ) (hj : B.clock.s.floor ≤ j) (hr : 0 < r j) (side : Bool)
    (u : (B.clock.H j).E) (e : JointIndex) : Prop :=
  let E := I.released.placement (r j)
  let z := I.released.fourier (r j) side (lineInput I rows j hj hr side (hm j hj hr side) u)
  (if e.1.1.1 = j ∧ workingFrequencies j e.2.1 e.2.2.1 then
    E.residual.right.pull (OccupiedTravel.cut x (Cell.fromRead e.1 e.2.2.1 side false)
      e.2.1 e.2.2.2) (z e)
   else 0) =
  ∑ parity : Bool,
    let a := Cell.fromRead e.1 e.2.2.1 side parity
    if ha : a.dyad = j then
      let coeff := L.analyse a (ha.symm ▸ u)
      a.phase b.b e.2.1 • (reserveCoordinates I common G D K hC hτ (r j)).fibre a
        (((A₀).row a).product.fibre coeff e.2.1 e.2.2.2) (e.1, e.2.2.1)
    else 0

/-- Select the actual label-dependent cell after simultaneous a.e.
reconstruction of the countably many mesh intervals on the stated dyad. -/
theorem reserve_iterated (hfloor : 5 * ((floor n : ℝ) + 1 / 2) ^ 4 ≤ r B.clock.s.floor)
    (j : ℕ) (hj : B.clock.s.floor ≤ j) (hr : 0 < r j) (side : Bool) (u : (B.clock.H j).E) :
    ∀ᵐ z ∂base, ∀ᵐ e ∂MeasureAxis I j,
      matchesAt I common G D K hC hτ L rows hm j hj hr side u (e.1, z.1, e.2, z.2) := by
  have h := ae_all_iff.mpr fun i : ℕ =>
    cell I common G D K hC hτ L rows hm hL ⟨j,side,false,i⟩ hj hr
      (OccupiedAnalysis.scale (B := B) (n := n) hfloor ⟨j,side,false,i⟩ hj) u
  filter_upwards [h] with z hz
  filter_upwards [ae_all_iff.mpr hz] with e he
  unfold matchesAt
  dsimp only
  by_cases hq : e.1.1.1 = j
  · subst j
    let a := Cell.fromRead e.1 e.2 side false
    have hc := he (Canonical.MovingProduct.indexAt e.1.1.1 e.2)
    have hgood : workingFrequencies e.1.1.1 z.1 e.2 ↔ a.good z.1 e.2 :=
      ⟨fun h => MovingMesh.fromRead_good side false h, fun h => h.2⟩
    simp only [OccupiedFourier.signedTransform_full] at hc
    simp only [hgood, Cell.fromRead]
    refine hc.trans (Finset.sum_congr rfl ?_)
    intro parity _
    simp only [↓reduceDIte]
    rfl
  · have hd (p : Bool) : (Cell.fromRead e.1 e.2 side p).dyad ≠ j := hq
    simp only [hq, false_and, ite_false, dite_eq_right (hd _), Finset.sum_const_zero]

/-- Reverse the measure reordering when the joint representative
equality event is null measurable on the original product. -/
theorem joint (hfloor : 5 * ((floor n : ℝ) + 1 / 2) ^ 4 ≤ r B.clock.s.floor)
    (j : ℕ) (hj : B.clock.s.floor ≤ j) (hr : 0 < r j) (side : Bool) (u : (B.clock.H j).E)
    (hmeas : NullMeasurableSet {e | matchesAt I common G D K hC hτ L rows hm j hj hr side u e}
      (OccupiedFourier.JointMeasure I j)) :
    ∀ᵐ e ∂OccupiedFourier.JointMeasure I j,
      matchesAt I common G D K hC hτ L rows hm j hj hr side u e :=
  (OccupiedReindex.ae_joint_iff _ hmeas).mpr
    (reserve_iterated I common G D K hC hτ L rows hm hL hfloor j hj hr side u)

end QG.Scalar.Binding.OccupiedFormula

namespace QG.Scalar.Binding.OccupiedFormula

open GlobalTableSpectrum (floor)
open OccupiedAnalysis (Ordered)
open OccupiedReleaseAxes (coordinates)
open OccupiedExtract (MeasureAxis)

set_option maxHeartbeats 1200000
open OccupiedStopped (StoppedRows CoefficientsMeasurable lineInput)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {J : ℝ} {F : Barrier} {B : Canonical.BH.System w f J F}
    {b : Radius} {p : Body.Calibration b} {n : ℕ} {C τ : ℝ}

variable (I : Canonical.BH.Inputs B)
    (same : ∀ R, (I.released.placement R).labelMeasure =
      (I.released.placement (r 0)).labelMeasure)
    (G : Ordered x.H (I.released.placement (r 0)).labelMeasure n)
    (D : BindingReserveInputs.Data x p n C τ)
    (K : FixedCompression.Completion D.fixed f)
    (hC : 0 < C) (hτ : τ ∈ Ioc (0 : ℝ) (1 / 2048))

local notation "M₀" => FixedCompression.assignment D.fixed K
local notation "A₀" => MovingReserveInstall.assignedProduct x D.supply D.charts D.enclosure K hC hτ

/-- Reconstruct the screened Fourier read on the original assigned product. -/
theorem iterated
    {Q : ℕ → Op x.H} {O : Canonical.LateRanges.OldImage M₀ Q}
    (L : Old O A₀ B.clock)
    [∀ j, SFinite (I.released.placement (r j)).labelMeasure]
    (rows : StoppedRows I)
    (hm : ∀ j hj hr side, CoefficientsMeasurable I rows j hj hr side)
    (hL : ∀ a u, L.analyse a u =
      MovingRowSet.fromState (M := M₀) D.supply D.charts a
        (OccupiedAnalysis.analyse I same G b rows hm a u))
    (hfloor : 5 * ((floor n : ℝ) + 1 / 2) ^ 4 ≤ r B.clock.s.floor)
    (j : ℕ) (hj : B.clock.s.floor ≤ j) (hr : 0 < r j) (side : Bool) (u : (B.clock.H j).E) :
    ∀ᵐ z ∂(volume : Measure (ℝ × Space3)), ∀ᵐ e ∂MeasureAxis I j,
      let q : JointIndex := (e.1, z.1, e.2, z.2)
      let E := I.released.placement (r j)
      let v := I.released.fourier (r j) side (lineInput I rows j hj hr side (hm j hj hr side) u)
      (if q.1.1.1 = j ∧ workingFrequencies j q.2.1 q.2.2.1 then
        E.residual.right.pull (OccupiedTravel.cut x (Cell.fromRead q.1 q.2.2.1 side false)
          q.2.1 q.2.2.2) (v q)
       else 0) =
      ∑ parity : Bool,
        let a := Cell.fromRead q.1 q.2.2.1 side parity
        if ha : a.dyad = j then
          let coeff := L.analyse a (ha.symm ▸ u)
          a.phase b.b q.2.1 • (coordinates I same G D K hC hτ (r j)).fibre a
            (((A₀).row a).product.fibre coeff q.2.1 q.2.2.2) (q.1, q.2.2.1)
        else 0 :=
  reserve_iterated I same G (OccupiedReserve.original D) K hC hτ
    (Q := Q) (O := O) L rows hm
    (fun a u => (hL a u).trans (OccupiedReserve.original_fromState D K hC hτ a _).symm)
    hfloor j hj hr side u

end QG.Scalar.Binding.OccupiedFormula
