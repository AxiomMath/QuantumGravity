import QG.Scalar.Measurements.Stations.Readout.StationHeldLines
import QG.Scalar.Measurements.Stations.Readout.StationMarkTransport

/-! The physical transport commutes with the selected finite row mixing. -/

noncomputable section

open Filter MeasureTheory
open QG.Boson QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares
open QG.Canonical.Stations QG.Canonical.StationRows
open QG.Scalar.Geometry QG.Scalar.Fields

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private held_real_smul from QG.Scalar.Measurements.Stations.Readout.StationHeldLines

variable {c : Constants} {x : Realized c} {N : ℕ} {k : Scale N} {L : ℝ}
  {e : QG.Canonical.Background x} {χ : Test} {b : ℝ} {H : Harmonics}
  {S : History → Tangent} {P : Prior e χ b H}

private theorem held_real_affine (θ : P.box) {t : ℝ} (hL : 0 < L)
    {F G : Profile} (hF : completed (P.D θ.val).B F) (hG : completed (P.D θ.val).B G)
    (r : ℝ) (hSum : completed (P.D θ.val).B (r • F + G)) :
    held S P θ L t (r • F + G) =ᵐ[volume] r • held S P θ L t F + held S P θ L t G := by
  let V := P.right θ.val θ.property
  let T := S [(P.z θ.val,t)]
  have hf := (V.norm _ hF).1
  have hg := (V.norm _ hG).1
  obtain ⟨M, hT⟩ := T.continuous.1
  have hV := V.realLinear F G hF hG r
  have hLinear := (hT (V.f F) hf).2.2 (V.f G) hg r
  have he := (boundedReal_congr ⟨M, hT⟩ (V.norm _ hSum).1
    (amplitude_add (line_valid hf r) hg) hV).trans hLinear
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne').ae he]
    with p hp
  funext j
  change ((L ^ (3 / 2 : ℝ) : ℝ) : ℂ) * T.direct (V.f (r • F + G)) (L • p) j =
    (r • dilate L (T.direct (V.f F)) + dilate L (T.direct (V.f G))) p j
  rw [hp]
  simp only [dilate, Pi.add_apply, Pi.smul_apply, Complex.real_smul]
  ring

/-- The actual held axes have the writer's selected rows at every date. -/
theorem writer_held_selectedAxes (A : Slots P k) (θ : P.box) (hL : 0 < L) (t : ℝ)
    (i : k.Ports) (s : Bool) :
    held S P θ L t (A.sample θ i s) =ᵐ[volume]
      A.layout.selected (fun j => held S P θ L t (A.rowSample θ j s)) i := by
  classical
  let F (r : Fin A.layout.rows) := A.rowSample θ ((r,i.1.2),i.2) s
  let a (r : Fin A.layout.rows) := A.layout.mixing i.2.1 i.2.2 r (A.layout.select i.1.1)
  have hF (r : Fin A.layout.rows) := (A.rowShape θ ((r,i.1.2),i.2) s).1
  have hSample := (A.shape θ i s).1.1
  have hZero : completed (P.D θ.val).B (0 : Profile) := by
    simpa only [sub_self] using QG.Scalar.Laboratory.completed_sub_profiles hSample hSample
  have hHeldZero : held S P θ L t (0 : Profile) =ᵐ[volume] (0 : Amp) := by
    simpa only [zero_smul] using
      (held_real_smul (S := S) (t := t) θ hL hSample 0 (by simpa only [zero_smul] using hZero))
  have hSum (J : Finset (Fin A.layout.rows)) :
      completed (P.D θ.val).B (∑ r ∈ J, a r • F r) ∧
      held S P θ L t (∑ r ∈ J, a r • F r) =ᵐ[volume]
        ∑ r ∈ J, a r • held S P θ L t (F r) := by
    induction J using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using And.intro hZero hHeldZero
    | @insert j J hj ih =>
        simp only [Finset.sum_insert hj]
        have hjScaled := (station_patch_real_smul (hF j) (a j)).1
        have hNeg := QG.Scalar.Laboratory.completed_sub_profiles hZero ih.1
        have hTotal : completed (P.D θ.val).B (a j • F j + ∑ r ∈ J, a r • F r) := by
          simpa only [zero_sub, sub_neg_eq_add] using
            QG.Scalar.Laboratory.completed_sub_profiles hjScaled hNeg
        exact ⟨hTotal, (held_real_affine θ hL (hF j).1 ih.1 (a j) hTotal).trans
          (EventuallyEq.rfl.add ih.2)⟩
  rw [A.mixed θ i s]
  exact (hSum Finset.univ).2

end QG.Scalar.Measurements.Stations
