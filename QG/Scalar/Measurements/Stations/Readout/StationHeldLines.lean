import QG.Scalar.Measurements.Stations.QuantumFields.StationPatchScale
import QG.Scalar.Measurements.Stations.Readout.StationMarkFrame
import QG.Scalar.Geometry.Flow.Composition
import QG.Scalar.Measurements.NullFaces.Flux.PatchProfile

/-! The held Weyl lines are generators of the marked algebras on their own disks. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology
open QG.Boson QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares
open QG.Canonical.Stations QG.Canonical.MarkRead
open QG.Scalar.Geometry QG.Scalar.Fields

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {N : ℕ} {k : Scale N} {L : ℝ}
  {e : QG.Canonical.Background x} {χ : Test} {b : ℝ} {H : Harmonics}
  {S : History → Tangent} {P : Prior e χ b H}

private theorem field_eq_of_ae {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (he : f =ᵐ[volume] g) : w.W f = w.W g := by
  have hLimit : L2Limit atTop (fun _ : ℕ => f) g :=
    ⟨hg, Eventually.of_forall fun _ => hf,
      (ampLp_tendsto (fun _ : ℕ => hf) hg).mp
        (ampLp_congr hf hg he ▸ tendsto_const_nhds)⟩
  apply LinearIsometryEquiv.ext
  intro v
  exact tendsto_nhds_unique tendsto_const_nhds (w.strong _ _ hLimit v)

private theorem held_real_smul (θ : P.box) {t : ℝ} (hL : 0 < L) {F : Profile}
    (hF : completed (P.D θ.val).B F) (r : ℝ)
    (hrF : completed (P.D θ.val).B (r • F)) :
    held S P θ L t (r • F) =ᵐ[volume] r • held S P θ L t F := by
  let V := P.right θ.val θ.property
  let T := S [(P.z θ.val,t)]
  have hzero : completed (P.D θ.val).B (0 : Profile) := by
    simpa only [sub_self] using QG.Scalar.Laboratory.completed_sub_profiles hF hF
  have hVzero : V.f 0 =ᵐ[volume] (0 : Amp) := by
    simpa only [smul_zero, add_zero, neg_one_smul, neg_add_cancel] using
      V.realLinear 0 0 hzero hzero (-1)
  have hV : V.f (r • F) =ᵐ[volume] r • V.f F := by
    have he := V.realLinear F 0 hF hzero r
    filter_upwards [he, hVzero] with p hp hp₀
    simpa only [add_zero, Pi.add_apply, hp₀, Pi.zero_apply] using hp
  have hf := (V.norm F hF).1
  obtain ⟨M, hT⟩ := T.continuous.1
  have hTzero : T.direct 0 =ᵐ[volume] (0 : Amp) := by
    simpa only [smul_zero, add_zero, neg_one_smul, neg_add_cancel] using
      (hT 0 zero_amplitude).2.2 0 zero_amplitude (-1)
  have ht : T.direct (r • V.f F) =ᵐ[volume] r • T.direct (V.f F) := by
    have he := (hT _ hf).2.2 0 zero_amplitude r
    filter_upwards [he, hTzero] with p hp hp₀
    simpa only [add_zero, Pi.add_apply, hp₀, Pi.zero_apply] using hp
  have he := (boundedReal_congr ⟨M,hT⟩ (V.norm _ hrF).1 (line_valid hf r) hV).trans ht
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne').ae he]
    with p hp
  funext j
  change ((L ^ (3 / 2 : ℝ) : ℝ) : ℂ) * T.direct (V.f (r • F)) (L • p) j =
    (r • dilate L (T.direct (V.f F))) p j
  rw [hp]
  simp only [dilate, Pi.smul_apply, Complex.real_smul]
  ring

/-- Every real multiple of a held slot is a Weyl generator on its assigned disk. -/
theorem writer_held_line_mem_atMarkDisk (A : Slots P k) (θ : P.box) {t : ℝ} (hL : 0 < L)
    (i : k.Ports) (s : Bool) (r : ℝ) :
    unitaryOp (w.W (r • held S P θ L t (A.sample θ i s))) ∈
      atMarkDisk (w := w) (S := S) (θ := θ) (L := L) t i.2.2 := by
  let F := A.sample θ i s
  let V := P.right θ.val θ.property
  let T := S [(P.z θ.val,t)]
  have hF := (A.shape θ i s).1
  have hrF := station_patch_real_smul hF r
  obtain ⟨_, hT⟩ := T.continuous.1
  have hValid : Amplitude (held S P θ L t F) :=
    dilate_valid hL (hT _ (V.norm _ hF.1).1).1
  have hScaledValid : Amplitude (held S P θ L t (r • F)) :=
    dilate_valid hL (hT _ (V.norm _ hrF.1).1).1
  rw [← field_eq_of_ae hScaledValid (line_valid hValid r) (held_real_smul θ hL hF.1 r hrF.1)]
  intro U hU
  apply Commute.symm
  apply hU
  exact Or.inl ⟨r • F, hrF, rfl⟩

/-- Construct the marked frame with the given centre and the original held slots,
using their membership in the marked disk algebras. -/
theorem writer_markFrame_exists_of_slots (A : Slots P k) (θ : P.box) (t : ℝ)
    (a : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hBoundary : x.θ.boundary = a.boundary sectors basis) (hL : 0 < L)
    (hShift : Shift (fun i => held S P θ L t (A.sample θ i false))
      (fun i => held S P θ L t (A.sample θ i true)))
    (centre : Amp) (hCentre : Amplitude centre)
    (hPair : ∀ i s, (pairAmp (L • dilate L centre) (held S P θ L t (A.sample θ i s))).im = 0) :
    ∃ F : Frame w k L (fun i s => held S P θ L t (A.sample θ i s))
        (atMarkDisk (w := w) (S := S) (θ := θ) (L := L) t), F.centre = centre :=
  writer_markFrame_exists A θ t a sectors basis hBoundary hL hShift
    (fun i s r => writer_held_line_mem_atMarkDisk A θ hL i s r) centre hCentre hPair

end QG.Scalar.Measurements.Stations
