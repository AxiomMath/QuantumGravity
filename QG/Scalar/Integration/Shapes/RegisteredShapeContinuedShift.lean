import QG.Scalar.Integration.Shapes.RegisteredShapeTranslate
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalRecoilMomentum

/-! A centre shift of the whole recoil field passes through the old
sections and the translating precut before physical restoration. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw ScalarModel.Null
open Canonical
open Canonical.BH.IdleLaw (Feed Opening RecoilSpace RecoilTransform)
open Canonical.SpatialInput (translate)
open QG.Scalar.Microscopic.PhysicalRecoilMomentum (shift modulation fourier_shift restore_add restore_wave_momentum)
open private shift_preserving shift_ae modulation_ae from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalRecoilMomentum
open private translate_wave from QG.Scalar.Integration.Shapes.RegisteredShapeTranslate

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

variable {c : Constants} {x : Realized c} {s : QG.ScalarModel.BH.IdleLaw.Setting}

private theorem recoilCentre_sub (q : Four) (Y : Space3) :
    q + (0,-Y) = (q.1,q.2 - Y) :=
  Prod.ext (add_zero q.1) (sub_eq_add_neg q.2 Y).symm

private theorem precut_apply_shift {H : Harmonics} {radial : ℝ → ℝ} {price : ℝ}
    {L : Finset Multiplet} (D : Precut.Data x H s radial price L)
    (Y : Space3) (u : RecoilSpace x.H) :
    D.apply (shift Y u) = shift Y (D.apply u) := by
  let T : RecoilTransform x.H := ⟨D.fourier, D.kernel⟩
  have hGuard : D.guarded (shift Y u) = shift Y (D.guarded u) := by
    apply Lp.ext
    filter_upwards [D.guarded_ae (shift Y u), shift_ae Y (D.guarded u), shift_ae Y u,
      (shift_preserving Y).quasiMeasurePreserving.ae_eq_comp (D.guarded_ae u)]
      with q hLeft hRight hShift hPull
    change D.guarded u (q + (0,Y)) = radial (q + (0,Y)).1 • u (q + (0,Y)) at hPull
    rw [hLeft, hRight, hShift, hPull, Prod.fst_add, add_zero]
  have hRetain (a : RecoilSpace x.H) :
      Precut.retainFourier s (modulation Y a) = modulation Y (Precut.retainFourier s a) := by
    apply Lp.ext
    filter_upwards [Precut.retainFourier_ae s (modulation Y a),
      modulation_ae Y (Precut.retainFourier s a), modulation_ae Y a, Precut.retainFourier_ae s a]
      with q hLeft hRight hMod hKeep
    rw [hLeft, hRight]
    by_cases h : q ∈ Precut.translatingWindow s
    · rw [indicator_of_mem h, hMod, hKeep, indicator_of_mem h]
    · rw [indicator_of_notMem h, hKeep, indicator_of_notMem h, smul_zero]
  have hUndo (a : RecoilSpace x.H) :
      T.fourier.symm (modulation Y a) = shift Y (T.fourier.symm a) := by
    apply T.fourier.injective
    rw [T.fourier.apply_symm_apply, fourier_shift, T.fourier.apply_symm_apply]
  have hFibre (a : RecoilSpace x.H) :
      D.fibre.compLp (shift Y a) = shift Y (D.fibre.compLp a) := by
    apply Lp.ext
    filter_upwards [D.fibre.coeFn_compLp (shift Y a), shift_ae Y (D.fibre.compLp a), shift_ae Y a,
      (shift_preserving Y).quasiMeasurePreserving.ae_eq_comp (D.fibre.coeFn_compLp a)]
      with q hLeft hRight hShift hPull
    change D.fibre.compLp a (q + (0,Y)) = D.fibre (a (q + (0,Y))) at hPull
    rw [hLeft, hRight, hShift, hPull]
  change D.fibre.compLp (T.fourier.symm (Precut.retainFourier s (T.fourier (D.guarded (shift Y u))))) =
    shift Y (D.fibre.compLp (T.fourier.symm (Precut.retainFourier s (T.fourier (D.guarded u)))))
  rw [hGuard, fourier_shift, hRetain, hUndo, hFibre]

private theorem translate_eq_restore (Y : Space3) (u : x.H.E) :
    translate x Y u = restore x 0 Y u := by
  apply QG.Scalar.Scattering.wave_extensionality x.F
  intro n
  filter_upwards [translate_wave x Y u n, restore_wave_momentum Y u n] with k hTranslate hRestore
  funext σ
  exact (congrFun hTranslate σ).trans (hRestore σ).symm

variable {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
    {B : QG.Canonical.BH.System w f J F} {P : Opening B s} {b : Radius} {cal : Body.Calibration b}
    (G : Feed cal P)

/-- Translating the centre of the whole input translates the continued
field by the same centre shift and the physical action on its fibre. -/
theorem fieldContinued_shift (v v' : x.H.E) (Y : Space3)
    (hWhole : ∀ᵐ q : Four ∂volume, G.whole v' q = G.whole v (q.1,q.2 - Y)) :
    ∀ (z : Slot) (e : PartnerFrame.Signs), ∀ᵐ q ∂P.frame.μ.prod (volume : Measure Four),
      QG.Canonical.BH.IdleLaw.fieldContinued G v' q.1 e z q.2 =
        translate x Y (QG.Canonical.BH.IdleLaw.fieldContinued G v q.1 e z (q.2.1,q.2.2 - Y)) := by
  obtain ⟨S, hCount, hDense⟩ := TopologicalSpace.exists_countable_dense x.H.E
  let : Countable S := hCount.to_subtype
  have hOld (i : Fin P.orient) : G.old i v' = shift (-Y) (G.old i v) := by
    apply Lp.ext
    filter_upwards [ae_all_iff.mpr (fun a : S => G.complementary i v' a),
      (shift_preserving (-Y)).quasiMeasurePreserving.ae
        (ae_all_iff.mpr (fun a : S => G.complementary i v a)),
      hWhole, shift_ae (-Y) (G.old i v)] with q hLeft hRight hInput hShift
    apply hDense.eq_of_inner_right ℂ
    intro a ha
    rw [hShift, hLeft ⟨a,ha⟩, hRight ⟨a,ha⟩, recoilCentre_sub q Y, hInput]
  have hPrecut : ∀ᵐ q : Four ∂volume, ∀ i,
      G.precut.apply (G.old i v') q = G.precut.apply (G.old i v) (q.1,q.2 - Y) := by
    apply ae_all_iff.mpr
    intro i
    rw [hOld i, precut_apply_shift]
    filter_upwards [shift_ae (-Y) (G.precut.apply (G.old i v))] with q hq
    simpa only [recoilCentre_sub] using hq
  intro z e
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := P.frame.μ)
    (ν := (volume : Measure Four))).ae hPrecut] with q hq
  have hTravel (l : Option P.partnerFrame.Index) :
      QG.Canonical.BH.IdleLaw.travelling G v' q.1 e z l q.2 =
        QG.Canonical.BH.IdleLaw.travelling G v q.1 e z l (q.2.1,q.2.2 - Y) := by
    unfold QG.Canonical.BH.IdleLaw.travelling
    exact Finset.sum_congr rfl fun i _ => by rw [hq i]
  simp only [QG.Canonical.BH.IdleLaw.fieldContinued, hTravel, translate_eq_restore, ← restore_add]
  rw [add_comm Y (q.2.2 - Y), sub_add_cancel]

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
