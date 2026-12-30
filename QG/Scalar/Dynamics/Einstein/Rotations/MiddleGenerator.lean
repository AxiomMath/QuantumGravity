import QG.Scalar.Dynamics.Einstein.Rotations.MiddleRemainder
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleTranslation
import QG.Scalar.Dynamics.Radiation.LocalEvolution.ClosingListBroadZeroCentre
import QG.Scalar.Dynamics.Radiation.LocalEvolution.SharpBroadInnerZero

/-! Both generator graphs of the actual installed local colour.
The comparison is on the entire moving column, after the number
compressions have been removed. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Radiation QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W}
    (Y : NewtonRows Z visible Ec δ a)

set_option quotPrecheck false in
local notation "Ec₀" => (completedSectors.fock c.hbar).energy
set_option quotPrecheck false in
local notation "CoreE" => movingEnergyCore Ec₀
set_option quotPrecheck false in
local notation "EndE" => Module.End ℂ CoreE

open private broad_toAmp_zero from QG.Scalar.Dynamics.Radiation.LocalEvolution.ClosingListBroadZeroCentre
open QG.Scalar.Geometry (xNorm_zero)

variable {L R D : ℕ → ℝ} {y : ℕ → Amp} {F : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c}

/-- The two physical generator graphs and the norm defect of the
finite contact sum, before cancellation in the moving frame. -/
def MiddleGenerator (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (F : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c) (l ρ : ℝ) (y : Amp) (v : CoreE) (ε : ℝ) : Prop :=
  v.1 ∈ ((base c).F.number.power 4).domain →
    ∀ (hl : 1 ≤ l) (hf : Amplitude (toAmp c y)) (b : Bool)
      (I : Finset ℕ), MiddleKeepTo w.d b ρ I →
    ∀ B : ℕ → EndE, (∀ i, BroadLowRow C w i hl hf (B i)) →
      let S := completedSectors.scaling l
      let U := (completedSectors.displacement (l • toAmp c y)).trans S
      ∃ x z : completedHilbert.E,
        Graph (F b).generator.operator (U v.1) x ∧
        Graph (F b).generator.operator (S v.1) z ∧
        ‖x - U (S.symm z) - U ((∑ i ∈ I, B i) v).1‖ ≤ 3*ε

include Y in
theorem middle_generator_of_bounds (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F)
    {v : ℕ → CoreE} {ρ ε : ℕ → ℝ} (hL : Tendsto L atTop atTop) (hy : BroadLabels c L y)
    {A : ℝ} (hA : 0 ≤ A)
    (hSmall : ∀ᶠ n in atTop, xNorm 1 (y n) ≤ A * openingRadius W 1 (L n))
    (hTail : ∀ᶠ n in atTop, MiddleExtreme cube Z.window (L n) (ρ n) (y n) (v n) (ε n))
    (hRem : ∀ P : BroadPureExtension cube Z.window, ∀ {q : ℕ → Amp}, BroadLabels c L q →
      ∀ {D : ℝ}, 0 ≤ D → (∀ᶠ n in atTop, xNorm 1 (q n) ≤ D * openingRadius W 1 (L n)) →
      ∀ᶠ n in atTop, ∀ b,
        let u := pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (q n)) (v n).1
        ∃ z, Tendsto (fun k => broadRemainder Y P 0 0 b false k u) atTop (𝓝 z) ∧
          ‖z‖ ≤ ε n) :
    ∀ᶠ n in atTop, MiddleGenerator cube Z.window F (L n) (ρ n) (y n) (v n) (ε n) := by
  obtain ⟨P⟩ := broad_pure_extension cube Z.window
  have hy₀ : BroadLabels c L 0 :=
    (broad_zero_labels c W hL 0 id tendsto_id 0 (fun _ => left_mem_uIcc)).1
  have hs₀ : ∀ᶠ n in atTop, xNorm 1 (0 : Amp) ≤ 0 * openingRadius W 1 (L n) :=
    Eventually.of_forall fun _ => by rw [xNorm_zero,zero_mul]
  filter_upwards [middle_translation_of_tail Y P (v := v) (ρ := ρ) (ε := ε) hy hTail,
    hRem P hy hA hSmall, hRem P hy₀ le_rfl hs₀] with n hRows hMove hBare
  intro hN hl hf b I hI B hB S U
  obtain ⟨u,w,hu,hw',hTail⟩ := hRows hN hl hf b I hI B hB
  obtain ⟨g,hg,hgN⟩ := hMove b
  obtain ⟨q,hq,hqN⟩ := hBare b
  have hZero : pulseLabFrame (base c) completedSectors (L n)
      (L n • toAmp c (0 : Amp)) = S := by
    rw [broad_toAmp_zero,smul_zero]
    change (completedSectors.displacement (0 : Amp)).trans S = S
    apply LinearIsometryEquiv.ext
    intro x
    change S (completedSectors.displacement 0 x) = S x
    rw [completedSectors.displacement_zero]
  simp only [Pi.zero_apply,hZero] at hq
  refine ⟨u+g,w+q,broad_inner_zero Y hF b _ _ ?_,broad_inner_zero Y hF b _ _ ?_,?_⟩
  · exact (hu.add hg).congr fun _ => sub_add_cancel _ _
  · exact (hw'.add hq).congr fun _ => sub_add_cancel _ _
  let p := ((∑ i ∈ I, B i) (v n)).1
  calc
    _ = ‖(u - U (S.symm w) - U p) + (g - U (S.symm q))‖ := by
      rw [map_add,map_add]
      congr 1
      abel
    _ ≤ ‖u - U (S.symm w) - U p‖ + (‖g‖ + ‖U (S.symm q)‖) :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
    _ ≤ ε n + (ε n + ε n) := by
      rw [U.norm_map,S.symm.norm_map]
      exact add_le_add hTail (add_le_add hgN hqN)
    _ = _ := by ring

include Y in
theorem middle_generator (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F)
    {v : ℕ → CoreE} (hδ : 0 < δ) (ha : 0 < a)
    (hL : Tendsto L atTop atTop) (hy : BroadLabels c L y)
    (hw : ∀ᶠ n in atTop, BroadInfrared (L n) (toAmp c (y n)))
    {A : ℝ} (hA : 0 ≤ A)
    (hSmall : ∀ᶠ n in atTop, xNorm 1 (y n) ≤ A * openingRadius W 1 (L n))
    (h : BroadInputs (base c) L R D (fun n => (v n).1)) :
    ∀ᶠ n in atTop, (v n).1 ∈ ((base c).F.number.power 4).domain →
      ∀ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (y n))) (b : Bool)
        (I : Finset ℕ), MiddleKept Z.window.d b (L n) I →
      ∀ B : ℕ → EndE, (∀ i, BroadLowRow cube Z.window i hl hf (B i)) →
        let S := completedSectors.scaling (L n)
        let U := (completedSectors.displacement (L n • toAmp c (y n))).trans S
        ∃ x z : completedHilbert.E,
          Graph (F b).generator.operator (U (v n).1) x ∧
          Graph (F b).generator.operator (S (v n).1) z ∧
          ‖x - U (S.symm z) - U ((∑ i ∈ I, B i) (v n)).1‖ ≤ 3*(L n^(-3 : ℝ)*D n) := by
  exact middle_generator_of_bounds Y hF (v := v) (ρ := fun n => L n^32)
    (ε := fun n => L n^(-3:ℝ)*D n) hL hy hA hSmall
    (BroadInputs.extreme cube Z.window (v := v) hL hy hw h)
    (fun P _ hq _ hD hd => middle_remainder Y P hδ ha hL hq h hD hd (by norm_num))

end QG.Scalar.Dynamics.Einstein
