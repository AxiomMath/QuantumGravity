import QG.Scalar.Geometry.Radial.Regularity.RadialEntranceProjectedRate
import QG.Scalar.Geometry.ForwardRates.ForwardPhaseReadout
import QG.Scalar.Fields.Probes.Moments.ResponseClassical

/-! Differentiate the actual entrance-velocity reading using weak physical
time derivatives and strong entrance derivatives of the same ADM rows. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.RegularFlow

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- The strong native entrance derivatives close the Hamiltonian
velocity derivative once the literal slab time slopes are identified
under continuous linear tests of their physical rows. -/
theorem radial_entrance_reading_of_tested_rows
    (A : Canonical.BH.Continuation g J) (t : ℝ) {w : Amp} (hw : SmoothEnergy w)
    (hTime : ∀ᶠ z in 𝓝 (0 : ℝ), ∀ (i : RadialEnergySlot 0) (W : RadialLinearL2 →L[ℝ] ℝ),
      HasDerivAt (fun r => W (radialRawProfileCLM i
        (coordinates 0 (A.flow t r (A.y t + z • w)))))
        (W (radialEntranceProjectedRow (radialEntranceNativeL2Row A t w z) i.1.2 i.2)) t)
    (v : Label) :
    HasDerivAt (fun z : ℝ => deriv (fun r : ℝ =>
      ell units (amplitude 1 v) (A.flow t r (A.y t + z • w))) t)
      (ell units (amplitude 1 v) (radialSignedGenerator A t w)) 0 := by
  let L := QG.Scalar.Fields.ellPhase units v
  let F (z r : ℝ) := A.flow t r (A.y t + z • w)
  let V (z : ℝ) (i : RadialEnergySlot 0) :=
    radialEntranceProjectedRow (radialEntranceNativeL2Row A t w z) i.1.2 i.2
  let E := radialSignedGenerator A t w
  obtain ⟨W,hW⟩ := radial_forward_phase_reading 0 L
  obtain ⟨_,hParameter⟩ := radial_entrance_canonical_rows_hasDerivAt A t w hw
  have hSmoothE := (radial_signed_generator_spec A t hw).1
  have hD : HasDerivAt (fun z => ∑ i, W i (V z i))
      (∑ i, W i (radialRawProfileCLM i (coordinates 0 E))) 0 :=
    HasDerivAt.fun_sum fun i _ => (W i).hasFDerivAt.comp_hasDerivAt 0 (hParameter i)
  have hE := hW _ (coordinates_mem_freeSpace_of_order (hSmoothE 0))
  rw [← hE, QG.Scalar.Fields.ellPhase_coordinates units v (hSmoothE 0)] at hD
  apply hD.congr_of_eventuallyEq
  obtain ⟨I,hI,_,htI,_,_,_,_,_,ε,hε,_,_,_,_,hMotion⟩ := A.moves {t} isCompact_singleton
  obtain ⟨_,_,_,hSlab,_⟩ := hMotion t (mem_singleton t)
  have hSmall : ∀ᶠ z : ℝ in 𝓝 0, |z| * xNorm 6 w < ε :=
    ((continuous_abs.mul continuous_const).continuousAt.eventually_lt continuousAt_const
      (show |(0 : ℝ)| * xNorm 6 w < ε by simpa using hε))
  filter_upwards [hSmall,hTime] with z hz hTest
  have hNear : admissible (A.y t) ε (A.y t + z • w) := by
    refine ⟨fun m => x_add ((A.lift t).2.1 m) (x_smul z (hw m)),?_⟩
    rw [add_comm,add_sub_cancel_right,xNorm_smul z (hw 6)]
    exact hz
  have hAround : ∀ᶠ r in 𝓝 t, r ∈ I := hI.mem_nhds (htI (mem_singleton t))
  have hX : ∀ᶠ r in 𝓝 t, X 0 (F z r) :=
    hAround.mono fun r hr =>
      ((hSlab _ hNear).2.2 r hr).1.1 0
  have hRows : HasDerivAt (fun r => ∑ i, W i (radialRawProfileCLM i (coordinates 0 (F z r))))
      (∑ i, W i (V z i)) t := HasDerivAt.fun_sum fun i _ => hTest i (W i)
  exact (hRows.congr_of_eventuallyEq (hX.mono fun r hr =>
    (QG.Scalar.Fields.ellPhase_coordinates units v hr).symm.trans
      (hW _ (coordinates_mem_freeSpace_of_order hr)))).deriv

end QG.Scalar.Geometry.Dirichlet
