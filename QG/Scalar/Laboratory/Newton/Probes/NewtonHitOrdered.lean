import QG.Scalar.Laboratory.Newton.Probes.NewtonHitDiscard
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitPosition
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitPower

/-! The high selected occupation lies in the ordered position hit space. -/

noncomputable section

open Set
open scoped Classical

namespace QG.Scalar.Laboratory

open ScalarModel Boson QG.Scalar.Integration.RegisteredNearby
open Scattering.RadialRegistration (base)
open private positionCoord from QG.Canonical.RadialDelay
open private delayPosition_number from QG.Scalar.Scattering.UpperClock.Operators.UpperDelayBounds

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem hitPosition_portSum_mem {d : ℕ} (e : Fin d → Amp) (he : ∀ i, Amplitude (e i))
    (b : Fin d →₀ ℂ) :
    newtonHitPosition (QG.Scalar.Microscopic.portSum e b) ∈ Submodule.span ℂ (range fun i => newtonHitPosition (e i)) := by
  let M := Submodule.span ℂ (range fun i => newtonHitPosition (e i))
  induction b using Finsupp.induction_linear with
  | zero =>
    have hZero : newtonHitPosition (0 : Amp) = 0 := by
      simpa only [zero_smul] using newtonHitPosition_smul 0 zero_amplitude
    rw [map_zero, hZero]
    exact M.zero_mem
  | add b z hb hz =>
    rw [map_add, newtonHitPosition_add (QG.Scalar.Microscopic.portSum_valid e he b) (QG.Scalar.Microscopic.portSum_valid e he z)]
    exact M.add_mem hb hz
  | single i z =>
    rw [Finsupp.linearCombination_single, newtonHitPosition_smul z (he i)]
    exact M.smul_mem z (Submodule.subset_span (mem_range_self i))

/-- Removing the selected occupations through fifteen puts each output
sector in the corresponding closed ordered position occupation space. -/
theorem newton_hit_ordered_occupation (c : Constants) (n : ℕ) {d : ℕ} (e : Fin d → Amp)
    (he : ∀ i, Amplitude (e i)) (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0) :
    ∀ v, hitCoordMap (base c) n
        ((1 - newton_hit_occupation_cut completedSectors e he ho 15) v) ∈
      hitOccupied (fun i => newtonHitPosition (e i)) n := by
  let A := hitCoordMap (base c) n
  let E := fun i => newtonHitPosition (e i)
  let M := hitOccupied E n
  have hA : A.comp (newtonHitQ n) = A := by
    apply ContinuousLinearMap.ext
    intro v
    apply PiLp.ext
    intro s
    change positionCoord (base c) s ((base c).F.number.P (Iic (n : ℝ)) v) =
      positionCoord (base c) s v
    exact (delayPosition_number (base c) (D := Iic (n : ℝ)) measurableSet_Iic s v).trans
      (ite_eq_left (mem_Iic.mpr le_rfl))
  refine newton_hit_discard_occupation e he ho A M (Submodule.isClosed_topologicalClosure _)
    15 n hA ?_
  intro b r
  let p := newtonHitPosition (QG.Scalar.Microscopic.portSum e b)
  let q := newtonHitPosition r.val.val
  let a := (Real.sqrt n.factorial : ℂ)⁻¹
  have hb := QG.Scalar.Microscopic.portSum_valid e he b
  have hE := newtonHitPosition_orthonormal e he ho
  obtain ⟨f, hf⟩ := newton_hit_power_mod_occupied (n := n) hE p q (hitPosition_portSum_mem e he b)
  refine ⟨fun j => a • f j, fun z => ?_⟩
  have hz := QG.Scalar.Microscopic.portSum_valid e he (z • b)
  let g := QG.Scalar.Microscopic.portSum e (z • b) + r.val.val
  change hitCoordMap (base c) n (completedSectors.expVec g) -
    (∑ j : Fin 16, z ^ j.val • (a • f j)) ∈ M
  rw [newton_hit_position_coherent c n (amplitude_add hz r.val.property)]
  have hPosition : newtonHitPosition g = z • p + q := by
    dsimp only [g, p, q]
    rw [newtonHitPosition_add hz r.val.property, map_smul, newtonHitPosition_smul z hb]
  rw [hPosition]
  simpa only [smul_sub, Finset.smul_sum, smul_comm a] using M.smul_mem a (hf z)

end QG.Scalar.Laboratory
