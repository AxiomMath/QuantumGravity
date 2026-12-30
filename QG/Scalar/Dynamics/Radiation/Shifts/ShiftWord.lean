import QG.Scalar.Dynamics.Radiation.Shifts.ShiftBanks
import QG.Scalar.Dynamics.Radiation.Shifts.LargeShiftPlacement
import QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulse

/-! The shifted graph on the physical history. Sum at the end of
the whole word so the order 5m/3 is spent once. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Canonical QG.Canonical.BodyPlacement QG.Witness
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation.ShiftRows

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096

open QG.Approximation

variable {c : Constants} {R : ShiftRows c}

theorem Enclosed.fix (hr : R.Enclosed) {x : Realized c} {f : Factors x} {J : ℝ}
    {d : Canonical.BH.HighClock x f J} (E : FieldPrincipalEnclosure d)
    (hGenerators : ∀ v ∈ E.generators, Supported x v R.low)
    (v : x.H.E) (hv : Supported x v (fun n k σ => ¬ R.low n k σ)) :
    f.placement v = v := by
  obtain ⟨K,hK,w,_,he⟩ := hr.1
  rw [he] at hGenerators hv
  exact shift_placement_fixed E hK w R.patch hGenerators v hv

variable (hr : R.Enclosed) (F : FactorFamily (elementaryBoundary c))
    {axes : WeightedAxes} {m : ℕ → ℕ} (p : CutPlan F.finalLaws axes m)
    (o : OperatingData completedHilbert)
    {pack : Packets (finalCut F p o)} {collision : CollisionData}
    (D : RadialProduct.Data pack collision (registeredFactors F p o))
    (hWait : ∀ j : ℝ, 0 < j → PowerOrderOn (base c).F.energy F.radial.map univ j j ∧
      PowerOrderOn (base c).F.energy F.radial.map.symm univ j j)
    (hZ : ∀ j : ℝ, 0 < j → PowerOrderOn (base c).F.energy F.regular.map univ j j ∧
      PowerOrderOn (base c).F.energy F.regular.map.symm univ j j)
    (hPart : ∀ j : ℝ, 0 < j → PowerOrderOn (base c).F.energy F.particle.map univ j j ∧
      PowerOrderOn (base c).F.energy F.particle.map.symm univ j j)
    (hMotion : ∀ t : Bool, ShiftShellMotion c (fun _ _ =>
      if t then F.regular.map else F.regular.map.symm))

include hr D hWait hZ hPart hMotion

private theorem physical_of_impulse
    (hBanks : ∀ X ∈ [F.emission.map,F.occupied.map,F.clockRotation.map,F.binding.map],
      R.Both F.placement.map X)
    (hImpulse : ∀ z : Label, Annular (amplitude c.hbar z) →
      R.Letter (fun L t => (F.placement.map.symm.trans ((lateShear c).W completedSectors whiteBasis
        (dilate L ((L*t) • amplitude c.hbar z)))).trans F.placement.map))
    (w : Field (finalCut F p o)) : PhysicalShift w := by
  let x := finalCut F p o
  let f := registeredFactors F p o
  have ha : Assigned x f := (F.finalLaws.registeredAssignment p o f rfl rfl).1.2.2
  have hReg := R.regular (fun j hj => (hZ j hj).1) (hMotion true)
  have hRegInv := R.regular (fun j hj => (hZ j hj).2) (hMotion false)
  have hPlaced : ∀ X ∈ [f.emission,f.occupied,f.clockRotation,f.binding],
      R.Letter (fun _ _ => shiftPlaced f X) ∧ R.Letter (fun _ _ => shiftPlaced f X.symm) := by
    intro X hX
    exact hBanks X hX
  have hKick (z : Label) (hz : Annular (amplitude c.hbar z)) :
      R.Letter (fun L t => pulsePlaced f ((lateShear c).W completedSectors whiteBasis
        (dilate L ((L*t) • amplitude c.hbar z)))) :=
    shiftPlaced_letters (x := x) R.Letter Letter.trans f hReg hRegInv hPlaced
      (U := fun L t => (lateShear c).W completedSectors whiteBasis
        (dilate L ((L*t) • amplitude c.hbar z)))
      (hImpulse z hz)
  apply physicalShift_of_placed w f hPart
  intro d hd
  have hRun := placedRun_letters R.Letter Letter.trans (Letter.block (ShiftBlock.refl R))
    f (lateShear c) completedSectors whiteBasis hKick (R.wait F p o D hWait) d hd.1
  intro δ N hδ hN
  filter_upwards [hRun.exit hr.blocks δ N hδ hN,eventually_gt_atTop (0 : ℝ)] with L hL hPos
  intro t A T ht hA hT v hv
  rw [← placedRun_eq w (lateShear c) completedSectors whiteBasis rfl ha d hPos t]
  exact hL ht hA hT v hv

theorem Enclosed.physical
    (hBanks : ∀ X ∈ [F.emission.map,F.occupied.map,F.clockRotation.map,F.binding.map],
      R.Both F.placement.map X)
    (hFix : ∀ v, Supported (base c) v (fun n k σ => ¬ R.low n k σ) → F.placement.map v = v)
    (hI : PrincipalImpulses c ((F.placement.map.trans F.regular.map).trans F.particle.map)
      (lateShear c) whiteBasis) (w : Field (finalCut F p o)) : PhysicalShift w :=
  physical_of_impulse hr F p o D hWait hZ hPart hMotion hBanks
    (hr.impulse F.placement.map F.regular.map F.particle.map (lateShear c) whiteBasis
      hFix hZ hPart hI) w

/-- Physical shifted propagation with identity placement and binding as the sole late map. -/
theorem Enclosed.physical_binding_only
    (hId : F.placement.map = LinearIsometryEquiv.refl ℂ completedHilbert.E)
    (hLate : ∀ X ∈ [F.emission.map,F.occupied.map,F.clockRotation.map], X = F.placement.map)
    (hB : R.Both F.placement.map F.binding.map)
    (w : Field (finalCut F p o)) : PhysicalShift w := by
  have hRefl := Letter.block (ShiftBlock.refl R)
  have hBanks : ∀ X ∈ [F.emission.map,F.occupied.map,F.clockRotation.map,F.binding.map],
      R.Both F.placement.map X := by
    intro X hX
    change X ∈ [F.emission.map,F.occupied.map,F.clockRotation.map] ++ [F.binding.map] at hX
    rcases List.mem_append.mp hX with hEarly | hBinding
    · rw [hLate X hEarly, hId]
      exact ⟨hRefl, hRefl⟩
    · rwa [List.mem_singleton.mp hBinding]
  have hImpulse (z : Label) (hz : Annular (amplitude c.hbar z)) :
      R.Letter (fun L t => (F.placement.map.symm.trans ((lateShear c).W completedSectors whiteBasis
        (dilate L ((L*t) • amplitude c.hbar z)))).trans F.placement.map) := by
    rw [hId]
    change R.Letter (fun L t => ((LinearIsometryEquiv.refl ℂ completedHilbert.E).trans
      ((lateShear c).W completedSectors whiteBasis (dilate L ((L*t) • amplitude c.hbar z)))).trans
        (LinearIsometryEquiv.refl ℂ completedHilbert.E))
    rw [shift_trans_refl, shift_refl_trans]
    have hPower : ShiftNormalPower (base c) (fun L t =>
        (lateShear c).W completedSectors whiteBasis (dilate L ((L*t) • amplitude c.hbar z))) := by
      intro k _ ζ hζ
      obtain ⟨K, hK, hShift⟩ := shifted_impulse (lateShear c) completedSectors hz
        (q := k) (K := 1) (M := 1) (Nat.cast_nonneg k) hζ zero_le_one zero_le_one
      refine ⟨K, hK, ?_⟩
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
      intro t ht u y hy
      let E := (completedSectors.fock c.hbar).energy
      have hGraph := (impulseShiftedEnergy_graph E (L*t^2) k u y).mp hy
      obtain ⟨out, hOut, hNorm⟩ := hShift (b := t) (t := t) hL ht (by rw [one_mul])
        whiteBasis hGraph
      exact ⟨out, (impulseShiftedEnergy_graph E (L*t^2) k _ out).mpr hOut, hNorm⟩
    exact Letter.block ⟨hPower.cost, (ShiftShellMotion.impulse (lateShear c) whiteBasis hz).onShell⟩
  intro d hd
  exact physical_of_impulse hr F p o D hWait hZ hPart hMotion hBanks hImpulse w (d := d) hd

end QG.Scalar.Dynamics.Radiation.ShiftRows
