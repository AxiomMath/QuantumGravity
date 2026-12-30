import QG.Scalar.Dynamics.Einstein.MarkedWords.BlockPrice
import QG.Scalar.Dynamics.Einstein.MarkedWords.NearRows
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellOuterCompose

/-! `sp:II:letters`, the occupied carrier. On retained rows the forward word can be tested
immediately before the species conversion by undoing its last factor. In reverse the
corresponding prefix consists of the species conversion alone. -/

noncomputable section

open Filter
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Canonical
open QG.Scalar.Fields QG.Scalar.Integration QG.Scalar.Scattering
open QG.Scalar.Integration.RegisteredSplitting (Anchor Slow)
open QG.Canonical.RadialDelay (Windows)

namespace QG.Scalar.Dynamics.Radiation

open private shift_outer_carrier_fixed from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellOuterCompose

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {c : Constants} {R : ShiftRows c}
  {A C Y : Unitary completedHilbert completedHilbert}

theorem carrier_comparison {x : Realized c} {W : Windows} {a B : ℝ} {m : ℕ}
    {F K G : ℕ → Op completedHilbert} {U V : Unitary completedHilbert completedHilbert}
    (S : CellRegion.Data x W a m)
    (hU : Anchor c W S.carrierStart F U) (hV : Slow c W S.carrierStart B K G V) :
    ShellComparison c (fun _ => U.trans V) (fun _ => LinearIsometryEquiv.refl ℂ _) := by
  intro D D₀ θ p N hD hD₀ hθ hθ' _ _
  filter_upwards [shift_outer_carrier_fixed (B := B) (F := F) (K := K) (G := G)
    S hD hD₀ (ρ := 0) le_rfl (by positivity) hθ hθ',eventually_gt_atTop (0:ℝ)]
      with d hd hpos L _ _ v hv
  obtain ⟨⟨hu,_⟩,⟨hv,_⟩⟩ := hd v hv hU hV
  change ‖V (U v)-v‖ ≤ _
  rw [hu,hv,sub_self,norm_zero]
  positivity

theorem ShiftRows.Enclosed.carrier_price (hr : R.Enclosed)
    (hC : ShellComparison c (fun _ => C) (fun _ => LinearIsometryEquiv.refl ℂ _))
    (hY : UniformShell c (fun _ => Y))
    (hU : ∀ s : Bool, let U := (A.trans C.symm).trans Y.symm
      UniformShell c (fun _ => if s then U else U.symm))
    (hA : ∀ s : Bool, CappedMotion c (fun _ => if s then A else A.symm))
    (hY' : ∀ s : Bool, CappedMotion c (fun _ => if s then Y else Y.symm))
    (s : Bool) :
    let U := (A.trans C.symm).trans Y.symm
    R.PricedBlock (fun _ => if s then U else U.symm) := by
  let U := (A.trans C.symm).trans Y.symm
  have hY₀ : ShellFamily c (fun _ => Y) := shell_family_of_motion (W := fun _ => Y) hY
  have hU₀ (b : Bool) : ShellFamily c (fun _ => if b then U else U.symm) :=
    shell_family_of_motion (W := fun _ => if b then U else U.symm) (hU b)
  cases s
  · refine ⟨_,_,hU₀ false,(hY' true).trans (hA false),fun X hX => ⟨.refl _ _,?_⟩⟩
    exact (hr.near (hX.trans hY₀) hC).post (fun _ => A.symm)
  · refine ⟨_,_,hU₀ true,(hA true).trans (hY' false),fun X hX => ⟨.refl _ _,?_⟩⟩
    have h : ShellFamily c (fun _ => U) := hU₀ true
    have hNear := hr.near (ShellFamily.trans (hX.trans h) hY₀) hC
    intro p hp N hN
    filter_upwards [hNear p hp N hN] with j hj L hLen K v hv hRow
    have hStep := hj L hLen K v hv hRow
    change ‖C (Y (Y.symm (C.symm (A (X L v))))) - Y (Y.symm (C.symm (A (X L v))))‖ ≤ _
      at hStep
    rw [Y.apply_symm_apply,C.apply_symm_apply,norm_sub_rev] at hStep
    change ‖Y.symm (C.symm (A (X L v))) - Y.symm (A (X L v))‖ ≤ _
    rwa [← map_sub,Y.symm.norm_map]

end QG.Scalar.Dynamics.Radiation
