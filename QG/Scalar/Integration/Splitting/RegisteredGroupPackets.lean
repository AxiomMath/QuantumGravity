import QG.Scalar.Integration.Splitting.RegisteredGroupPeel
import QG.Scalar.Integration.Splitting.RegisteredGroupDense
import QG.Scalar.Integration.Splitting.RegisteredGroupPhase
import QG.Scalar.Integration.Splitting.RegisteredGroupProducts

/-! The positive phase partition of `sp:I:qu:matching`, is synthesized from independent
nonvacuum labels, with a common finite count bound. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields Recognition Scattering
open Scattering.RadialRegistration (base)
open private config_total from QG.Boson.Removal.Extension

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

private theorem groupProducts_one (c : Constants) {k : ℕ}
    {π : SignedPhasePartition k} (h : FieldBlocks 1 π) (i : Spins k) (u : SpinWave k) :
    (fun t => (spinCoord completedSectors k i).adjoint
      (fieldPacketPhase volume c measurable_id π t u)) ∈ groupProducts c 1 k := by
  obtain ⟨hk, rfl⟩ := groupSpin_one h
  let v := (spinCoord completedSectors k i).adjoint u
  refine Submodule.subset_span ⟨fun _ => v, fun _ => groupSpin_low i u,
    fun _ => groupSpin_zero hk i u, ?_⟩
  funext t
  rw [groupSpin_flight]
  have hv : fieldFlight (base c) t v ∈ orderedLow completedSectors k :=
    fieldFlight_low (x := base c) completedSectors rfl t (groupSpin_low i u)
  apply eqByTotal (config_total completedSectors)
  intro x
  have he := fieldProduct_pair completedSectors k
    (v := fun _ : Fin 1 => fieldFlight (base c) t v) (fun _ => hv) Finset.univ x
  rw [Fintype.prod_unique] at he
  exact he.symm

/-- No energy restriction on a labelled packet is needed. Each factor in
the approximation has at most the original packet's number of legs. -/
theorem groupProducts_packet (c : Constants) (out : Bool) {g k : ℕ}
    {π : SignedPhasePartition k} (h : FieldBlocks g π) (hg : 0 < g)
    (i : Spins k) (f : SpinWave k) :
    (fun t => (spinCoord completedSectors k i).adjoint
      (fieldPacketPhase volume c measurable_id π t f)) ∈
      fieldClose out (groupProducts c g k) := by
  induction g generalizing k with
  | zero => exact (Nat.lt_irrefl _ hg).elim
  | succ g ih =>
    by_cases hg' : g = 0
    · subst g
      exact fieldClose_base out (groupProducts_one c h i f)
    obtain ⟨a, b, e, ρ, hb, hρ, he⟩ := groupPeel c h
    have hk : a + b = k := by simpa only [Fintype.card_fin] using Fintype.card_congr e
    subst k
    refine groupSpin_dense c out _ e π i ?_ f
    intro w u v hw
    have hp : 0 < g := Nat.pos_of_ne_zero hg'
    let l : Spins a := i ∘ e ∘ Fin.castAdd b
    let r : Spins b := i ∘ e ∘ Fin.natAdd a
    let U (t : ℝ) := (spinCoord completedSectors a l).adjoint
      (fieldPacketPhase volume c measurable_id ρ t u)
    let V := (spinCoord completedSectors b r).adjoint v
    let W (t : ℝ) := (spinCoord completedSectors (a+b) i).adjoint
      (fieldPacketPhase volume c measurable_id π t w)
    let d : ℂ := (Real.sqrt ((a+b).choose a) : ℝ)
    have hd : d ≠ 0 := Complex.ofReal_ne_zero.mpr
      (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right a b))))
    have hJoin := groupProducts_join (ih hρ hp l u)
      (groupSpin_low r v) (groupSpin_zero hb r v)
    have hId : (fun t => fieldMultiply completedSectors (a*g) b (U t)
        (fieldFlight (base c) t V)) = d • W :=
      funext (groupSpin_phase he i hw (Nat.le_mul_of_pos_right a hp))
    rw [hId] at hJoin
    have hScaled := (fieldClose out (groupProducts c (g+1) (a+b))).smul_mem d⁻¹ hJoin
    rwa [inv_smul_smul₀ hd] at hScaled

end QG.Scalar.Integration.RegisteredSplitting
