import QG.Scalar.Integration.Splitting.RegisteredGroupRelativeRow
import QG.Scalar.Integration.Splitting.RegisteredGroupSlice
import QG.Scalar.Integration.Splitting.RegisteredGroupTransport
import QG.Scalar.Integration.Splitting.RegisteredGroupOrbit

/-! The grouped action of a spatially local collision and its whole adjoint, allowing
dependence on every spectator momentum and spin. `sp:I:qu:group-rules` and
`sp:I:obs:anchor`. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Boson.Removal Fields Scattering
open ScalarConversion (spectatorFibres)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {c : Constants} {k l n : ℕ}

/-- Two incident groups in the active slots give decay by compactness
on the relative variables. One active group transports the exact phase,
including the case in which all output groups are singletons. -/
theorem groupSpectator_action (x : Realized c) (out : Bool)
    (T : Lp ℂ 2 (dm (k+1+n)) →L[ℂ] Lp ℂ 2 (dm (l+1+n)))
    (A : Modes n → Lp ℂ 2 (dm (k+1)) →L[ℂ] Lp ℂ 2 (dm (l+1)))
    (hT : ∀ u, ∀ᵐ z ∂dm n, spectatorFibres (l+1) n (T u) z =
      A z (spectatorFibres (k+1) n u z))
    (hA : ∀ᵐ z ∂dm n, CompactGroupRow c (A z)) (hk : 2 ≤ k+1+n) :
    FieldAction out (groupFamilies x) (groupFamilies x) (hardFockCollision x.F T) := by
  let : IsSeparable (dm (k+1)) := isSeparable_of_sigmaFinite _
  apply groupCollision_action x T out hk
  intro π hπ
  rcases groupSpatialPartition c (Nat.succ_pos k) (Nat.succ_pos l) hπ with
    hac | ⟨ρ, hρ, he⟩
  · have hm := groupSlice_norm (spectatorFibres (k+1) n) (spectatorFibres (l+1) n) T A hT
    exact Or.inl (groupSlice_decay c A T hT (norm_nonneg T) hm π out
      (hA.mono fun z hz => hz.decay π z.1 (hac z.1) out))
  · exact Or.inr ⟨ρ, hρ, groupSlice_transport c A T hT π ρ
      (hA.mono fun z hz => groupActive_transport c (A z) hz.cut π ρ he z.1)⟩

/-- Both signed actions use the same spectator representation. -/
theorem groupSpectator_pair (x : Realized c) (out : Bool)
    (T : Lp ℂ 2 (dm (k+1+n)) →L[ℂ] Lp ℂ 2 (dm (l+1+n)))
    (A : Modes n → Lp ℂ 2 (dm (k+1)) →L[ℂ] Lp ℂ 2 (dm (l+1)))
    (hT : ∀ u, ∀ᵐ z ∂dm n, spectatorFibres (l+1) n (T u) z =
      A z (spectatorFibres (k+1) n u z))
    (hA : ∀ᵐ z ∂dm n, CompactGroupRow c (A z)) (hk : 2 ≤ k+1+n) (hl : 2 ≤ l+1+n) :
    let act := FieldAction out (groupFamilies x) (groupFamilies x)
    act (hardFockCollision x.F T) ∧ act (hardFockCollision x.F T).adjoint := by
  let : IsSeparable (dm (k+1)) := isSeparable_of_sigmaFinite _
  intro act
  rw [hardFockCollision_adjoint]
  exact ⟨groupSpectator_action x out T A hT hA hk,
    groupSpectator_action x out T.adjoint (fun z => (A z).adjoint)
      (groupSlice_adjoint (spectatorFibres (k+1) n) (spectatorFibres (l+1) n) T A hT)
      (hA.mono fun _ hz => hz.adjoint) hl⟩

end QG.Scalar.Integration.RegisteredSplitting
