import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerLevelContacts

/-! Extend commutation on the actual stationary frame to the whole
body Hilbert space using its orthogonal complement. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Scalar.Microscopic
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open private chargedFrameAt levelChargedFrame emptyChargedFrame ChargedFrame.Index
  ChargedFrame.coordinates from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerLevelContacts

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
  {s : IdleLaw.Setting} {d : Mesh s} {g : Gates F d}
  {μ : Measure Mat3} {D : PartnerFrame.Data s μ} {P : PartnerPorts.Data x H F d D}

/-- An original level frame column on the full slot spectator. -/
abbrev levelColumn (Y : Walk x H g) (hs : 0 < spacing s) {m : ℕ}
    (L : PartnerLevelGate P g m) (i : PartnerLevelRows d D m ⊕ L.Out)
    (v : Y.slot.rem.E) : (partnerBodyHilbert x d D).E :=
  Finsupp.linearCombination ℂ (fun k => partnerSlotColumn Y k v) (partnerLevelFrame L.output hs i)

variable (Y : Walk x H g) (hs : 0 < spacing s) (v₀ : Y.slot.rem.E)
  (hv₀ : Y.slot.V PartnerWalk.vacuumWord v₀ = x.F.o)
  (hreal : ∀ a w, conj (P.angle a w) = P.angle a w)
  (L : ∀ m, PartnerLevelGate P g m)

private theorem orthogonal_price_frame (w : (partnerBodyHilbert x d D).E)
    (h : ∀ m i v, ⟪levelColumn Y hs (L m) i v, w⟫_ℂ = 0) :
    let B := partnerLevelContactFrames Y hs v₀ hv₀ hreal L
    ∀ p i v, ⟪B.frameColumn Y p i v, w⟫_ℂ = 0 := by
  dsimp only
  intro p
  change ∀ (i : ChargedFrame.Index (chargedFrameAt Y hs v₀ hv₀ hreal L p)) (v : Y.slot.rem.E),
    ⟪Finsupp.linearCombination ℂ (fun k => partnerSlotColumn Y k v)
      (ChargedFrame.coordinates (chargedFrameAt Y hs v₀ hv₀ hreal L p) i), w⟫_ℂ = 0
  unfold chargedFrameAt
  by_cases hp : ∃ m, PartnerWalk.levelPrice d m = p
  · rw [dite_eq_left hp]
    intro i v
    exact h hp.choose i v
  · rw [dite_eq_right hp]
    intro i
    exact i.elim0

/-- Commutation on the level columns extends to the contact unitary when
the action preserves their orthogonal complement and the contact fixes it. -/
theorem level_contact_commute
    (T : Unitary (partnerBodyHilbert x d D) (partnerBodyHilbert x d D)) :
    let B := partnerLevelContactFrames Y hs v₀ hv₀ hreal L
    let C := partnerContactUnitary Y B.toBlocks.toMatrix
    (∀ m i v, T (C (levelColumn Y hs (L m) i v)) = C (T (levelColumn Y hs (L m) i v))) →
    (∀ w, (∀ m i v, ⟪levelColumn Y hs (L m) i v, w⟫_ℂ = 0) →
      ∀ m i v, ⟪levelColumn Y hs (L m) i v, T w⟫_ℂ = 0) →
    (∀ w, (∀ p i v, ⟪B.frameColumn Y p i v, w⟫_ℂ = 0) → C w = w) →
    Function.Commute T C := by
  intro B C hColumn hPreserve hFixed w
  let columns : Set (partnerBodyHilbert x d D).E :=
    {z | ∃ m i v, z = levelColumn Y hs (L m) i v}
  let K := (Submodule.span ℂ columns).topologicalClosure
  let : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let A := (unitaryOp T).comp (unitaryOp C) - (unitaryOp C).comp (unitaryOp T)
  have hSpan : K ≤ A.ker := by
    apply Submodule.topologicalClosure_minimal _ _ A.isClosed_ker
    apply Submodule.span_le.mpr
    rintro _ ⟨m, i, v, rfl⟩
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (hColumn m i v))
  let u := K.starProjection w
  let z := w - u
  have hU : T (C u) = C (T u) :=
    sub_eq_zero.mp (LinearMap.mem_ker.mp (hSpan (K.starProjection_apply_mem w)))
  have hz : z ∈ Kᗮ := K.sub_starProjection_mem_orthogonal w
  have hOrth (m : ℕ) (i : PartnerLevelRows d D m ⊕ (L m).Out) (v : Y.slot.rem.E) :
      ⟪levelColumn Y hs (L m) i v, z⟫_ℂ = 0 := by
    have hmem : levelColumn Y hs (L m) i v ∈ columns := ⟨m, i, v, rfl⟩
    exact Submodule.inner_right_of_mem_orthogonal
      (Submodule.le_topologicalClosure _ (Submodule.subset_span hmem)) hz
  have hZ : C z = z := hFixed z (orthogonal_price_frame Y hs v₀ hv₀ hreal L z hOrth)
  have hTZ : C (T z) = T z :=
    hFixed (T z) (orthogonal_price_frame Y hs v₀ hv₀ hreal L (T z) (hPreserve z hOrth))
  have hw : u + z = w := by dsimp only [z]; abel
  change T (C w) = C (T w)
  calc
    _ = T (C (u + z)) := congrArg (fun y => T (C y)) hw.symm
    _ = C (T (u + z)) := by simp only [map_add, hU, hZ, hTZ]
    _ = _ := congrArg (fun y => C (T y)) hw

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
