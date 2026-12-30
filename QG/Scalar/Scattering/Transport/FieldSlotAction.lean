import QG.Scalar.Scattering.LateTime.Waves.FieldMany
import QG.Scalar.Scattering.Products.FieldBlockTransport
import QG.Scalar.Scattering.Transport.FieldSlotDecay

/-! The action of a conserving angular row on a positive split family. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Recognition
open private LowerClockCartesianL2 from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private LowerClockSlotAbsoluteBound lowerClock_slotBound_of_absolute
  from QG.Scalar.Scattering.LowerClock.LowerClockSlotForm

variable {c : Constants} {x : Realized c} {a b n : ℕ}

/-- A single Cartesian row either tends to zero in norm or transports
its phase exactly. Both alternatives hold at the two ends simultaneously. -/
theorem fieldSlotAction (p : Packets x) (K : KernelRS (2+a) (2+b))
    (i : Spins (2+a)) (j : Spins (2+b)) {C : ℝ} (hC : LowerClockSlotAbsoluteBound p K n i j C)
    {π : SignedPhasePartition (2+a+n)} (hp : FieldMany π) (u : LowerClockCartesianL2 a n) :
    let A := fieldSlotOperator p K n i j (lowerClock_slotBound_of_absolute p K n i j hC)
    Tendsto (fun t => A (fieldSlotPhase c π t u)) (cocompact ℝ) (𝓝 0) ∨
      ∃ ρ : SignedPhasePartition (2+b+n), FieldMany ρ ∧
        ∀ t, A (fieldSlotPhase c π t u) = fieldSlotPhase c ρ t (A u) := by
  intro A
  obtain ⟨g,hg,h₀,hsp⟩ := hp
  rcases fieldBlockTransport c (a := a) (b := b) (n := n) hg h₀ hsp with h | h
  · obtain ⟨B,D,r,s,hb,hd,hbd,hr,hs,hB⟩ := h
    exact Or.inl (fieldSlotOperator_mixed p K i j hC hg B D r s hb hd hbd hr hs hB u)
  obtain ⟨g',ρ,hρ,h₁,h₂,he⟩ := h
  refine Or.inr ⟨ρ, ⟨g',hρ,h₁,h₂⟩, ?_⟩
  intro t
  let U := fieldSlotPhase c (m := b) (n := n) ρ t
  apply ext_inner_left ℂ
  intro v
  obtain ⟨w, rfl⟩ := U.surjective v
  rw [show ⟪U w, fieldSlotPhase c ρ t (A u)⟫_ℂ = ⟪w,A u⟫_ℂ from U.inner_map_map w (A u)]
  unfold A
  rw [fieldSlotOperator_inner, fieldSlotOperator_inner]
  exact fieldSlotForm_phase p K i j _ π ρ he t u w

end QG.Scalar.Scattering
