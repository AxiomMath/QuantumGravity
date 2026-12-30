import QG.Scalar.Scattering.DatedPackets.DatedGapModel
import QG.Scalar.Scattering.DatedPackets.DatedRotation

/-! A common bounded representative for the first signed chronological
term, with the negative adjoint on the decreasing blocks. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Recognition QG.Scalar.Integration.RegisteredSplitting

variable {N : ℕ} {c : Constants} {w : SplittingWindows N c}
    {W : Canonical.RadialDelay.Windows} {j₀ : ℕ} {C : WickVertexCubeFamily N}
    {x : Realized c} {S : Sectors x.H} {Z : Unitary x.H x.H}
    {U : Fin 2 → ℕ → Op x.H} {Γ : Fin 2 → Spectrum x.H}

open private config_total from QG.Boson.Removal.Extension

private theorem block_phase {H : Hilbert} (S : Sectors H) (m : ℕ)
    (z : ℂ) (A B : Op H) :
    datedGapBlock S m (z • (A+B)) = z • (datedGapBlock S m A + datedGapBlock S m B) := by
  apply onTotal (config_total S)
  intro v
  apply eqByTotal (config_total S)
  intro u
  simp only [datedGapBlock, orderedBlock_pair, smul_apply,
    add_apply, inner_smul_right, inner_add_right, add_mul, mul_assoc]

/-- One operator works for all small enough scales and all indicated
numbers of spectators, for both chronological colours together. -/
structure DatedGapSum (x : Realized c) (S : Sectors x.H) (Γ : Fin 2 → Spectrum x.H)
    (M : ℕ) (E : ℝ) (B : Op x.H) : Prop where
  eval : ∀ v, v ∈ orderedLow S (2+M) → boundedEnergy x E v →
    B v = (-Complex.I / (c.hbar : ℂ)) • (datedColourApply (Γ 0) v + datedColourApply (Γ 1) v)
  up : ∀ m ≤ M, ∀ v, boundedEnergy x E v → orderedCount S (1+m) v = v →
    orderedCount S (2+m) (B v) = datedGapBlock S m B v
  down : ∀ m ≤ M, ∀ v, boundedEnergy x E v → orderedCount S (2+m) v = v →
    orderedCount S (1+m) (B v) = -((datedGapBlock S m B).adjoint v)

theorem datedGap_sum (p : Packets x) (h : Scheduled W j₀ w)
    (hF : x.F = S.fock c.hbar)
    (hU : ∀ i, w.DatedWindow C (ramp c) (profile c) S (U i))
    (hLimit : ∀ i, w.DatedLimit x S i (U i) (Γ i))
    (hΓ : DatedRotation x S Z Γ) (M : ℕ) :
    ∃ E > (0 : ℝ), ∃ B : Op x.H, DatedGapSum x S Γ M E B := by
  obtain ⟨E,hE,A,hA⟩ := datedGap_model p h hF (hU 0) (hLimit 0) (hΓ.step 0) M
  obtain ⟨F,hF',B,hB⟩ := datedGap_model p h hF (hU 1) (hLimit 1) (hΓ.step 1) M
  let z := -Complex.I / (c.hbar : ℂ)
  have hz : conj z = -z := by simp [z, neg_div]
  have hl {v} (hv : boundedEnergy x (min E F) v) := boundedEnergy_mono (min_le_left _ _) hv
  have hr {v} (hv : boundedEnergy x (min E F) v) := boundedEnergy_mono (min_le_right _ _) hv
  refine ⟨min E F,lt_min hE hF', z • (A+B),?_,?_,?_⟩
  · intro v hn hv
    rw [datedColourApply_eq (hA.graph v hn (hl hv)), datedColourApply_eq (hB.graph v hn (hr hv))]
    rfl
  · intro m hm v hv hn
    rw [block_phase]
    change orderedCount S (2+m) (z • (A v + B v)) = _
    rw [map_smul, map_add, hA.up m hm v (hl hv) hn, hB.up m hm v (hr hv) hn]
    rfl
  · intro m hm v hv hn
    rw [block_phase]
    change orderedCount S (1+m) (z • (A v + B v)) = _
    rw [map_smul, map_add, hA.down m hm v (hl hv) hn, hB.down m hm v (hr hv) hn]
    apply ext_inner_left ℂ
    intro u
    simp only [inner_smul_right, inner_add_right, inner_neg_right,
      ContinuousLinearMap.adjoint_inner_right, smul_apply,
      add_apply, inner_smul_left, inner_add_left, hz, neg_mul, neg_neg]

end QG.Scalar.Scattering
