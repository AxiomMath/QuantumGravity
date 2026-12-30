import QG.Scalar.Scattering.RegisteredScattering
import QG.Scalar.Scattering.Clustering.FastPhysicalDirect

/-! The measured five-leg experiment at independent signed dates. The estimate compares two
tests on the same columns before the identity subtraction. See `sp:II:five` and
`sp:II:probability`. -/

noncomputable section
open Filter
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical RadialRegistration
variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {M : Ends z}

/-- The effect of inserting arbitrary ordered marks, with either incident species. -/
def MarkedDatedFive (m : Ends z) : Prop :=
  ∀ P : Set (Shell 2), ∀ Q : Set (Shell 3), Hard P Q →
  ∀ F G, SmoothPackets c F P → SmoothPackets c G Q →
  (∀ u ∈ F, ScalarPair u) → (∀ v ∈ G, TensorTriple v) →
  ∀ a t, fastDates a t → ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
  ∀ u ∈ F, ∀ v ∈ G, ∀ (i : EndKind 2) (j : EndKind 3),
    let U := rescalePacket (a n) u
    let V := rescalePacket (a n) v
    let τ := some (t n)
    ‖tested m i j U V τ - tested m none none U V τ‖ < ε * a n ^ 3 ∧
    ‖tested m j i V U τ - tested m none none V U τ‖ < ε * a n ^ 3

/-- Use the same scalar-to-tensor inner product for both experiments.
When the scalar is outgoing its date is positive and the tensor date
is negative. Conjugating the inner product keeps both column marks. -/
theorem MarkedDatedFive.of_columns
    (h : ∀ P : Set (Shell 2), ∀ Q : Set (Shell 3), Hard P Q →
      ∀ F G, SmoothPackets c F P → SmoothPackets c G Q →
      (∀ u ∈ F, ScalarPair u) → (∀ v ∈ G, TensorTriple v) →
      ∀ a t, fastDates a t → ∀ out : Bool, ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ u ∈ F, ∀ v ∈ G, ∀ (i : EndKind 2) (j : EndKind 3),
        let U := rescalePacket (a n) u
        let V := rescalePacket (a n) v
        let s := if out then (t n).outgoing else (t n).incoming
        let r := if out then (t n).incoming else (t n).outgoing
        ‖⟪datedEnergyColumn M j r V, datedEnergyColumn M i s U⟫_ℂ -
          ⟪datedEnergyColumn M none r V, datedEnergyColumn M none s U⟫_ℂ‖ < ε * a n ^ 3) :
    MarkedDatedFive M := by
  intro P Q hard F G hF hG hs ht a t ha ε hε
  have hpair := h P Q hard F G hF hG hs ht a t ha
  filter_upwards [hpair false ε hε, hpair true ε hε] with n h₁ h₂ u hu v hv i j
  constructor
  · rw [tested_datedEnergyColumn, tested_datedEnergyColumn]
    exact h₁ u hu v hv i j
  · rw [tested_datedEnergyColumn, tested_datedEnergyColumn, ← Complex.norm_conj,
      map_sub, inner_conj_symm, inner_conj_symm]
    exact h₂ u hu v hv i j

theorem MarkedDatedFive.five (hm : MarkedDatedFive M) (hd : FastFiveDirect M) : Canonical.FiveLegs M := by
  have add {r s : ℕ} (u : Sector r) (v : Sector s) (i : EndKind r) (j : EndKind s)
      (a ε : ℝ) (t : Dates)
      (h : hardError M none none u v a (some t) < ε/2 * a^3)
      (g : ‖tested M i j (rescalePacket a u) (rescalePacket a v) (some t) -
        tested M none none (rescalePacket a u) (rescalePacket a v) (some t)‖ < ε/2 * a^3) :
      hardError M i j u v a (some t) < ε * a^3 := by
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (transition M none none (rescalePacket a u) (rescalePacket a v) (some t)) _).trans_lt ?_
    have h1 : ‖transition M i j (rescalePacket a u) (rescalePacket a v) (some t) -
        transition M none none (rescalePacket a u) (rescalePacket a v) (some t)‖ < ε/2 * a^3 := by
      rw [transition, transition, ← sub_div, sub_sub_sub_cancel_right, norm_div,
        Complex.norm_I, div_one]
      exact g
    exact (add_lt_add h1 h).trans_eq (by ring)
  intro P Q H F G hF hG hs ht a t ha ε hε
  filter_upwards [hd P Q H F G hF hG hs ht a t ha _ (half_pos hε),
    hm P Q H F G hF hG hs ht a t ha _ (half_pos hε)] with n hu hv u hU v hV i j
  obtain ⟨d,d'⟩ := hu u hU v hV
  obtain ⟨g,g'⟩ := hv u hU v hV i j
  exact ⟨add u v i j _ ε _ d g, add v u j i _ ε _ d' g',
    bracketTree_adjoint p le_rfl (by decide) u v⟩

variable {S : Sectors x.H} {T : Op x.H} {σ : Shear c} {A : CollisionData}
    {W : RadialDelay.Windows} {start : ℝ}

/-- Both Gram-normalized readings on the calibrated ordered ends.
The direct estimate uses the lower clock of this same physical product. -/
theorem RadialRegistration.Calibrated.markedFive (h : Calibrated p A f W start)
    (ha : Assigned x f) (R : RadialProduct.Data p A f) (hp : LowerClockPrescription R.low)
    (gain : LowerGainOrdinaryRows p A) (hT : OrderedVertex S σ T)
    (hF : x.F = S.fock c.hbar) (hm : OrderedColumns S T M) (cost : MarkedDatedFive M) :
    Canonical.FiveLegs M ∧ BothProbabilities M := by
  have hf := cost.five (h.fastDirect ha.1 R hp gain M)
  exact ⟨hf, hm.probabilities hT hF h.complete hf⟩

end QG.Scalar.Scattering
