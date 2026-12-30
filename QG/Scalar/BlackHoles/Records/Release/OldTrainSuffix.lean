import QG.Scalar.BlackHoles.Records.Memory.PhysicalEarlyReceipt

/-! Entropy of the literal chronological suffix supplied by the occupied train. -/

noncomputable section
open Set
open scoped Classical

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.RecordTape Witness Recognition
open QG.Canonical.BH.Page (curve)

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {R : ℝ} {b : Radius} {C : ℝ}

/-- The single-interval clause in the occupied old-train contract directly
supplies the two-sided entropy profile of the suffix `(y,120]`, on the
same external record of the original input. -/
theorem trainOccupied_external_suffix {D₀ : Canonical.BH.Train B i b 120 R C}
    {U : Iso Letters x.H} {η γ : ℝ} (hR : 0 < R)
    (hocc : D₀.occupied U 1 η γ) (ρ : State Letters) :
    ∃ α : State D₀.tape.H, Reduced (isometry U ∘ D₀.external.pull) ρ α ∧
      ∀ y ∈ Icc 0 (120 : ℝ),
        ∃ s, D₀.cuts.size α (D₀.tape.through 120 \ D₀.tape.through y) s ∧
          |s / R ^ 2 - (Canonical.BH.oldEntropy B.pair F i 120 -
            Canonical.BH.oldEntropy B.pair F i y)| ≤ η := by
  obtain ⟨τ, hτ, hprefix, _⟩ := hocc.2.1 ρ
  obtain ⟨α, hα⟩ := channelState (process D₀.external U) ρ
  have hα' : Reduced (isometry U ∘ D₀.external.pull) ρ α := fun X => (hα X).symm
  refine ⟨α, hα', fun y hy => ?_⟩
  let I : Ranges 1 120 := ⟨fun _ => y, fun _ => 120,
    fun _ => ⟨hy.1, hy.2, le_rfl⟩, fun u v huv => (huv (Subsingleton.elim u v)).elim⟩
  have hset : I.set = Ioc y 120 := by
    ext s
    simp [Ranges.set, I]
  have hcut : D₀.tape.during I.set = D₀.tape.through 120 \ D₀.tape.through y := by
    ext j
    simp only [hset, Tape.during, Tape.through, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff, mem_Ioc, not_le, and_comm]
  have hinc (f : ℝ → ℝ) : I.increment f = f 120 - f y := by
    simp [Ranges.increment, I]
  have hrange := hprefix.2 I
  rw [hcut, hinc] at hrange
  obtain ⟨s, t, u, v, hjoint, herr⟩ := hrange
  obtain ⟨K, D, Φ, ω, hΦ, hω, _, _, a, v₀, ha, _, hS, _⟩ := hjoint
  have hm (X : Op (D₀.cuts.H (D₀.tape.through 120 \ D₀.tape.through y))) :
      Φ.pull (D.left.pull X) = D₀.bank.left.pull (D₀.cuts.read _ X) := by
    simpa only [D.right.total, D₀.bank.right.total, mul_one] using hΦ X 1
  have hbank (X : Op D₀.tape.H) : D₀.channel.pull (D₀.bank.left.pull X) = D₀.external.pull X := by
    simpa only [D₀.bank.right.total, D₀.body.total, mul_one] using D₀.jointRead X 1
  refine ⟨s, ⟨a, fun X => ?_, hS⟩, ?_⟩
  · calc
      _ = ω.read (D.left.pull X) := ha X
      _ = τ.read (Φ.pull (D.left.pull X)) := hω _
      _ = τ.read (D₀.bank.left.pull (D₀.cuts.read _ X)) := by rw [hm]
      _ = ρ.read (isometry U (D₀.channel.pull (D₀.bank.left.pull (D₀.cuts.read _ X)))) := hτ _
      _ = _ := by rw [hbank, hα']; rfl
  · let inc := Canonical.BH.oldEntropy B.pair F i 120 - Canonical.BH.oldEntropy B.pair F i y
    have hscale : s / R ^ 2 - inc = (s - inc * R ^ 2) / R ^ 2 := by
      field_simp
    change |s / R ^ 2 - inc| ≤ η
    rw [hscale, abs_div, abs_of_pos (sq_pos_of_pos hR), div_le_iff₀ (sq_pos_of_pos hR)]
    change |s - inc * R ^ 2| + _ + _ + _ ≤ η * R ^ 2 at herr
    linarith only [herr, abs_nonneg (t - Canonical.BH.oldEntropy B.pair F i 120 * R ^ 2),
      abs_nonneg (u - (Canonical.BH.oldEntropy B.pair F i 120 * R ^ 2 - inc * R ^ 2)),
      abs_nonneg (v - 2 * (inc * R ^ 2))]

end QG.Scalar.Records
