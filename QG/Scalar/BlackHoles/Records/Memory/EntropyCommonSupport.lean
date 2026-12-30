import QG.Scalar.BlackHoles.Records.Memory.Occupied

/-! Entropy comparison on a common finite-dimensional subspace of a cut. -/

noncomputable section

namespace QG.Scalar.Records

open ScalarModel ScalarModel.RecordTape Witness Recognition

variable {H K : Hilbert}

/-- A common finite-dimensional support need not be a coordinate
subspace. Compress both states into the same isometric carrier before
applying the unhalved continuity bound. -/
theorem entropy_common_support (V : Iso H K) [FiniteDimensional ℂ H.E]
    {ρ σ : State K} (hρ : ρ.read (projector V) = 1) (hσ : σ.read (projector V) = 1)
    {δ : ℝ} (hd : predual ρ σ ≤ δ) (hδ : δ ≤ 1) :
    ∃ s t, EntropyRead ρ s ∧ EntropyRead σ t ∧
      |s-t| ≤ δ*(2+Real.log (Module.finrank ℂ H.E)-Real.log δ) := by
  obtain ⟨a,ha⟩ := compressedState_of_read_projector V ρ hρ
  obtain ⟨b,hb⟩ := compressedState_of_read_projector V σ hσ
  have hdist : predual a b ≤ δ := (predual_isometry V ha hb).symm.trans_le hd
  exact ⟨entropy a,entropy b,(EntropyRead_isometry V ha _).mpr (finiteEntropy a),
    (EntropyRead_isometry V hb _).mpr (finiteEntropy b),
    entropy_continuity (finiteEntropy a) (finiteEntropy b) hdist hδ⟩

/-- Restrict the same two final states to one actual cut before
compressing into their common range. The channel loss and the rank use
the actual cut algebra without requiring diagonal support. -/
theorem cut_entropy_common_support {P : Tape} (d : Marginals P) (S : P.Part)
    (V : Iso H (d.H S)) [FiniteDimensional ℂ H.E] {ρ σ : State P.H}
    (hρ : ρ.read (d.read S (projector V)) = 1) (hσ : σ.read (d.read S (projector V)) = 1)
    {δ : ℝ} (hd : predual ρ σ ≤ δ) (hδ : δ ≤ 1) :
    ∃ s t, d.size ρ S s ∧ d.size σ S t ∧
      |s-t| ≤ δ*(2+Real.log (Module.finrank ℂ H.E)-Real.log δ) := by
  obtain ⟨a,ha⟩ := channelState (d.split S).left ρ
  obtain ⟨b,hb⟩ := channelState (d.split S).left σ
  have ha' : Reduced (d.read S) ρ a := fun T => (ha T).symm
  have hb' : Reduced (d.read S) σ b := fun T => (hb T).symm
  obtain ⟨s,t,hs,ht,hst⟩ := entropy_common_support V
    ((ha (projector V)).symm.trans hρ) ((hb (projector V)).symm.trans hσ)
    ((predual_all_cuts d S ha' hb').trans hd) hδ
  exact ⟨s,t,⟨a,ha',hs⟩,⟨b,hb',ht⟩,hst⟩

end QG.Scalar.Records
