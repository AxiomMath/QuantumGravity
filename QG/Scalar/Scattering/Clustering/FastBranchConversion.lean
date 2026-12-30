import QG.Scalar.Scattering.Clustering.FastCalibratedConversion
import QG.Scalar.Scattering.Clustering.FastScalarOpening
import QG.Scalar.Scattering.DatedPackets.FastTensorJoin

/-! Both conversion limits for the sharp columns with the measured
cubic coefficients. The wave formulas supply the energy, spin and
convergence properties of both corrections. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical Fields RadialRegistration

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {f : Factors x} {W : RadialDelay.Windows} {start : ℝ}
    {w : Field x} {z : Residues p f w}

theorem RadialRegistration.Calibrated.conversion_branches (h : Calibrated p A f W start)
    (ha : Assigned x f) (R : RadialProduct.Data p A f) (hp : LowerClockPrescription R.low)
    (gain : LowerGainOrdinaryRows p A) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (M : Ends z)
    {P : Set (Shell 2)} {Q : Set (Shell 3)} {F : Set (Sector 2)} {G : Set (Sector 3)}
    (hard : Hard P Q) (hF' : SmoothPackets c F P) (hG : SmoothPackets c G Q)
    (hsc : ∀ u ∈ F, ScalarPair u) (hten : ∀ v ∈ G, TensorTriple v)
    {a : ℕ → ℝ} {t : ℕ → Dates} (ht : fastDates a t) (out : Bool)
    (u : ℕ → Sector 2) (v : ℕ → Sector 3) (hu : ∀ j, u j ∈ F) (hv : ∀ j, v j ∈ G)
    {δ B : ℝ} (hδ : 0 < δ) (hB : 0 < B)
    (hP : ∀ k ∈ P, ∀ j, ‖k j‖ ∈ Icc (c.hbar * δ) (c.hbar * B))
    (hQ : ∀ k ∈ Q, ∀ j, ‖k j‖ ∈ Icc (c.hbar * δ) (c.hbar * B))
    {cut : ShearCut} {D : RareGapCut} {U V : ℕ → x.H.E}
    (hn : ∀ j, x.F.number.P {3} (U j) = U j ∧ x.F.number.P {2} (V j) = V j)
    (hsplit : FastScalarOpening x cut D δ B a
      (fun j => if out then (t j).outgoing else (t j).incoming) u U)
    (hjoin : FastTensorJoin x cut D a
      (fun j => if out then (t j).incoming else (t j).outgoing) v V) :
    let r := fun j => if out then (t j).outgoing else (t j).incoming
    let s := fun j => if out then (t j).incoming else (t j).outgoing
    Tendsto (fun j => ⟪datedEnergyColumn M none (s j) (rescalePacket (a j) (v j)),
      datedLower R.low (r j) ((a j : ℂ) • x.F.scaling (a j)⁻¹ (U j))⟫_ℂ /
      (a j : ℂ)^3) atTop (𝓝 0) ∧
    Tendsto (fun j => ⟪datedLower R.low (s j) ((a j : ℂ) • x.F.scaling (a j)⁻¹ (V j)),
      datedEnergyColumn M none (r j) (rescalePacket (a j) (u j))⟫_ℂ /
      (a j : ℂ)^3) atTop (𝓝 0) := by
  intro r s
  obtain ⟨hi,ho⟩ := fastDates_both ht
  have hr : Tendsto (fun j => a j * r j) atTop (times out) := by
    cases out
    · exact hi
    · exact ho
  have hs : Tendsto (fun j => -(a j * s j)) atTop (cocompact ℝ) := by
    cases out
    · exact (tendsto_neg_atTop_atBot.comp ho).mono_right atBot_le_cocompact
    · exact (tendsto_neg_atBot_atTop.comp hi).mono_right atTop_le_cocompact
  obtain ⟨hU,hw⟩ := hsplit.limit hard.1 hF' hδ hB hP ht.1 out hr hu (fun j => (hn j).1)
  obtain ⟨hV,hspin,hz⟩ := hjoin.limit hard.2.1 hG hδ hB hQ ht.1 hs hv (fun j => (hn j).2)
  exact h.conversion ha R hp gain S hF M hard hF' hG hsc hten ht out u v hu hv U V
    (fun j => ⟨(hU j).1,hV j⟩) hn (fun j => (hU j).2) hspin hw hz

end QG.Scalar.Scattering
