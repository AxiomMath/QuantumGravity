import QG.Scalar.Scattering.Products.OrderedRescale
import QG.Scalar.Scattering.Products.OrderedStationary
import QG.Scalar.Scattering.Trees.Recoil.FiveRecoilProduction

/-! Three-graviton probabilities on the constructed ends. The fast
amplitude theorem supplies the numerators on both date sequences.
The denominators follow from uniform small-scale comparison. -/

noncomputable section
open Filter
open scoped Topology ComplexOrder ComplexConjugate
namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
  {w : Field x} {z : Residues p f w} {M : Ends z}
  {S : Sectors x.H} {T : Op x.H} {A : Shear c}

theorem OrderedColumns.probabilities (hm : OrderedColumns S T M)
    (hT : OrderedVertex S A T) (hF : x.F = S.fock c.hbar)
    (hw : CompleteWaves p f) (hf : Canonical.FiveLegs M) :
    BothProbabilities M := by
  intro d hd
  have hhard := five_hard d (199/10000) hd (by constructor <;> norm_num)
  obtain ⟨δ, hδ, hard, positive⟩ :=
    (eventually_mem_nhdsWithin.and (hhard.and (five_brackets_at_packet_centre p d hd))).exists
  refine ⟨δ, hδ, five_packets p d δ hd hδ hard, ?_⟩
  rintro u v ⟨huv, hu, hv⟩
  refine ⟨positive u v huv, ?_⟩
  intro a t ha i j dated
  obtain ⟨hs, ht, hsc, htt⟩ := aroundFive_packets c huv hard
  have hsc' : ∀ r ∈ ({u} : Set (Sector 2)), ScalarPair r := by simpa using hsc
  have htt' : ∀ r ∈ ({v} : Set (Sector 3)), TensorTriple r := by simpa using htt
  have ho := (hs.1 u rfl).2.1
  have ho' := (ht.1 v rfl).2.1
  have both (b : ℕ → Dates) (hb : fastDates a b) (l : EndKind 2) (r : EndKind 3) :
      Tendsto (fun k => observedProbability M l r (rescalePacket (a k) u)
        (rescalePacket (a k) v) (some (b k)) / (a k)^6) atTop (𝓝 (‖bracketTree p u v‖^2)) ∧
      Tendsto (fun k => observedProbability M r l (rescalePacket (a k) v)
        (rescalePacket (a k) u) (some (b k)) / (a k)^6) atTop (𝓝 (‖bracketTree p u v‖^2)) := by
    have ns := hm.testedNorm hT hF l ho hu hb.1 b
    have nt := hm.testedNorm hT hF r ho' hv hb.1 b
    have he := five_hardError_dated M hf hard hs ht hsc' htt'
      (Set.mem_singleton u) (Set.mem_singleton v) hb l r
    let date := fun k => some (b k)
    constructor
    · exact observed_limit M (by decide) l r u v a date hb.1
        (trial_orthogonal p (by decide) ho' ho hb.1) (ns false true) (nt true true)
        (fun ε hε => (he ε hε).mono fun _ h => h.1)
    · have rev := observed_limit M (by decide) r l v u a date hb.1
        (trial_orthogonal p (by decide) ho ho' hb.1) (nt false true) (ns true true)
        (fun ε hε => (he ε hε).mono fun _ h => h.2.1)
      rw [bracketTree_adjoint p (by decide) (by decide) u v, Complex.norm_conj] at rev
      exact rev
  cases dated with
  | true => exact both t ha i j
  | false =>
    exact ⟨ordered_stationary M hw i j u v ha _ (fun b hb => (both b hb none none).1),
      ordered_stationary M hw j i v u ha _ (fun b hb => (both b hb none none).2)⟩

end QG.Scalar.Scattering
