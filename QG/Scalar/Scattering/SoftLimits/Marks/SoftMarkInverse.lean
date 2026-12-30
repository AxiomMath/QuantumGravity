import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkSupport
import QG.Scalar.Scattering.DatedPackets.DatedRestoredEnd

/-! Inverting every residue slot preserves the entire closed momentum
support, including correlations between the two hard momenta. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition
open private datedRestore_comp datedRestore_product_ae
  from QG.Scalar.Scattering.DatedPackets.DatedRestoreSlot

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {n : ℕ} {j : Fin n → MarkKind} {L r : ℝ}

private theorem softMark_indicator (P : Set Space3) (g : Amp) :
    P.indicator g = fun k => ind P k • g k := by
  funext k
  by_cases hk : k ∈ P <;> simp [ind,hk]

private theorem softMark_slot (l : MarkKind) (L : ℝ) (b : Prop) [Decidable b]
    (z : Residues p f w) (g : Amp) (hg : Amplitude g) :
    let T := if b then datedResidueError z L l else z.z l
    Amplitude (T g) ∧ ∀ P : Set Space3, MeasurableSet P →
      T (P.indicator g) =ᵐ[volume] P.indicator (T g) := by
  dsimp only
  split
  · let d : Amp := fun k => if ‖k‖ ≤ 1/L then g k else 0
    have hd : Amplitude d := (datedFlight_single_mask p (1/L) hg).1
    refine ⟨amplitude_sub hd (z.positive _ _ hd).1,?_⟩
    intro P hP
    have he : (fun k => if ‖k‖ ≤ 1/L then P.indicator g k else 0) = P.indicator d := by
      funext k
      by_cases hk : k ∈ P <;> simp [d,hk]
    unfold datedResidueError
    rw [he,softMark_indicator,softMark_indicator]
    filter_upwards [z.multiplier l d hd _ (indBB hP)] with k hk
    exact (congrArg (ind P k • d k - ·) hk).trans (smul_sub _ _ _).symm
  · refine ⟨(z.positive _ _ hg).1,fun P hP => ?_⟩
    rw [softMark_indicator,softMark_indicator]
    exact z.multiplier l g hg _ (indBB hP)

private theorem softMark_inverse (z : Residues p f w) (j : Fin n → MarkKind) :
    Nonempty (DatedPacketMap c (fun i => z.undo (j i)) (∏ _i : Fin n, (2:ℝ))) := by
  have hInv (i : Fin n) (g) (hg : Amplitude g) := (z.positive (j i) _ hg).2.1
  refine datedPacket_tensor p _ _ (fun _ => by norm_num) hInv ?_
  intro i
  refine (exists_singleOperator p (fun g => p.single (z.undo (j i) g))
    ?_ (C := 2) (by norm_num) ?_).imp ?_
  · intro g h hg hh e
    rw [← single_linear p (hInv i g hg) (hInv i h hh)]
    exact (single_eq_iff p (hInv i _ (amplitude_add (amplitude_smul e hg) hh))
      (amplitude_add (amplitude_smul e (hInv i g hg)) (hInv i h hh))).mpr (undo_linear z _ hg hh e)
  · intro g hg
    rw [single_norm p (hInv i g hg)]
    exact undo_bound z _ hg
  · exact fun _ h => ⟨h.1,h.2.1⟩

set_option maxHeartbeats 900000 in
theorem DatedResidueMaps.restore_closed (P : DatedResidueMaps z j L r)
    (J : Finset (Fin n)) {u : Sector n} (hu : Ordered (cartesian c u))
    {K : Set (Shell n)} (hK : IsClosed K)
    (hs : ∀ᵐ q ∂volume, cartesian c u q ≠ 0 → q ∈ K)
    {R : ℝ} (hb : ∀ᵐ q ∂volume, cartesian c u q ≠ 0 → ∀ i, ‖q i‖ ≤ R) :
    ∃ v : Sector n, Ordered (cartesian c v) ∧
      (∀ᵐ q ∂volume, cartesian c v q ≠ 0 → q ∈ K) ∧
      cartesian c (P.forward.act v) =ᵐ[volume] cartesian c ((P.piece J).act u) := by
  obtain ⟨I⟩ := softMark_inverse z j
  let slot (i : Fin n) : Amp → Amp := if i ∈ J then datedResidueError z L (j i) else z.z (j i)
  let A : DatedPacketMap c slot (2^n * r^(2*J.card)) := P.piece J
  have hSlot (i) (g) (hg : Amplitude g) : Amplitude (slot i g) :=
    (softMark_slot (j i) L (i ∈ J) z g hg).1
  have hInv (i) (g) (hg : Amplitude g) := (z.positive (j i) (slot i g) (hSlot i g hg)).2.1
  let U := datedRestore_comp I A (by positivity) hSlot
  let T := datedRestore_comp P.forward U (by positivity) hInv
  let T' : DatedPacketMap c slot (2^n * ((∏ _i : Fin n, (2:ℝ)) * (2^n * r^(2*J.card)))) :=
    { act := T.act
      ordered := T.ordered
      bound := T.bound
      linear := T.linear
      product := fun g hg => (T.product g hg).trans (datedRestore_product_ae
        (fun i => (z.positive (j i) _ (hSlot i _ (hg i))).2.2.1)) }
  refine ⟨U.act u,U.ordered _ hu,?_,T'.agree A hu hb⟩
  have hs' := A.closed_support
    (fun i g hg => (softMark_slot (j i) L (i ∈ J) z g hg).2) hK hu hs
  refine I.closed_support ?_ hK (A.ordered _ hu) hs'
  intro i g hg Q hQ
  rw [softMark_indicator,softMark_indicator]
  exact undo_multiplier z _ hg _ (indBB hQ)

end QG.Scalar.Scattering
