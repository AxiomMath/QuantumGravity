import QG.Scalar.Fields.Peierls.WaitMarkedTangent
import QG.Scalar.Dynamics.Einstein.Fluctuations.SignedPull

/-! Endpoint tangent transport for the exact suffixes of a matched history. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Interval

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel
open QG.Scalar.Geometry (AmpCore EinsteinFlow TangentBound tangentId boundedReal_congr followTakeSucc)
open QG.Scalar.Geometry.DifferenceProof (mapValid)
open QG.Scalar.Fields (matchedEinstein_wait_marked_tangent)
open private markedDate from QG.Scalar.Fields.Peierls.WaitMarkedTangent

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The matched signed tangent carries both exact suffix labels at the
endpoint and agrees on the amplitude core with the forward and reverse
Einstein tangents. Completed prefixes use the identity tangent. -/
theorem orbit_matched_suffix {c : Constants} (F : EinsteinFlow c) :
    ∃ d > 0, d ≤ F.size ∧ ∃ τ > 0, τ ≤ F.time ∧ ∃ K ≥ 1,
      ∀ {x : Realized c} (e : Canonical.Background x),
        e.flow = F.flow → e.small ≤ d → e.time ≤ τ →
        ∀ {T : History → Tangent}, Canonical.Linearizes e T →
        ∀ {h : History}, Canonical.Regular e h → ∀ i : ℕ,
        ∃ R : Tangent, TangentBound K R ∧
          (∀ f, Amplitude f → R.inverse (suffixLabel T (fun _ => h) (i+1) 0 f) =ᵐ[volume]
            suffixLabel T (fun _ => h) i 0 f) ∧
          (∀ f, Amplitude f → R.direct (suffixLabel T (fun _ => h) i 0 f) =ᵐ[volume]
            suffixLabel T (fun _ => h) (i+1) 0 f) ∧
          (i < h.length → ∀ v, AmpCore c v →
            R.direct (toAmp c v) =ᵐ[volume] toAmp c (F.tangent (Canonical.restart e h i) v (waitTime h i)) ∧
            R.inverse (toAmp c v) =ᵐ[volume]
              toAmp c (F.tangent (Canonical.follow e (h.take (i+1))) v (-(waitTime h i)))) ∧
          (h.length ≤ i → R = tangentId) := by
  obtain ⟨d, hd, hdF, τ, hτ, hτF, K, hK, hMarked⟩ := matchedEinstein_wait_marked_tangent F
  refine ⟨d, hd, hdF, τ, hτ, hτF, K, hK, ?_⟩
  intro x e hflow hsmall htime T hT h hh i
  by_cases hi : i < h.length
  · have hEndpoint : waitTime h i ∈ uIcc 0 (waitTime h i) := right_mem_uIcc
    have hClose : atDate h i (waitTime h i) = h.take (i+1) := by
      rw [(markedDate e hh hi hEndpoint).2, List.take_succ_eq_append_getElem hi]
      simp only [waitTime, List.getElem?_eq_getElem hi, Option.getD_some, Prod.mk.eta]
    obtain ⟨U, hU, _, hFactor⟩ := hMarked e hflow hsmall htime hh hi
    let R := U (waitTime h i)
    obtain ⟨hR, hForward, hReverse⟩ := hU _ hEndpoint
    have hClosing := hFactor T hT _ hEndpoint
    rw [hClose] at hClosing
    let P := T (h.take i)
    let Q := T (h.take (i+1))
    have hInverse (f : Amp) (hf : Amplitude f) :
        R.inverse (suffixLabel T (fun _ => h) (i+1) 0 f) =ᵐ[volume]
          suffixLabel T (fun _ => h) i 0 f := by
      let u := (T h).inverse f
      let v := Q.direct u
      have hu : Amplitude u := mapValid (T h).continuous.2 hf
      have hv : Amplitude v := mapValid Q.continuous.1 hu
      have hInv : Amplitude (R.inverse v) := mapValid R.continuous.2 hv
      have hCommon : P.inverse (R.inverse v) =ᵐ[volume] u :=
        (hClosing v hv).symm.trans (Q.onto u hu).2
      exact ((P.onto _ hInv).1).symm.trans
        (boundedReal_congr P.continuous.1 (mapValid P.continuous.2 hInv) hu hCommon)
    refine ⟨R, hR, hInverse, ?_, ?_, fun hLength => (hi.not_ge hLength).elim⟩
    · intro f hf
      have hu := mapValid (T h).continuous.2 hf
      have hLeft := mapValid P.continuous.1 hu
      have hRight := mapValid Q.continuous.1 hu
      exact (boundedReal_congr R.continuous.1 hLeft (mapValid R.continuous.2 hRight)
        (hInverse f hf).symm).trans (R.onto _ hRight).1
    · intro _ v hv
      rw [followTakeSucc e hi]
      exact ⟨hForward v hv, hReverse v hv⟩
  · have hLength : h.length ≤ i := Nat.le_of_not_gt hi
    have hPrefix : h.take (i+1) = h.take i := by
      rw [List.take_of_length_le (hLength.trans (Nat.le_succ _)), List.take_of_length_le hLength]
    have hId (f : Amp) : normAmp f ≤ K * normAmp f :=
      le_mul_of_one_le_left (Real.sqrt_nonneg _) hK
    refine ⟨tangentId, ⟨hK, fun f _ => ⟨hId f, hId f⟩⟩, ?_, ?_, fun hi' => (hi hi').elim,
      fun _ => rfl⟩
    · intro f _
      simp only [tangentId, id_eq, suffixLabel, hPrefix]
      exact EventuallyEq.rfl
    · intro f _
      simp only [tangentId, id_eq, suffixLabel, hPrefix]
      exact EventuallyEq.rfl

end QG.Scalar.Dynamics.Einstein
