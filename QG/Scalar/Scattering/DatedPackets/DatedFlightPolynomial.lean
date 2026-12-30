import QG.Scalar.Scattering.DatedPackets.DatedFlightWeights

/-! Exact reconstruction of the pulled-back physical product on every
factorized label by the finite list of graded coefficients. -/

noncomputable section

open Finset
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson

variable {H : Hilbert} {n : ℕ} (S : Sectors H) (T : Op H) (N : ℕ)
    (u r : Fin n → H.E)

open private datedFlightStep_congr from QG.Scalar.Scattering.DatedPackets.DatedFlightWeights

private theorem datedFlightStep_sum (A : Finset (Fin n)) (L : ℕ)
    (b d : ℕ → Finset (Fin n) → H.E) :
    (∑ k ∈ range L, datedFlightStep S T N u r (b k) (d k) A) =
      datedFlightStep S T N u r (fun U => ∑ k ∈ range L, b k U)
        (fun U => ∑ k ∈ range L, d k U) A := by
  unfold datedFlightStep
  rw [← map_sum, sum_comm]
  apply congrArg (orderedRecover S N)
  refine sum_congr rfl fun i _ => ?_
  simp only [sum_add_distrib, map_sum]
  rw [sum_comm (s := range L) (t := A.filter (· < i))]

private theorem datedFlightWeight_sum (b : Finset (Fin n) → H.E) (h0 : b ∅ = S.vac)
    (hb : ∀ A, A ≠ ∅ → b A = datedFlightStep S T N u r b b A)
    (A : Finset (Fin n)) (L : ℕ) (hL : A.card ≤ L) :
    b A = ∑ k ∈ range (L+1), datedFlightWeight S T N u r A k := by
  induction A using Finset.strongInductionOn generalizing L with
  | _ A ih =>
    by_cases hA : A = ∅
    · subst A
      simp [h0, datedFlightWeight_empty]
    rw [hb A hA]
    simp_rw [datedFlightWeight_step S T N u r hA]
    rw [datedFlightStep_sum]
    apply datedFlightStep_congr
    · exact fun U hU => ih U hU L ((card_lt_card hU).le.trans hL)
    · intro U hU
      cases L with
      | zero => have := card_lt_card hU; omega
      | succ L =>
        rw [sum_range_succ']
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, ite_true, add_zero]
        exact ih U hU L (by have := card_lt_card hU; omega)

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T : Op x.H} {M : Ends z}

/-- Degree in the shear on the actual corrected and freely flown label. -/
def datedFlightProduct (z : Residues p f w) (S : Sectors x.H) (T : Op x.H)
    (j : Fin n → MarkKind) (t : ℝ) (g : Fin n → Amp) (k : ℕ) : x.H.E :=
  let q := fun i => freeFlight t (z.undo (j i) (g i))
  (Real.sqrt (n.factorial : ℝ))⁻¹ • datedFlightWeight S T (2*n+6)
    (fun i => p.single (q i)) (fun i => markComplex (j i) (orderedShift S) (q i)) univ k

theorem OrderedColumns.flightProduct (hm : OrderedColumns S T M)
    (j : Fin n → MarkKind) (t : ℝ) (g : Fin n → Amp) (hg : ∀ i, Amplitude (g i)) :
    x.J.symm (M.C n j t (invariant c (productLabel g))) =
      ∑ k ∈ range (n+1), datedFlightProduct z S T j t g k := by
  obtain ⟨b,hb,hprod⟩ := hm.product n j t g hg
  let q := fun i => freeFlight t (z.undo (j i) (g i))
  have he := datedFlightWeight_sum S T (2*n+6)
    (fun i => p.single (q i)) (fun i => markComplex (j i) (orderedShift S) (q i))
    b hb.empty hb.step univ n (by simp)
  rw [hprod, RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul,
    LinearIsometryEquiv.symm_apply_apply, ← RCLike.real_smul_eq_coe_smul, he, Finset.smul_sum]
  rfl

end QG.Scalar.Scattering
