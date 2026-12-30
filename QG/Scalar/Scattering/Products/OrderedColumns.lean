import QG.Scalar.Scattering.Products.OrderedIncidentBound
import QG.Scalar.Scattering.Products.OrderedProducts
import QG.Scalar.Scattering.Products.OrderedResponseRecover
import QG.Scalar.Scattering.Products.OrderedMarkRemoval

/-! Exact ordered end columns on the physical cut.
The two commutations on the raw products also hold after division.
Their tensor recurrence gives the norm bound before symmetrization. -/

noncomputable section
namespace QG.Scalar.Scattering
open ScalarModel Boson

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {n : ℕ}

/-- The recursion takes place before transport by the field identification
and before the final factorial normalization. -/
structure OrderedCoefficients (p : Packets x) (S : Sectors x.H) (T : Op x.H)
    (j : Fin n → MarkKind) (g : Fin n → Amp) (b : Finset (Fin n) → x.H.E) : Prop where
  empty : b ∅ = S.vac
  low : ∀ A, b A ∈ orderedLow S (2*A.card)
  step : ∀ A, A ≠ ∅ → b A = orderedRecover S (2*n+6)
    (orderedTensorResponse (H := x.H) (Complex.I • orderedCrossing S T (2*n+6))
      (-(orderedOpening S T).adjoint) (fun i => p.single (g i))
      (fun i => markComplex (j i) (orderedShift S) (g i)) b A)

/-- In addition to the canonical end conditions, the bound is uniform
in time and the product formula holds on the entire amplitude space. -/
structure OrderedColumns (S : Sectors x.H) (T : Op x.H) (M : Ends z) : Prop where
  uniform : ∀ n j, ∃ B : ℝ, 0 ≤ B ∧
    ∀ t u, Ordered (cartesian c u) → ‖M.C n j t u‖ ≤ B * normSector (cartesian c u)
  product : ∀ n (j : Fin n → MarkKind) t (g : Fin n → Amp), (∀ i, Amplitude (g i)) →
    ∃ b, OrderedCoefficients p S T j (fun i => freeFlight t (z.undo (j i) (g i))) b ∧
      M.C n j t (invariant c (productLabel g)) =
        (Real.sqrt (n.factorial : ℝ))⁻¹ • x.J (b Finset.univ)

variable (p) (S : Sectors x.H) (T : Op x.H) (hF : x.F = S.fock c.hbar)
  {A : Shear c} (hT : OrderedVertex S A T) (B : WhiteBasis)
  (hx : x.θ.boundary = A.boundary S B) (ho : x.J S.vac = x.o) (z)

include hF hT hx ho

theorem exists_orderedCoefficients (j : Fin n → MarkKind)
    (g : Fin n → Amp) (hg : ∀ i, Amplitude (g i)) :
    ∃ b, OrderedCoefficients p S T j g b ∧
      Divided z j g ((Real.sqrt (n.factorial : ℝ))⁻¹ • x.J (b Finset.univ)) := by
  obtain ⟨a, b, ha, hp, hl, hb, hlow, hd⟩ :=
    exists_orderedProducts p S T hF hT B hx ho z j g hg
  have hcard (U : Finset (Fin n)) : U.card ≤ n := by simpa using Finset.card_le_univ U
  refine ⟨b, ⟨orderedDivision_empty S.vac_unit ha hb, hlow, ?_⟩, hd⟩
  refine orderedResponseRecover S T (2*n+6)
    (fun i => orderedMark p S T (2*n+6) (j i) (g i)) _ _ ha hp hb ?_ ?_ ?_
  · intro U
    exact orderedLow_mono S (by have := hcard U; omega) (hlow U)
  · intro h U i
    exact orderedMark_first p hT hF h (j i) (hg i) (by have := hcard U; omega) (hl U)
  · intro h U i k
    exact orderedMark_second p hT hF B h (j i) (j k) (hg i) (hg k)
      (by have := hcard U; omega) (hl U)

theorem exists_orderedColumns : ∃ M : Ends z, OrderedColumns S T M := by
  classical
  let v (n : ℕ) (j : Fin n → MarkKind) (t : ℝ) (g : Fin n → Amp) (i : Fin n) :=
    freeFlight t (z.undo (j i) (g i))
  have h (n : ℕ) (j : Fin n → MarkKind) (t : ℝ) (g : Fin n → Amp)
      (hg : ∀ i, Amplitude (g i)) :=
    exists_orderedCoefficients p z S T hF hT B hx ho j (v n j t g)
      (fun i => incident_valid z (j i) t (hg i))
  choose! b hb hd using h
  let d (n : ℕ) (j : Fin n → MarkKind) (t : ℝ) (g : Fin n → Amp) :=
    (Real.sqrt (n.factorial : ℝ))⁻¹ • x.J (b n j t g Finset.univ)
  have hbound (n : ℕ) (j : Fin n → MarkKind) : OrderedBound Finset.univ (d n j) := by
    have hzero : OrderedBound ∅ (fun t g => b n j t g ∅) :=
      (OrderedBound.empty S.vac).congr fun t g hg => (hb n j t g hg).empty.symm
    apply orderedNormalize_bound (x := x)
    exact orderedBound_of_recursion (H := x.H) (Complex.I • orderedCrossing S T (2*n+6))
      (-(orderedOpening S T).adjoint) (orderedRecover S (2*n+6))
      (fun i t g => p.single (v n j t g i))
      (fun i t g => markComplex (j i) (orderedShift S) (v n j t g i))
      (fun U t g => b n j t g U)
      (fun i => (orderedIncident_bound z S hF j i).1)
      (fun i => (orderedIncident_bound z S hF j i).2) hzero
      (fun U hU t g hg => (hb n j t g hg).step U hU) Finset.univ
  obtain ⟨M, hM, hnorm⟩ := orderedEnds z d hbound hd
  exact ⟨M, hnorm, fun n j t g hg => ⟨b n j t g, hb n j t g hg, hM n j t g hg⟩⟩

end QG.Scalar.Scattering
