import QG.Scalar.Scattering.DatedPackets.DatedFlightRow
import QG.Scalar.Scattering.DatedPackets.DatedResidueMaps
import QG.Scalar.Scattering.DatedPackets.DatedResidueCancel

/-! Index the actual flight coefficients before any cancellations between
paths. The order of the first and second colours is fixed. -/

noncomputable section

open Filter MeasureTheory Set Finset
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T : Op x.H} {M : Ends z}
    {n : ℕ} {j : Fin n → MarkKind}
variable {L r : ℝ}

structure DatedPath (n : ℕ) where
  shear : ℕ
  first : ℕ
  second : ℕ
  slots : Finset (Fin n)
  deriving DecidableEq

namespace DatedPath

def cubics (e : DatedPath n) := e.shear + e.first + e.second

def weight (e : DatedPath n) := e.cubics + 2 * e.slots.card

def base (n : ℕ) : DatedPath n := ⟨0,0,0,∅⟩

/-- Keep all residue choices at this point including those to be
discarded by their norm price. -/
def paths (n d : ℕ) : Finset (DatedPath n) :=
  ((Finset.range (n+1)).sigma fun k =>
    (Finset.range (d-k+1)).sigma fun b =>
      (Finset.range (d-k-b+1)) ×ˢ (Finset.univ : Finset (Finset (Fin n)))).map
    ⟨fun x => ⟨x.1,x.2.1,x.2.2.1,x.2.2.2⟩, by
      rintro ⟨k,b,a,J⟩ ⟨l,c,u,I⟩
      simp⟩

theorem mem {d : ℕ} (hd : n ≤ d) (e : DatedPath n) :
    e ∈ paths n d ↔ e.shear ≤ n ∧ e.cubics ≤ d := by
  rcases e with ⟨k,b,a,J⟩
  simp only [paths, Finset.mem_map, Sigma.exists, Prod.exists, mem_sigma, mem_product,
    Finset.mem_univ, and_true, Finset.mem_range, cubics]
  constructor
  · rintro ⟨k',b',a',J',h,he⟩
    change DatedPath.mk k' b' a' J' = DatedPath.mk k b a J at he
    cases he
    change k < n+1 ∧ b < d-k+1 ∧ a < d-k-b+1 at h
    omega
  · rintro ⟨hk,hd'⟩
    refine ⟨k,b,a,J,?_,rfl⟩
    omega

theorem sum {E : Type} [AddCommMonoid E] (d : ℕ) (F : DatedPath n → E) :
    ∑ e ∈ paths n d, F e =
      ∑ k ∈ Finset.range (n+1), ∑ b ∈ Finset.range (d-k+1), ∑ a ∈ Finset.range (d-k-b+1),
        ∑ J : Finset (Fin n), F ⟨k,b,a,J⟩ := by
  simp only [paths, Finset.sum_map, sum_sigma, sum_product]
  rfl

theorem weight_zero (e : DatedPath n) : e.weight = 0 ↔ e = base n := by
  rcases e with ⟨k,b,a,J⟩
  simp [weight, cubics, base, and_assoc]

/-- The marked column at a single path, before the lower shift and insertion. -/
def column (e : DatedPath n) (D : DatedFlightColumns z S T j) (Γ : Fin 2 → Spectrum x.H)
    (P : DatedResidueMaps z j L r) (t : ℝ) (u : Sector n) : x.H.E :=
  D.row Γ e.shear e.first e.second t ((P.piece e.slots).act u)

theorem base_column (D : DatedFlightColumns z S T j) (Γ : Fin 2 → Spectrum x.H)
    (P : DatedResidueMaps z j L r) (hF : x.F = S.fock c.hbar)
    (t : ℝ) {u : Sector n} (hu : Ordered (cartesian c u)) :
    (base n).column D Γ P t u = p.inject n u := by
  change x.F.free (-t) (datedColourPair c Γ 0 0 (D.C 0 t (P.forward.act u))) = _
  rw [datedColourPair, datedColourTerm_zero, datedColourTerm_zero, D.cancel hF P.forward t hu]
  simpa only [neg_neg] using delay_free_cancel x (-t) (p.inject n u)

end DatedPath
end QG.Scalar.Scattering
