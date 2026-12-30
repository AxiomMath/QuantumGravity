import QG.Scalar.Scattering.DatedPackets.DatedFlightJoining
import QG.Scalar.Scattering.DatedPackets.DatedFlightMark
import QG.Scalar.Scattering.DatedPackets.DatedFlightOccupations
import QG.Scalar.Scattering.Transport.FieldCutPair

/-! The two physical coefficients of weight one, including the
normalization, the free phases and the species mark of every slot. -/

noncomputable section

open Finset
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T : Op x.H} {M : Ends z}
    {n : ℕ} {j : Fin n → MarkKind}

theorem DatedFlightColumns.first_product (D : DatedFlightColumns z S T j)
    (hF : x.F = S.fock c.hbar) (t : ℝ) (g : Fin n → Amp) (hg : ∀ i, Amplitude (g i))
    (h : realFrameSpace) :
    let q := fun i => freeFlight t (z.undo (j i) (g i))
    let u := fun i => p.single (q i)
    let r := fun i => p.single (fun k a => datedFlightMark (j i) a * q i k a)
    let U := fun i => ⟪orderedPower S 1 h, u i⟫_ℂ
    let v := D.C 1 t (invariant c (productLabel g))
    let d := (Real.sqrt (n.factorial : ℝ))⁻¹
    ⟪orderedPower S (n+1) h, v⟫_ℂ =
      (d : ℂ) * datedFlightSingles U (fun i => Complex.I * ⟪orderedPower S 2 h, T (r i)⟫_ℂ) univ ∧
    ⟪orderedPower S (n-1) h, v⟫_ℂ =
      (d : ℂ) * datedFlightPairs U (datedFlightJoin S T u r h) univ := by
  intro q u r U v d
  have hq : ∀ i, Amplitude (q i) := fun i => incident_valid z (j i) t (hg i)
  have hr : (fun i => markComplex (j i) (orderedShift S) (q i)) = r :=
    funext fun i => (datedFlight_mark p S hF (j i) (hq i)).2
  have hu : ∀ i, orderedCount S 1 (u i) = u i := fun i => orderedCount_one_single p hF (hq i)
  have hN : (univ : Finset (Fin n)).card ≤ 2*n+6 := by simp; omega
  have ho := datedFlight_opening S T (2*n+6) u r univ hN h
  have hj := datedFlight_joining S T (2*n+6) u r hu univ hN h
  simp only [card_univ, Fintype.card_fin] at ho hj
  have hv : v = (d : ℂ) • datedFlightWeight S T (2*n+6) u r univ 1 := by
    rw [← hr]
    exact (D.product 1 t g hg).trans (RCLike.real_smul_eq_coe_smul (K := ℂ) d _)
  rw [hv, inner_smul_right, inner_smul_right, ho, hj]
  exact ⟨rfl, rfl⟩

/-- On a pair the entire three-particle part is exactly the first opening. -/
theorem DatedFlightColumns.pair_three {i : Fin 2 → MarkKind}
    (D : DatedFlightColumns z S T i) (hm : OrderedColumns S T M)
    (t : ℝ) {u : Sector 2} (hu : Ordered (cartesian c u)) :
    orderedCount S 3 (x.J.symm (M.C 2 i t u)) = orderedCount S 3 (D.C 1 t u) := by
  have hz (k : ℕ) (hk : k % 2 = 0) : orderedCount S 3 (D.C k t u) = 0 := by
    by_contra h
    have := D.count hu t k 3 h
    omega
  rw [D.sum_eq hm t hu, map_sum]
  simp only [sum_range_succ, sum_range_zero, zero_add, hz 0 rfl, hz 2 rfl, add_zero]

/-- On a triple only weight three can correct the first join at count two. -/
theorem DatedFlightColumns.triple_two {i : Fin 3 → MarkKind}
    (D : DatedFlightColumns z S T i) (hm : OrderedColumns S T M)
    (t : ℝ) {u : Sector 3} (hu : Ordered (cartesian c u)) :
    orderedCount S 2 (x.J.symm (M.C 3 i t u)) =
      orderedCount S 2 (D.C 1 t u) + orderedCount S 2 (D.C 3 t u) := by
  have hz (k : ℕ) (hk : k % 2 = 0) : orderedCount S 2 (D.C k t u) = 0 := by
    by_contra h
    have := D.count hu t k 2 h
    omega
  rw [D.sum_eq hm t hu, map_sum]
  simp only [sum_range_succ, sum_range_zero, zero_add, hz 0 rfl, hz 2 rfl, add_zero]

end QG.Scalar.Scattering
