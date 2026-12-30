import QG.Scalar.Scattering.DatedPackets.DatedFlightColumns
import QG.Scalar.Scattering.DatedPackets.DatedFlightParity
import QG.Scalar.Scattering.Products.OrderedComparison

/-! Exact occupation changes of the shear expansion on the physical
ordered columns. In particular a first-degree correction can only
split or join one pair. -/

noncomputable section
open Finset

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T : Op x.H} {M : Ends z}
    {n : ℕ} {j : Fin n → MarkKind}

namespace DatedFlightColumns
variable (D : DatedFlightColumns z S T j)

theorem free_product (hF : x.F = S.fock c.hbar)
    (t : ℝ) (g : Fin n → Amp) (hg : ∀ i, Amplitude (g i)) :
    D.C 0 t (invariant c (productLabel g)) =
      x.F.free t (p.inject n (invariant c (productLabel (fun i => z.undo (j i) (g i))))) := by
  let q := fun i => z.undo (j i) (g i)
  have hq : ∀ i, Amplitude (q i) := fun i => (z.positive _ _ (hg i)).2.1
  have he := ordered_free_identify p S hF hq t
    (datedFlightWeight_free S T (2*n+6) (fun i => p.single (freeFlight t (q i)))
      (fun i => markComplex (j i) (orderedShift S) (freeFlight t (q i)))
      univ (by simp; omega))
  have hpos : 0 < Real.sqrt (n.factorial : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos n)
  rw [D.product 0 t g hg]
  unfold datedFlightProduct
  dsimp only
  rw [he, inv_smul_smul₀ hpos.ne']

theorem count {u : Sector n} (hu : Ordered (cartesian c u)) (t : ℝ) (k m : ℕ)
    (h : orderedCount S m (D.C k t u) ≠ 0) :
    (n ≠ 0 → 0 < m) ∧ m ≤ n + k ∧ n ≤ m + k ∧ (m + k) % 2 = n % 2 := by
  by_contra he
  apply h
  refine datedFlight_vanish (fun v => orderedCount S m (D.C k t v))
    (B := ‖orderedCount S m‖ * D.price k) ?_ ?_ ?_ hu
  · intro v hv
    rw [mul_assoc]
    exact ((orderedCount S m).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (D.bound k t v hv) (norm_nonneg _))
  · intro v d hv hd a
    rw [D.linear k t v d hv hd a, map_add, map_smul]
  · intro g hg
    rw [D.product k t g hg]
    simp only [datedFlightProduct, RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul]
    apply smul_eq_zero_of_right
    by_contra hne
    have hb := datedFlightWeight_count S T (2*n+6)
      (fun i => p.single (freeFlight t (z.undo (j i) (g i))))
      (fun i => markComplex (j i) (orderedShift S) (freeFlight t (z.undo (j i) (g i))))
      univ k m hne
    simp only [card_univ, Fintype.card_fin] at hb
    exact he ⟨fun hn => hb.1 (by
      intro hzero
      have hc := congrArg Finset.card hzero
      simp only [card_univ, Fintype.card_fin, card_empty] at hc
      exact hn hc), hb.2⟩

theorem low {u : Sector n} (hu : Ordered (cartesian c u)) (t : ℝ) (k : ℕ) :
    D.C k t u ∈ orderedLow S (n+k) :=
  fun m hm => by_contra fun h => hm.not_ge (D.count hu t k m h).2.1

theorem first {u : Sector n} (hu : Ordered (cartesian c u)) (t : ℝ) (hn : 0 < n) :
    D.C 1 t u = orderedCount S (n+1) (D.C 1 t u) + orderedCount S (n-1) (D.C 1 t u) := by
  let v := D.C 1 t u
  have hs : HasSum (fun m => orderedCount S m v) v := wickVertexDyadic_numberSector_sum S v
  have ht : HasSum (fun m => orderedCount S m v)
      (∑ m ∈ ({n+1,n-1} : Finset ℕ), orderedCount S m v) :=
    hasSum_sum_of_ne_finset_zero (s := {n+1,n-1})
    (f := fun m => orderedCount S m v) (by
      intro m hm
      by_contra h
      have := D.count hu t 1 m h
      simp only [mem_insert, mem_singleton] at hm
      omega)
  have he := hs.unique ht
  rw [sum_insert (by simp; omega), sum_singleton] at he
  exact he

end DatedFlightColumns

end QG.Scalar.Scattering
