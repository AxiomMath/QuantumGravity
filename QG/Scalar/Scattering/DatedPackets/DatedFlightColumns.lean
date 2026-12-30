import QG.Scalar.Scattering.DatedPackets.DatedFlightGram
import QG.Scalar.Scattering.Products.OrderedUniform

/-! The graded expansion on arbitrary ordered packets by density in the
Cartesian sector norm. All extensions use the same physical residues
and the actual vacuum division at every date. -/

noncomputable section

open Finset Filter

namespace QG.Scalar.Scattering
open ScalarModel Boson

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T : Op x.H} {M : Ends z}
    {n : ℕ} {j : Fin n → MarkKind}

theorem datedFlight_vanish {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : Sector n → E) {B : ℝ}
    (hb : ∀ v, Ordered (cartesian c v) → ‖F v‖ ≤ B * normSector (cartesian c v))
    (hl : ∀ v d, Ordered (cartesian c v) → Ordered (cartesian c d) →
      ∀ a : ℂ, F (a • v + d) = a • F v + F d)
    (hp : ∀ g : Fin n → Amp, (∀ i, Amplitude (g i)) → F (invariant c (productLabel g)) = 0)
    {u : Sector n} (hu : Ordered (cartesian c u)) : F u = 0 := by
  by_contra h
  have hlim := ordered_uniform (atTop : Filter ℕ) (Set.univ : Set Unit)
    (fun _ _ => F) (RingHom.id ℂ) (Eventually.of_forall fun _ _ _ => hl)
    ⟨|B| + 1, by positivity, Eventually.of_forall fun _ _ _ v hv =>
      (hb v hv).trans (mul_le_mul_of_nonneg_right
        ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one)) (Real.sqrt_nonneg _))⟩
    (fun g hg _ hε => Eventually.of_forall fun _ _ _ => by
      rw [hp g (fun i => (hg i).1), norm_zero]
      exact hε)
    (ordered_compact_singleton hu) _ (norm_pos_iff.mpr h)
  exact lt_irrefl _ (hlim.exists.choose_spec () (Set.mem_univ _) u rfl)

/-- Uniformly bounded extensions of the actual shear coefficients. -/
structure DatedFlightColumns (z : Residues p f w) (S : Sectors x.H) (T : Op x.H)
    (j : Fin n → MarkKind) where
  C : ℕ → ℝ → Sector n → x.H.E
  price : ℕ → ℝ
  bound : ∀ k t u, Ordered (cartesian c u) → ‖C k t u‖ ≤ price k * normSector (cartesian c u)
  linear : ∀ k t u v, Ordered (cartesian c u) → Ordered (cartesian c v) →
    ∀ a : ℂ, C k t (a • u + v) = a • C k t u + C k t v
  product : ∀ k t g, (∀ i, Amplitude (g i)) →
    C k t (invariant c (productLabel g)) = datedFlightProduct z S T j t g k

theorem datedFlight_columns (z : Residues p f w) (S : Sectors x.H) (T : Op x.H)
    (hF : x.F = S.fock c.hbar) (j : Fin n → MarkKind) :
    Nonempty (DatedFlightColumns z S T j) := by
  choose B hB hd using datedFlightProduct_bound z S T hF j
  choose C hprod hb using fun k t => orderedExtension (H := x.H) c
    (fun g => datedFlightProduct z S T j t g k) (hB k) (hd k t)
  exact ⟨C,B,fun k t u hu => (hb k t u hu).1,
    fun k t u v hu hv => (hb k t u hu).2 v hv,hprod⟩

/-- At degree n the sum is exact on the entire ordered packet space. -/
theorem DatedFlightColumns.sum_eq (D : DatedFlightColumns z S T j)
    (hm : OrderedColumns S T M) (t : ℝ) {u : Sector n} (hu : Ordered (cartesian c u)) :
    x.J.symm (M.C n j t u) = ∑ k ∈ range (n+1), D.C k t u := by
  obtain ⟨B,_,hb⟩ := hm.uniform n j
  obtain ⟨_,hl⟩ := M.extendsBy n j t
  apply sub_eq_zero.mp
  refine datedFlight_vanish
    (fun v => x.J.symm (M.C n j t v) - ∑ k ∈ range (n+1), D.C k t v)
    (B := B + ∑ k ∈ range (n+1), D.price k) ?_ ?_ ?_ hu
  · intro v hv
    rw [add_mul, sum_mul]
    refine (norm_sub_le _ _).trans (add_le_add ?_
      ((norm_sum_le _ _).trans (sum_le_sum fun k _ => D.bound k t v hv)))
    rw [LinearIsometryEquiv.norm_map]
    exact hb t v hv
  · intro v d hv hd a
    simp only [(hl v hv).2 d hd, D.linear _ _ v d hv hd a, map_add, map_smul,
      sum_add_distrib, smul_sum, smul_sub]
    abel
  · intro g hg
    simp only [hm.flightProduct j t g hg, D.product _ _ g hg, sub_self]

end QG.Scalar.Scattering
