import QG.Scalar.Scattering.Products.FieldColumns
import QG.Scalar.Scattering.Products.OrderedProductPair

/-! Transfer finite Cartesian approximations to the dated energy columns. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Scattering

open ScalarModel Boson
open private datedEnergyColumn_linear datedEnergyColumn_bound from QG.Scalar.Scattering.Products.FieldColumns

/-- The finite product approximation has a single column bound at fixed arity,
uniform in the date and end. -/
theorem OrderedColumns.late_sum_column {c : Constants} {x : Realized c}
    {p : Packets x} {S : Sectors x.H} {T : Op x.H} {f : Factors x} {w : Field x}
    {z : Residues p f w} {M : Ends z} (hm : OrderedColumns S T M) (n : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ (ι : Type) [Fintype ι] (b : ι → ℂ) (g : ι → Fin n → Amp),
      (∀ i l, Amplitude (g i l)) →
      ∀ (j : EndKind n) (t : ℝ) (u : Sector n), Ordered (cartesian c u) →
        ‖datedEnergyColumn M j t u -
          ∑ i, b i • datedEnergyColumn M j t (invariant c (productLabel (g i)))‖ ≤
          B * normSector (cartesian c u - ∑ i, b i • productLabel (g i)) := by
  classical
  let _ : Fintype MarkKind :=
    Fintype.ofList [.real, .imaginary, .both] (by intro j; cases j <;> simp)
  choose B hB hBound using (fun j : EndKind n => datedEnergyColumn_bound hm j)
  let C := ∑ j : EndKind n, B j
  refine ⟨C, Finset.sum_nonneg (fun j _ => hB j), ?_⟩
  intro ι _ b g hg j t u hu
  let v (i : ι) : Sector n := invariant c (productLabel (g i))
  let col := datedEnergyColumn M j t
  have hOrdered (i : ι) : Ordered (cartesian c (v i)) := ordered_productPacket c (hg i)
  have hZero : col 0 = 0 := by
    have h := datedEnergyColumn_linear M j t (ordered_packet_zero c n)
      (ordered_packet_zero c n) (1 : ℂ)
    change col ((1 : ℂ) • 0 + 0) = (1 : ℂ) • col 0 + col 0 at h
    simp only [one_smul, zero_add] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  have hSum (A : Finset ι) :
      Ordered (cartesian c (∑ i ∈ A, b i • v i)) ∧
        col (∑ i ∈ A, b i • v i) = ∑ i ∈ A, b i • col (v i) := by
    induction A using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using And.intro (ordered_packet_zero c n) hZero
    | @insert i A hi ih =>
      simp only [Finset.sum_insert hi]
      refine ⟨ordered_packet_linear c (hOrdered i) ih.1 (b i), ?_⟩
      rw [show col (b i • v i + ∑ k ∈ A, b k • v k) =
        b i • col (v i) + col (∑ k ∈ A, b k • v k) from
          datedEnergyColumn_linear M j t (hOrdered i) ih.1 (b i), ih.2]
  obtain ⟨hV, hCol⟩ := hSum Finset.univ
  let e := u - ∑ i, b i • v i
  have hOrderedError : Ordered (cartesian c e) := by
    simpa only [e, neg_one_smul, sub_eq_neg_add] using ordered_packet_linear c hV hu (-1)
  have hColError : col e = col u - ∑ i, b i • col (v i) := by
    have h : col ((-1 : ℂ) • (∑ i, b i • v i) + u) =
        (-1 : ℂ) • col (∑ i, b i • v i) + col u :=
      datedEnergyColumn_linear M j t hV hu (-1)
    simpa only [e, neg_one_smul, sub_eq_neg_add, hCol] using h
  have hCartesian : cartesian c e =
      cartesian c u - ∑ i, b i • cartesian c (v i) := by
    funext k a
    simp only [e, cartesian, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      sub_div, Finset.sum_div, mul_div_assoc]
  have hCoordinates : cartesian c e =ᵐ[volume]
      cartesian c u - ∑ i, b i • productLabel (g i) := by
    rw [hCartesian]
    filter_upwards [ae_all_iff.mpr (fun i : ι => ae_cartesian_invariant c (productLabel (g i)))]
      with k hk
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, v, hk]
  have hPrice : B j ≤ C :=
    Finset.single_le_sum (fun k _ => hB k) (Finset.mem_univ j)
  have hEstimate := (hBound j t e hOrderedError).trans
    (mul_le_mul_of_nonneg_right hPrice (Real.sqrt_nonneg _))
  change ‖col e‖ ≤ C * normSector (cartesian c e) at hEstimate
  rw [hColError, normSector, sectorInner_congr hCoordinates hCoordinates] at hEstimate
  exact hEstimate

end QG.Scalar.Scattering
