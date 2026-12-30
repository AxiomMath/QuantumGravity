import QG.Scalar.Scattering.DatedPackets.DatedPacketMap
import QG.Scalar.Scattering.DatedPackets.DatedFlightOccupations
import QG.Scalar.Scattering.DatedPackets.DatedFlightColumns
import QG.Scalar.Scattering.Products.ResidueUndo

/-! Cartesian representative independence, packet sums, and cancellation of
the residue-normalization map in the freely flown column. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Scattering

open ScalarModel Boson
open private cartesian_packet_linear from QG.Scalar.Scattering.Products.OrderedPacketLinear
open private symmetrize_ae_congr from QG.Scalar.Scattering.PairComparison.PairLossSupport

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T : Op x.H}
    {n : ℕ} {j : Fin n → MarkKind}

namespace DatedFlightColumns

variable (D : DatedFlightColumns z S T j)

/-- The column depends only on the almost-everywhere Cartesian label. -/
theorem congr (k : ℕ) (t : ℝ) {u v : Sector n}
    (hu : Ordered (cartesian c u)) (hv : Ordered (cartesian c v))
    (he : cartesian c u =ᵐ[volume] cartesian c v) : D.C k t u = D.C k t v := by
  have hd := ordered_packet_linear c hv hu (-1)
  have hZero : cartesian c ((-1 : ℂ) • v + u) =ᵐ[volume] 0 := by
    rw [cartesian_packet_linear]
    filter_upwards [he] with q hq
    simp only [Pi.add_apply, hq, neg_one_smul, Pi.neg_apply, neg_add_cancel, Pi.zero_apply]
  have hNorm : normSector (cartesian c ((-1 : ℂ) • v + u)) = 0 := by
    rw [normSector, sectorInner_congr hZero hZero]
    simp [sectorInner]
  have hBound := D.bound k t _ hd
  rw [hNorm, mul_zero] at hBound
  have hEq := norm_eq_zero.mp (le_antisymm hBound (norm_nonneg _))
  rw [D.linear k t v u hv hu (-1), neg_one_smul, add_comm, ← sub_eq_add_neg] at hEq
  exact sub_eq_zero.mp hEq

/-- Read a finite sum of ordered packets through any representative of its
Cartesian label. -/
theorem sum (k : ℕ) (t : ℝ) {ι : Type} [Fintype ι] {u : Sector n}
    (hu : Ordered (cartesian c u)) (v : ι → Sector n)
    (hv : ∀ i, Ordered (cartesian c (v i)))
    (he : cartesian c u =ᵐ[volume] ∑ i, cartesian c (v i)) :
    D.C k t u = ∑ i, D.C k t (v i) := by
  classical
  have hZero := ordered_packet_zero c n
  have hCZero : D.C k t 0 = 0 := by
    have h := D.linear k t 0 0 hZero hZero (1 : ℂ)
    simp only [one_smul, add_zero] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  have hSum (a : Finset ι) :
      Ordered (cartesian c (∑ i ∈ a, v i)) ∧ D.C k t (∑ i ∈ a, v i) = ∑ i ∈ a, D.C k t (v i) := by
    induction a using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using And.intro hZero hCZero
    | @insert i a hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      constructor
      · simpa only [one_smul] using ordered_packet_linear c (hv i) ih.1 (1 : ℂ)
      · simpa only [one_smul, ih.2] using D.linear k t (v i) _ (hv i) ih.1 (1 : ℂ)
  have hCartesian : cartesian c (∑ i, v i) = ∑ i, cartesian c (v i) := by
    funext q a
    simp only [cartesian, Finset.sum_apply, Finset.sum_div]
  exact (D.congr k t hu (hSum Finset.univ).1 (he.trans hCartesian.symm.eventuallyEq)).trans
    (hSum Finset.univ).2

private theorem residue_product {B : ℝ} (P : DatedPacketMap c (fun i => z.z (j i)) B)
    (k : ℕ) (t : ℝ) (g : Fin n → Amp) (hg : ∀ i, Amplitude (g i)) :
    D.C k t (P.act (invariant c (productLabel g))) =
      D.C k t (invariant c (productLabel fun i => z.z (j i) (g i))) :=
  D.congr k t (P.ordered _ (ordered_productPacket c hg))
    (ordered_productPacket c (fun i => (z.positive _ _ (hg i)).1))
    ((P.product g hg).trans (ae_cartesian_invariant c _).symm)

/-- After the residue map, the polynomial on a product uses the flown input
singles and marks directly at every degree. -/
theorem product_cancel {B : ℝ} (P : DatedPacketMap c (fun i => z.z (j i)) B)
    (k : ℕ) (t : ℝ) (g : Fin n → Amp) (hg : ∀ i, Amplitude (g i)) :
    D.C k t (P.act (invariant c (productLabel g))) =
      (Real.sqrt (n.factorial : ℝ))⁻¹ • datedFlightWeight S T (2*n+6)
        (fun i => p.single (freeFlight t (g i)))
        (fun i => markComplex (j i) (orderedShift S) (freeFlight t (g i))) Finset.univ k := by
  let r (i : Fin n) := z.z (j i) (g i)
  let q (i : Fin n) := z.undo (j i) (r i)
  have hr (i) : Amplitude (r i) := (z.positive _ _ (hg i)).1
  have hq (i) : Amplitude (q i) := (z.positive _ _ (hr i)).2.1
  have hFlight (i) : freeFlight t (q i) =ᵐ[volume] freeFlight t (g i) := by
    filter_upwards [undo_left z (j i) (hg i)] with a ha
    funext b
    simp only [freeFlight, q, r, congrFun ha b]
  have hSingle : (fun i => p.single (freeFlight t (q i))) =
      (fun i => p.single (freeFlight t (g i))) :=
    funext fun i => (single_eq_iff p (freeFlight_valid t (hq i))
      (freeFlight_valid t (hg i))).mpr (hFlight i)
  have hMark : (fun i => markComplex (j i) (orderedShift S) (freeFlight t (q i))) =
      (fun i => markComplex (j i) (orderedShift S) (freeFlight t (g i))) := by
    funext i
    exact markComplex_congr (orderedShift S)
      (fun a b ha hb he => congrArg (orderedPower S 1) (shift_congr ha hb he))
      (j i) (freeFlight_valid t (hq i)) (freeFlight_valid t (hg i)) (hFlight i)
  rw [D.residue_product P k t g hg, D.product k t r hr]
  change (Real.sqrt (n.factorial : ℝ))⁻¹ • datedFlightWeight S T (2*n+6)
    (fun i => p.single (freeFlight t (q i)))
    (fun i => markComplex (j i) (orderedShift S) (freeFlight t (q i))) Finset.univ k = _
  rw [hSingle, hMark]

/-- The residue map followed by the degree-zero column is free flight of the
original injection on the full ordered sector. -/
theorem cancel (hF : x.F = S.fock c.hbar) {B : ℝ}
    (P : DatedPacketMap c (fun i => z.z (j i)) B) (t : ℝ)
    {u : Sector n} (hu : Ordered (cartesian c u)) :
    D.C 0 t (P.act u) = x.F.free t (p.inject n u) := by
  apply sub_eq_zero.mp
  refine datedFlight_vanish (fun v => D.C 0 t (P.act v) - x.F.free t (p.inject n v))
      (B := |D.price 0| * B + 1) ?_ ?_ ?_ hu
  · intro v hv
    rw [add_mul, one_mul, mul_assoc]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact (D.bound 0 t _ (P.ordered v hv)).trans
        ((mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (P.bound v hv) (abs_nonneg _)))
    · rw [free_norm]
      exact inject_norm_le_normSector p hv
  · intro v d hv hd a
    have hPv := P.ordered v hv
    have hPd := P.ordered d hd
    rw [D.congr 0 t (P.ordered _ (ordered_packet_linear c hv hd a))
        (ordered_packet_linear c hPv hPd a) (P.linear v d hv hd a),
      D.linear 0 t _ _ hPv hPd a, ordered_inject_linear p hv hd a, map_add, map_smul, smul_sub]
    abel
  · intro g hg
    let r (i : Fin n) := z.z (j i) (g i)
    let q (i : Fin n) := z.undo (j i) (r i)
    have hr (i) : Amplitude (r i) := (z.positive _ _ (hg i)).1
    have hq (i) : Amplitude (q i) := (z.positive _ _ (hr i)).2.1
    rw [D.residue_product P 0 t g hg, D.free_product hF t r hr]
    apply sub_eq_zero.mpr
    apply congrArg (fun v => x.F.free t v)
    have hProduct : productLabel q =ᵐ[volume] productLabel g := by
      have hLeg : ∀ᵐ a : Shell n ∂volume, ∀ i, q i (a i) = g i (a i) :=
        ae_all_iff.mpr fun i =>
          (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure Space3)) i).ae
            (undo_left z (j i) (hg i))
      filter_upwards [hLeg] with a ha
      funext b
      exact Finset.prod_congr rfl (fun i _ => congrFun (ha i) (b i))
    have hCart : cartesian c (invariant c (productLabel q)) =ᵐ[volume]
        cartesian c (invariant c (productLabel g)) :=
      (ae_cartesian_invariant c _).trans (hProduct.trans (ae_cartesian_invariant c _).symm)
    apply wave_extensionality x.F
    intro m
    by_cases hm : n = m
    · subst m
      exact (p.same n _ (ordered_productPacket c hq)).trans
        ((symmetrize_ae_congr hCart).trans (p.same n _ (ordered_productPacket c hg)).symm)
    · exact (p.others n _ (ordered_productPacket c hq) m hm).trans
        (p.others n _ (ordered_productPacket c hg) m hm).symm

end DatedFlightColumns

end QG.Scalar.Scattering
