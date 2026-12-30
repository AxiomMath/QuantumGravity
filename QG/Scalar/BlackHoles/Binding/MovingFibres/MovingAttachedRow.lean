import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingActiveRow
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftedRow

/-! The shifted row contains the full physical attachment once the
positioned primary-marker residual is identified. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Canonical.MovingProduct
open QG.Canonical.BindingRanges (rowSpan)
open scoped InnerProductSpace

set_option maxHeartbeats 1500000

namespace QG.Scalar.Binding.MovingAttachedRow

open MovingFillingFamilies MovingPhysicalAttachment MovingBlockSymmetrization
open MovingShiftedRow
open private coefficient_support from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachedSupport
open private appendBlocks appendBlocks_apply from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingBlockSymmetrization
open private piece from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingOccupationAssembly
open private symmetrize_congr from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftedRow
open private rowSubmodule_closed from QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowTableSpectrum

variable {c : Constants} (x : Realized c) {b : Radius} {p : Body.Calibration b}
  {C τ : ℝ} {m : ℕ} {N : RowCell m → ℕ} (F : Family p C τ m N) (a : ActiveCell m)
  {first : ℕ} (hN : 0 < N (rowCell a))
  (hmargin : C * a.val.scale ^ (-1 + 2 * τ : ℝ) ≤ r a.val.dyad / 2000)
  (h10 : 10 ≤ a.val.scaleIndex)
  (v : (source (first := first) x a hN).E)

private abbrev G : OccupationCoefficients a.val.hardCount :=
  MovingFieldBridge.raw x F a hN hmargin v

private abbrev size := MovingFilling.size a.val

include h10 in
private theorem raw_off_filling_size (n l : ℕ) (hl : l ≠ size a) :
    orderedCoefficient (G x F a hN hmargin v n l) =ᵐ[volume] 0 := by
  filter_upwards [coefficient_support x F a hN hmargin (Or.inr h10) v n l] with k hk
  funext σ
  by_contra hne
  obtain ⟨_,_,_,_,_,hs⟩ := hk σ hne
  obtain ⟨_,_,⟨h,_⟩,_,_⟩ := hs.digit
  exact hl h

private theorem event_mono {V W : Set ℝ} (hVW : V ⊆ W) :
    MovingFilling.event c a.val C τ V ⊆ MovingFilling.event c a.val C τ W := by
  rintro k ⟨π, hπ, hV, hrest⟩
  exact ⟨π, hπ, hVW hV, hrest⟩

include h10 in
private theorem raw_filling_event (n : ℕ) :
    ∀ᵐ k : Shell (n + (a.val.hardCount + size a)) ∂volume, ∀ σ,
      orderedCoefficient (G x F a hN hmargin v n (size a)) k σ ≠ 0 →
        fillingTail a.val k ∈ MovingFilling.event c a.val C τ (MovingFilling.energyWindow p a.val C τ) := by
  filter_upwards [coefficient_support x F a hN hmargin (Or.inr h10) v n (size a)] with k hk σ hn
  obtain ⟨q,_,_,rfl,_,hs⟩ := hk σ hn
  obtain ⟨i,_,⟨he,hevent⟩,_,_⟩ := hs.digit
  have hfill : fillingTail a.val (appendBlocks n a.val.hardCount (size a) q) = q.2.2 := by
    unfold fillingTail
    rw [appendBlocks_apply]
    simp only [Function.comp_def, Fin.append_right]
  change size a = size a at he
  obtain rfl : he = rfl := Subsingleton.elim _ _
  rw [hfill]
  exact event_mono a ((F.bin_spec a i).2.2) hevent

/-- Number of residual slots when the primary triple has been removed. -/
abbrev residualCount (n : ℕ) :=
  n + (a.val.hardCount + (a.val.scaleIndex ^ 8 * 2 + 3))

theorem total_eq (n : ℕ) : n + (a.val.hardCount + size a) = residualCount a n + 3 := by
  simp only [size, MovingFilling.size, residualCount]
  omega

/-- A positioned chart can use any fixed relabeling that puts its primary
marker triple in the last three slots. -/
def ChartFactor (n : ℕ) : Prop :=
  ∃ (ρ : Equiv.Perm (Fin (residualCount a n + 3))) (g : Space3 → Sector (residualCount a n)),
    (fun k σ =>
      (total_eq a n ▸ positionedChart c a.val
        (orderedCoefficient (G x F a hN hmargin v n (size a))) : Sector (residualCount a n + 3))
        (k ∘ ρ) (σ ∘ ρ)) =ᵐ[volume] orderedTerm p c a.val.scale true true Set.univ g

include h10 in
private theorem piece_off (l : ℕ) (q : Counts a.val.hardCount l) (hq : q.val.2 ≠ size a) :
    piece (G x F a hN hmargin v) q =ᵐ[volume] 0 := by
  rcases q with ⟨⟨n,l⟩,rfl⟩
  change assemble (orderedCoefficient (G x F a hN hmargin v n l)) =ᵐ[volume] 0
  have he := symmetrize_congr (raw_off_filling_size x F a hN hmargin h10 v n l hq)
  filter_upwards [he] with k hk
  rw [MovingBlockSymmetrization.assemble]
  funext σ
  simp only [Pi.smul_apply, hk, symmetrize, Pi.zero_apply, Finset.sum_const_zero, zero_div, smul_zero]

include h10 in
private theorem sector_choice (hordered : OrderedData (first := first) x F a hN hmargin)
    (hchart : ∀ n, ChartFactor x F a hN hmargin v n) (l : ℕ) :
    ∃ w ∈ rowSpan x p a.val.scaleIndex true Set.univ,
      x.F.wave l w =ᵐ[volume] occupationSector (G x F a hN hmargin v) l ∧
      ∀ j, j ≠ l → x.F.wave j w =ᵐ[volume] 0 := by
  classical
  by_cases hex : ∃ q : Counts a.val.hardCount l, q.val.2 = size a
  · obtain ⟨⟨⟨n,k⟩,h⟩, hk⟩ := hex
    change k = size a at hk
    subst k
    subst l
    let q₀ := Counts.original a.val.hardCount n (size a)
    have hup (q : Counts a.val.hardCount (n + (a.val.hardCount + size a))) (hq : q ≠ q₀) :
        q.val.2 ≠ size a := by
      intro he
      apply hq
      apply Counts.ext_travel
      have ht := q.property
      change q.val.1 = n
      omega
    have hpiece : occupationSector (G x F a hN hmargin v) (n + (a.val.hardCount + size a))
          =ᵐ[volume] assemble (orderedCoefficient (G x F a hN hmargin v n (size a))) := by
      filter_upwards [ae_all_iff.mpr fun q : Counts a.val.hardCount (n + (a.val.hardCount + size a)) =>
          show ∀ᵐ k ∂volume, q ≠ q₀ → piece (G x F a hN hmargin v) q k = 0 from by
            by_cases hq : q = q₀
            · exact ae_of_all _ fun _ h => (h hq).elim
            · exact (piece_off x F a hN hmargin h10 v _ q (hup q hq)).mono fun _ hw _ => hw]
        with k hzero
      funext σ
      simp only [occupationSector, Finset.sum_apply]
      rw [Finset.sum_eq_single q₀]
      · rfl
      · intro q _ hq
        rw [hzero q hq, Pi.zero_apply]
      · simp
    obtain ⟨w,hw,hzero⟩ := vacancyFock_singleSector x.F (assemble_valid (hordered v n (size a)))
    obtain ⟨ρ,g,hfact⟩ := hchart n
    have hb : MovingFilling.Bands p a.val :=
      let B := F.bands (rowCell a)
      ⟨B.scale, B.fillingInterior, B.lowSecond, B.secondPrimary, B.primaryFilling, B.fillingHard⟩
    have hmem := mem_rowSpan_of_positioned_assemble (x := x) (a := a.val)
      (m := a.val.scaleIndex) (v := w) (g := g) (total_eq a n) ρ
      hb (hordered v n (size a))
      (raw_filling_event x F a hN hmargin h10 v n) hzero hw hfact
    exact ⟨w,hmem,hw.trans hpiece.symm,hzero⟩
  · have hzero : occupationSector (G x F a hN hmargin v) l =ᵐ[volume] 0 := by
      filter_upwards [ae_all_iff.mpr fun q : Counts a.val.hardCount l =>
        piece_off x F a hN hmargin h10 v l q (fun h => hex ⟨q,h⟩)] with k hk
      funext σ
      simp only [occupationSector, Finset.sum_apply, hk, Pi.zero_apply, Finset.sum_const_zero]
    have hz (j : ℕ) : x.F.wave j 0 =ᵐ[volume] 0 := by
      simpa only [zero_smul, RowTableSpectrum.sectors] using
        (RowTableSpectrum.sectors x).wave_smul j 0 (0 : x.H.E)
    exact ⟨0, subset_closure ((Submodule.span ℂ _).zero_mem), (hz l).trans hzero.symm, fun j _ => hz j⟩

include h10 in
/-- Every attached vector lies in its shifted row when each positioned chart
has the exact primary-marker factor. -/
theorem shiftedRow (hordered : OrderedData (first := first) x F a hN hmargin)
    (hchart : ∀ n, ChartFactor x F a hN hmargin v n) :
    attach x F a hN hmargin hordered v ∈ rowSpan x p a.val.scaleIndex true Set.univ := by
  let S := RowTableSpectrum.rowSubmodule p x a.val.scaleIndex true Set.univ
  let T := attach x F a hN hmargin hordered v
  have hS : (S : Set x.H.E) = rowSpan x p a.val.scaleIndex true Set.univ :=
    RowTableSpectrum.rowSubmodule_coe p x _ _ _
  have : CompleteSpace S := (rowSubmodule_closed p x _ _ _).completeSpace_coe
  rw [← hS]
  change T ∈ S
  rw [← S.orthogonal_orthogonal, Submodule.mem_orthogonal]
  intro u hu
  rw [← (x.F.inner u T).tsum_eq]
  have hz (l : ℕ) : sectorInner (x.F.wave l u) (x.F.wave l T) = 0 := by
    obtain ⟨w, hwS, hw, hz⟩ := sector_choice x F a hN hmargin h10 v hordered hchart l
    rw [← hS] at hwS
    have hT : x.F.wave l T =ᵐ[volume] occupationSector (G x F a hN hmargin v) l :=
      attachOccupations_wave x.F (movingBands_disjoint c a.val.scale) (admissible x F a hN hmargin hordered v) l
    exact (vacancyFock_pairing x.F (EventuallyEq.refl _ _) (hw.trans hT.symm) hz).symm.trans
      (Submodule.inner_left_of_mem_orthogonal hwS hu)
  simp only [hz, tsum_zero]

end QG.Scalar.Binding.MovingAttachedRow
