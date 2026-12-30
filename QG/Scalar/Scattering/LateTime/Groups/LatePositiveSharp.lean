import QG.Scalar.Scattering.LowerClock.LateMarkedContraction
import QG.Scalar.Scattering.LateTime.Angles.LatePairLift
import QG.Scalar.Scattering.LateTime.Groups.LateOrdinarySharp

/-! The quadratic and cubic lab prices on the positive angular bands. -/

noncomputable section
open Filter Set
open scoped Topology ComplexConjugate
namespace QG.Scalar.Scattering
open ScalarModel Canonical ActiveBands

open private lowerClock_cutSlot_swapped lowerClock_markSlot_bound
  from QG.Scalar.Scattering.LowerClock.LowerClockSlotBounds
open private lowerClock_slotBound_of_absolute from QG.Scalar.Scattering.LowerClock.LowerClockSlotForm
open private lowerClock_originalHigh lowerClock_otherHigh from QG.Scalar.Scattering.LowerClock.LowerClockBandDomain

variable {c : Constants} {x : Realized c}

private theorem late_marked_lift (p : Packets x) (d : Data) (A : CollisionData)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) :
    ∃ E > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ b : ℕ, ∀ B ∈ Ioc 0 E, ∀ n k : ℕ, ∀ o : Bool,
      let K := weightedMark A c o (d.angular k)
      let R := C * B^3 * (1+|Real.log B|)^b / ((k:ℝ)+1)^2
      (∃ H : LateLift p (m := 0) (l := 1) K B n, H.price ≤ R) ∧
      (∃ H : LateLift p (m := 1) (l := 0) (fun q p j i => conj (K p q i j)) B n, H.price ≤ R) := by
  obtain ⟨E,hE,C,hC,b,h⟩ := late_marked_contraction p d A hA hS
  refine ⟨E,hE,C,hC,b,?_⟩
  intro B hB n k o K R
  have hR : 0 ≤ R := by unfold R; positivity [hB.1]
  let D := gateActiveCap c B n
  have hD : D ∈ Ioc 0 B := ⟨gateActiveCap_pos hB.1 n,gateActiveCap_le n⟩
  have hK (i j) := lowerClock_markSlot_bound p K D n i j hR (h B hB D hD o k i j)
  exact ⟨⟨⟨R,hR,fun i j => lowerClock_slotBound_of_absolute p _ _ _ _ (hK i j)⟩,le_rfl⟩,
    ⟨⟨R,hR,fun j i => lowerClock_slotBound_of_absolute p _ _ _ _
      (lowerClock_cutSlot_swapped p _ D i j (hK i j))⟩,le_rfl⟩⟩

private theorem late_price_mono {C D B : ℝ} (hC : 0 ≤ C) (h : C ≤ D) (hB : 0 < B)
    {q r : ℕ} (hq : q ≤ r) (w k : ℕ) :
    C * B^w * (1+|Real.log B|)^q / ((k:ℝ)+1)^2 ≤
      D * B^w * (1+|Real.log B|)^r / ((k:ℝ)+1)^2 := by
  have hD := hC.trans h
  gcongr
  exact le_add_of_nonneg_right (abs_nonneg _)

/-- The squared band denominator is summable. Both physical mark
orientations pay the third power, with the same logarithmic exponent. -/
theorem late_positive_sharp (p : Packets x) (d : Data) (A : CollisionData)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) :
    ∃ C ≥ (0 : ℝ), ∃ b : ℕ, ∀ᶠ B in 𝓝[>] (0 : ℝ), ∀ m l n k : ℕ,
      let R := C * B^(2+m+l) * (1+|Real.log B|)^b / ((k:ℝ)+1)^2
      (∃ H : LateLift p (block d A c (2*k+1) (2+m) (2+l)) B n, H.price ≤ R) ∧
      (∃ H : LateLift p (block d A c (2*k+1+1) (2+m) (2+l)) B n, H.price ≤ R) := by
  obtain ⟨E,hE,C,hC,hpair⟩ := late_pair_lift p A d
  obtain ⟨E',hE',D,hD,b,hmark⟩ := late_marked_lift p d A hA hS
  let L := max C D
  let q := max 10 b
  have hL : 0 ≤ L := hC.trans (le_max_left _ _)
  refine ⟨L,hL,q,?_⟩
  filter_upwards [Ioc_mem_nhdsGT hE,Ioc_mem_nhdsGT hE'] with B hB hB'
  intro m l n k R
  have hR : 0 ≤ R := by unfold R; positivity [hB.1]
  rw [block_original,block_other]
  by_cases hh : 4 ≤ 2+m ∨ 4 ≤ 2+l
  · exact ⟨late_zero_lift p (lowerClock_originalHigh A c _ (by omega) (by omega) hh) hR,
      late_zero_lift p (lowerClock_otherHigh A c _ (by omega) (by omega) hh) hR⟩
  have hm : m = 0 ∨ m = 1 := by omega
  have hl : l = 0 ∨ l = 1 := by omega
  have hbound := late_price_mono hD (le_max_right C D) hB.1 (le_max_right 10 b) 3 k
  obtain ⟨⟨U,hU⟩,⟨V,hV⟩⟩ := hmark B hB' n k true
  obtain ⟨⟨U',hU'⟩,⟨V',hV'⟩⟩ := hmark B hB' n k false
  rcases hm with rfl | rfl <;> rcases hl with rfl | rfl
  · have hx := hpair B hB n k
    rw [block_original] at hx
    obtain ⟨X,hX⟩ := hx
    exact ⟨⟨X,hX.trans (late_price_mono hC (le_max_left C D) hB.1 (le_max_left 10 b) 2 k)⟩,
      late_zero_lift p rfl hR⟩
  · exact ⟨⟨U,hU.trans hbound⟩,⟨U',hU'.trans hbound⟩⟩
  · exact ⟨⟨V,hV.trans hbound⟩,⟨V',hV'.trans hbound⟩⟩
  · exact ⟨late_zero_lift p rfl hR,late_zero_lift p rfl hR⟩

end QG.Scalar.Scattering
