import QG.Scalar.Fields.Returns.Closing.RareReturnClosingSingleColour

noncomputable section

open Set Filter MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private cutDyad cutDyad_pos gapStageWidth from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private tensorScalarSector tensorScalarValue from QG.Scalar.Fields.Returns.Laws.RareFilterGraph
open private openingPair_wave openingPair_energyFixed carrierSign_wave from
  QG.Scalar.Fields.Returns.Closing.RareReturnClosingSingleSymmetry
open private orderedRaise_apply from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedColumns
open private wickVertexDyadic_dyadicStageLength wickVertexDyadic_blockLength from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicColourSeparation

variable {H : Hilbert}

private def reachedPair (S : Sectors H) (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (A : Finset ℕ) (a : H.E) : H.E :=
  rareReturn_orderedRaise S 1 (rareReturn_ordered_physicalOpening S c cut D A) a

private theorem reachedPair_eq (S : Sectors H) (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (A : Finset ℕ) {a : H.E} (ha : rareReturn_orderedOccupation S 1 a = a) :
    reachedPair S c cut D A a = rareReturn_ordered_physicalOpening S c cut D A a := by
  rw [reachedPair, orderedRaise_apply, ha]
  exact rareReturn_ordered_physical_pure S 2
    (fun _ hm => rareReturn_ordered_physicalOpening_pure S c cut D A a hm)

private theorem openingShell_sign (S : Sectors H) (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (n : ℕ) (a : H.E) :
    let v := rareReturn_ordered_physicalOpeningShell S c cut D n a
    S.sign v = -v := by
  intro v
  rw [← neg_one_smul ℂ v]
  apply S.ext
  intro m
  by_cases hm : m = 2
  · subst m
    filter_upwards [carrierSign_wave S v 2, S.wave_smul 2 (-1 : ℂ) v,
      openingPair_wave S c cut D n a] with k hk hneg hw
    funext b
    rw [hk b, hneg]
    change S.wave 2 v k = _ at hw
    rw [Pi.smul_apply, hw]
    rcases hb : b 0 with ⟨i,j⟩ | e <;> rcases hb' : b 1 with ⟨i',j'⟩ | e' <;>
      simp [QG.Scalar.Binding.RowSign.weight, Fin.prod_univ_two, sc, hb, hb',
        rareReturn_openingPairSector, tensorScalarSector, tensorScalarValue]
  · filter_upwards [carrierSign_wave S v m, S.wave_smul m (-1 : ℂ) v,
      (rareReturn_ordered_physicalOpeningShell_wave S c cut D n a).2 m hm] with k hk hneg hw
    funext b
    change S.wave m v k = 0 at hw
    rw [hk b, hneg, Pi.smul_apply, hw, smul_zero, Pi.zero_apply, mul_zero]

theorem rareReturn_reachedPair_odd (S : Sectors H) (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (A : Finset ℕ) {a : H.E} (ha : rareReturn_orderedOccupation S 1 a = a) :
    let v := reachedPair S c cut D A a
    S.sign v = -v := by
  intro v
  change S.sign (reachedPair S c cut D A a) = -reachedPair S c cut D A a
  rw [reachedPair_eq S c cut D A ha]
  simp only [rareReturn_ordered_physicalOpening, sum_apply, map_sum, openingShell_sign,
    Finset.sum_neg_distrib]

private def enlargedDyad (u : ℕ) (j : ℝ) : Set ℝ :=
  Icc (1 / (24*(2 : ℝ)^u*wickVertexDyadicStageLength j)) (6/(2 : ℝ)^u)

private theorem enlargedDyad_disjoint {u v : ℕ}
    (hStart : 25 ≤ u) (hBlocks : Nat.sqrt u + 2 ≤ Nat.sqrt v)
    {j j' : ℝ} (hj : 3 ≤ j) (hMax : j ≤ 1 + Real.log (1+(2 : ℝ)^u)) :
    Disjoint (enlargedDyad u j) (enlargedDyad v j') := by
  let m := Nat.sqrt u
  have hm : 5 ≤ m := Nat.le_sqrt'.mpr (by simpa using hStart)
  have hNu : u < (m+1)^2 := Nat.lt_succ_sqrt' u
  have hu : (u : ℝ) < ((m : ℝ)+1)^2 := by exact_mod_cast hNu
  have hv : (m+2)^2 ≤ v :=
    (Nat.pow_le_pow_left hBlocks 2).trans (Nat.sqrt_le' v)
  have hGap : (m+1)^2 + (2*m+3) = (m+2)^2 := by ring
  have hRadius : u + (2*m+4) ≤ v := by omega
  have hLen := wickVertexDyadic_dyadicStageLength u hj hMax
  have hScale : 144 * wickVertexDyadicStageLength j * (2 : ℝ)^u < (2 : ℝ)^v := by
    calc
      _ ≤ (144 * (4+((m : ℝ)+1)^2)) * (2 : ℝ)^u :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ < (2 : ℝ)^(2*m+4) * (2 : ℝ)^u :=
        mul_lt_mul_of_pos_right (wickVertexDyadic_blockLength m hm) (by positivity)
      _ = (2 : ℝ)^(u+(2*m+4)) := by rw [mul_comm, ← pow_add]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℝ)) hRadius
  have hLenPos : 0 < wickVertexDyadicStageLength j := by
    unfold wickVertexDyadicStageLength
    have hlog : 0 ≤ Real.log j := Real.log_nonneg (by linarith)
    linarith [Real.log_nonneg (show 1 ≤ 1+Real.log j by linarith)]
  have hGap' : 6/(2 : ℝ)^v < 1/(24*(2 : ℝ)^u*wickVertexDyadicStageLength j) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [hScale]
  rw [Set.disjoint_left]
  intro x hx hx'
  exact (not_le_of_gt hGap') (hx.1.trans hx'.2)

private theorem prefixTail_disjoint {d M n : ℕ} (hd : 25 ≤ d) (J : ℕ → ℝ)
    (hJ : ∀ n, 3 ≤ J n ∧ J n ≤ 1+Real.log (1+(2 : ℝ)^(d+n)))
    (hEven : M % 2 = 0) {i j : Fin 2} (hij : i ≤ j)
    (hn : n ∈ wickVertexDyadic_colourBlockPrefix d i M) :
    Disjoint (enlargedDyad (d+n) (J n)) (wickVertexDyadic_colourTailRadii d J j.val M) := by
  rw [Set.disjoint_left]
  intro x hx ht
  obtain ⟨m,hm⟩ := mem_iUnion.mp ht
  have hprefix := wickVertexDyadic_mem_colourBlockPrefix.mp hn
  split at hm
  · rename_i htail
    have hval : i.val ≤ j.val := hij
    have hBlocks : Nat.sqrt (d+n)+2 ≤ Nat.sqrt (d+m) := by omega
    exact Set.disjoint_left.mp (enlargedDyad_disjoint (hd.trans (Nat.le_add_right _ _))
      hBlocks (hJ n).1 (hJ n).2) hx hm
  · exact hm.elim

private theorem openingShell_leg_support (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) {d : ℕ} (hD : D.first = d) (J : ℕ → ℝ)
    (hWidth : ∀ n, gapStageWidth D (cutDyad D.first n) = wickVertexDyadicStageLength (J n))
    (n : ℕ) (a : H.E) :
    ∀ᵐ k ∂volume, S.wave 2 (rareReturn_ordered_physicalOpeningShell S c cut D n a) k ≠ 0 →
      ∀ i : Fin 2, ‖k i‖ ∈ enlargedDyad (d+n) (J n) := by
  have hScale : cutDyad D.first n = (2 : ℝ)^(d+n) := by simp [cutDyad, hD, Nat.add_comm]
  have hBounds (z : Space3 × Space3) (hz : rareReturn_gapShell cut D n z ≠ 0) (b : Fin 3) :
      ‖planeTriple z b‖ ∈ enlargedDyad (d+n) (J n) := by
    obtain ⟨_,hℓ,hb,_⟩ := rareReturn_gapShell_support cut D n z hz
    have hs := cutDyad_pos D.first n
    have hLo : 1 / (24 * cutDyad D.first n * gapStageWidth D (cutDyad D.first n)) ≤
        (4 * cutDyad D.first n * gapStageWidth D (cutDyad D.first n))⁻¹ := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by positivity) (by gcongr; norm_num)
    have hHi : (cutDyad D.first n)⁻¹ ≤ 6/(cutDyad D.first n) := by
      rw [← one_div]
      exact div_le_div_of_nonneg_right (by norm_num) hs.le
    have hLower := hLo.trans (hb b).1.le
    rw [hWidth n, hScale] at hLower
    exact ⟨hLower,
      by simpa only [hScale] using (hb b).2.le.trans hHi⟩
  filter_upwards [openingPair_wave S c cut D n a] with k hk hne b
  by_contra hOut
  have h₀ : rareReturn_gapShell cut D n (k 0,k 1) = 0 := by
    by_contra h
    fin_cases b
    · exact hOut (hBounds (k 0,k 1) h 0)
    · exact hOut (hBounds (k 0,k 1) h 1)
  have h₁ : rareReturn_gapShell cut D n (k 1,k 0) = 0 := by
    by_contra h
    fin_cases b
    · exact hOut (hBounds (k 1,k 0) h 1)
    · exact hOut (hBounds (k 1,k 0) h 0)
  apply hne
  rw [hk]
  funext s
  rcases hs : s 0 with ⟨a,b⟩ | d <;> rcases hs' : s 1 with ⟨i,j⟩ | e <;>
    simp [rareReturn_openingPairSector, tensorScalarSector, tensorScalarValue, hs, hs',
      rareReturn_openingPairKernel, h₀, h₁]

/-- An even common boundary for the two square-block prefixes keeps all
reached daughters out of the later bands for each chronological call. -/
theorem rareReturn_reachedPair_colourWindows (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) {d M : ℕ} (hd : 25 ≤ d) (hD : D.first = d) (hEven : M % 2 = 0)
    (J : ℕ → ℝ) (hJ : ∀ n, 3 ≤ J n ∧ J n ≤ 1+Real.log (1+(2 : ℝ)^(d+n)))
    (hWidth : ∀ n, gapStageWidth D (cutDyad D.first n) = wickVertexDyadicStageLength (J n))
    {i j : Fin 2} (hij : i ≤ j) {a : H.E} (ha : rareReturn_orderedOccupation S 1 a = a)
    {B : ℝ} (hB : 2*c.hbar ≤ B) :
    let P := wickVertexDyadic_colourBlockPrefix d i M
    let v := reachedPair S c cut D P a
    wickVertexDyadic_colourTailVacuum S d J j.val M v = v ∧
      (S.fock c.hbar).energy.P (Iic B) v = v := by
  intro P v
  have hEval : v = rareReturn_ordered_physicalOpening S c cut D P a := reachedPair_eq S c cut D P ha
  let band := {k : Space3 | ‖k‖ ∈ wickVertexDyadic_colourTailRadii d J j.val M}
  let hb : MeasurableSet band :=
    (wickVertexDyadic_colourTailRadii_measurable d J _ _).preimage continuous_norm.measurable
  let N := relativeEntry_countBandNumber band hb
  constructor
  · change (N.spectral S).P (Iio 1) v = v
    apply S.ext
    intro m
    have hE := N.spectral_event S (Iio (1 : ℝ)) measurableSet_Iio m v
    by_cases hm : m = 2
    · subst m
      let y (n : ℕ) := rareReturn_ordered_physicalOpeningShell S c cut D n a
      have hSum : v = ∑ n ∈ P, y n := by rw [hEval, rareReturn_ordered_physicalOpening, sum_apply]
      have hAll := ae_all_iff.mpr (fun n => openingShell_leg_support S c cut D hD J hWidth n a)
      filter_upwards [hE, wave_sum S P y 2, hAll] with k hk hS hSupp
      rw [hk]
      by_cases hOut : ∀ b, k b ∉ band
      · have hZero : N.value 2 k = 0 := by
          change (∑ b : Fin 2, if k b ∈ band then (1 : ℝ) else 0) = 0
          simp [hOut]
        simp [hZero]
      · obtain ⟨b,hb⟩ := not_forall_not.mp hOut
        have hZero (n : ℕ) (hn : n ∈ P) : S.wave 2 (y n) k = 0 := by
          by_contra hnz
          exact Set.disjoint_left.mp (prefixTail_disjoint hd J hJ hEven hij hn)
            (hSupp n hnz b) hb
        have hv₀ : S.wave 2 v k = 0 := by
          rw [hSum, hS, Finset.sum_apply]
          exact Finset.sum_eq_zero hZero
        rw [hv₀, ite_self]
    · filter_upwards [hE, (rareReturn_ordered_physicalOpening_pure S c cut D P a hm)] with k hk hz
      rw [hk, hEval, hz, Pi.zero_apply, ite_self]
  · rw [hEval, rareReturn_ordered_physicalOpening, sum_apply, map_sum]
    apply Finset.sum_congr rfl
    intro n _
    have hs : (1 : ℝ) ≤ cutDyad D.first n := by
      simpa [cutDyad] using one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n+D.first)
    have hB' : 2*c.hbar / cutDyad D.first n ≤ B :=
      (div_le_self (mul_nonneg (by norm_num) c.quantum.le) hs).trans hB
    exact openingPair_energyFixed S c cut D n hB' a

end QG.Scalar.Fields
