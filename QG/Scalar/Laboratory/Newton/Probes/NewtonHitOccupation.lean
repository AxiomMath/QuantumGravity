import QG.Scalar.Laboratory.Newton.Probes.NewtonHitLower
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitWeyl
import QG.Scalar.Fields.Operators.SpectralUnion

/-! The physical ladder and the selected occupation columns agree on
finite total count, with the completed spectator space in every column. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Oscillator Recognition

open private countNumberSector from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock
open private hitLower_count_sum from QG.Scalar.Laboratory.Newton.Probes.NewtonHitLower
open private remainderCoherent remainderCoherent_total from QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot
open private wickBand_phase_remainder
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationColumns
open private wickOccupation_total wickOccupationCut_adjoint
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationCreator
open private wave_commute from QG.Scalar.Fields.Operators.SpectralUnion

set_option autoImplicit false

private abbrev hitNumber := ShellObservable.number.spectral completedSectors

private theorem hit_q_sum (n : ℕ) :
    newtonHitQ n = ∑ k ∈ Finset.range (n+1), countNumberSector completedSectors k := by
  ext v
  simpa only [sum_apply] using (hitLower_count_sum n v).symm

private theorem hit_q_idem (n : ℕ) : newtonHitQ n * newtonHitQ n = newtonHitQ n := by
  change hitNumber.P (Iic (n : ℝ)) * hitNumber.P (Iic (n : ℝ)) = hitNumber.P (Iic (n : ℝ))
  simpa only [inter_self] using
    (hitNumber.inter (Iic (n : ℝ)) (Iic (n : ℝ)) measurableSet_Iic measurableSet_Iic).symm

private theorem hit_q_adj (n : ℕ) : (newtonHitQ n).adjoint = newtonHitQ n :=
  (hitNumber.symm _ measurableSet_Iic).adjoint_eq

private theorem hit_adjoint_mul (A B : Op completedHilbert) :
    (A * B).adjoint = B.adjoint * A.adjoint :=
  ContinuousLinearMap.adjoint_comp A B

private theorem hit_eq_of_q (n : ℕ) {x y : completedHilbert.E}
    (h : ∀ m ≥ n, newtonHitQ m x = y) : x = y := by
  apply completedSectors.ext
  intro k
  let m := max n k
  have hk : (k : ℝ) ∈ Iic (m : ℝ) :=
    mem_Iic.mpr (by exact_mod_cast (le_max_right n k))
  have hWave := ShellObservable.number.spectral_event completedSectors
    (Iic (m : ℝ)) measurableSet_Iic k x
  change completedSectors.wave k (newtonHitQ m x) =ᵐ[volume]
    fun p => if (k : ℝ) ∈ Iic (m : ℝ) then completedSectors.wave k x p else 0 at hWave
  rw [h m (le_max_left n k)] at hWave
  simpa only [ite_eq_left hk] using hWave.symm

variable {d : ℕ} (e : Fin d → Amp)
  (he : ∀ i, Amplitude (e i)) (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)

private abbrev hitOccColumns := relativeEntry_wickOccupationColumns completedSectors e he ho
private abbrev hitOccCut := newton_hit_occupation_cut completedSectors e he ho
private abbrev hitCreator (n : ℕ) (i : Fin d) :=
  relativeEntry_countMiddle (hitOccColumns e he ho) n i (fun _ => 1)

private theorem hit_diagonal_commutes (D : Op completedHilbert) (b : Occupation d → ℂ)
    (hD : ∀ a w, D ((hitOccColumns e he ho).V a w) = b a • (hitOccColumns e he ho).V a w)
    (n : ℕ) : Commute D (newtonHitQ n) := by
  let T := hitOccColumns e he ho
  have hDT (a : Occupation d) (w : T.rem.E) : D (T.V a w) = b a • T.V a w := hD a w
  have hBand : relativeEntry_countBandNumber (univ : Set Space3) MeasurableSet.univ =
      ShellObservable.number := by
    unfold relativeEntry_countBandNumber ShellObservable.number
    congr
    funext k p
    simp
  have hSupport : ∀ i, ∀ᵐ p ∂volume, p ∉ (univ : Set Space3) → e i p = 0 :=
    fun _ => ae_of_all _ fun _ h => (h (mem_univ _)).elim
  have hPhase (t : ℝ) : Commute D (hitNumber.bounded (wave t)) := by
    apply onTotal (wickOccupation_total T)
    rintro ⟨a,w⟩
    let V := (T.V a).toContinuousLinearMap
    let U := hitNumber.bounded (wave t)
    have hCol : (D * U).comp V = (U * D).comp V := by
      apply onTotal (remainderCoherent_total e completedSectors)
      intro r
      let r' := wickBand_phase_remainder e MeasurableSet.univ hSupport t r
      have h := relativeEntry_wickOccupation_band_phase completedSectors e he ho
        MeasurableSet.univ hSupport t a r
      dsimp only at h
      rw [hBand] at h
      let u : T.rem.E := remainderCoherent e completedSectors r
      let u' : T.rem.E := remainderCoherent e completedSectors r'
      change D (U (T.V a u)) = U (D (T.V a u))
      have hU : U (T.V a u) = wave t (level a : ℝ) • T.V a u' := h
      rw [hU, map_smul, hDT a u', hDT a u, map_smul, hU, smul_comm]
    exact DFunLike.congr_fun hCol w
  change Commute D (hitNumber.P (Iic (n : ℝ)))
  rw [← boundedInd hitNumber measurableSet_Iic]
  exact wave_commute hitNumber D hPhase (indBB measurableSet_Iic)

private theorem hit_selected_q (n : ℕ) : hitOccCut e he ho n * newtonHitQ n = newtonHitQ n := by
  ext v
  apply newton_hit_occupation_cut_of_number completedSectors e he ho n
  exact DFunLike.congr_fun (hit_q_idem n) v

private theorem hit_cut_commutes (k n : ℕ) : Commute (hitOccCut e he ho k) (newtonHitQ n) := by
  apply hit_diagonal_commutes e he ho _ (fun a => if level a ≤ k then 1 else 0) _ n
  intro a w
  rw [newton_hit_occupation_cut_apply]
  split <;> simp

private theorem hit_creator_cut {m n : ℕ} (h : n ≤ m) (i : Fin d) :
    hitCreator e he ho m i * hitOccCut e he ho n = hitCreator e he ho n i := by
  let T := hitOccColumns e he ho
  apply onTotal (wickOccupation_total T)
  rintro ⟨a,w⟩
  change hitCreator e he ho m i (hitOccCut e he ho n (T.V a w)) = hitCreator e he ho n i (T.V a w)
  rw [newton_hit_occupation_cut_apply]
  by_cases ha : level a ≤ n
  · rw [ite_eq_left ha, relativeEntry_countMiddle_apply, relativeEntry_countMiddle_apply,
      ite_eq_left ha, ite_eq_left (ha.trans h)]
  · rw [ite_eq_right ha, map_zero, relativeEntry_countMiddle_apply, ite_eq_right ha]

private theorem hit_raise_q_exact (n : ℕ) (i : Fin d) :
    (newtonHitLower (n+1) (he i)).adjoint = hitCreator e he ho n i * newtonHitQ n := by
  rw [newtonHitLower, map_sum, hit_q_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  exact (relativeEntry_wickOccupation_uncutCreator completedSectors e he ho k n
    (Finset.mem_range_succ_iff.mp hk) i).symm

private theorem hit_lower_q_exact (n : ℕ) (i : Fin d) :
    newtonHitLower (n+1) (he i) = newtonHitQ n * (hitCreator e he ho n i).adjoint := by
  have h := congrArg ContinuousLinearMap.adjoint (hit_raise_q_exact e he ho n i)
  simpa only [ContinuousLinearMap.adjoint_adjoint, hit_adjoint_mul, hit_q_adj] using h

private theorem hit_raise_on_q {m n : ℕ} (hm : n+1 ≤ m) (i : Fin d) :
    (newtonHitLower m (he i)).adjoint * newtonHitQ n = hitCreator e he ho n i * newtonHitQ n := by
  have h := congrArg ContinuousLinearMap.adjoint (newtonHitLower_left (by omega : n < m) (he i))
  rw [hit_adjoint_mul, hit_q_adj, hit_raise_q_exact] at h
  exact h

private theorem hit_lower_preserves_q {m n : ℕ} (hm : n+1 ≤ m) (i : Fin d) :
    newtonHitQ n * (newtonHitLower m (he i) * newtonHitQ n) =
      newtonHitLower m (he i) * newtonHitQ n := by
  rw [← mul_assoc, newtonHitLower_left (by omega : n < m),
    newtonHitLower_right (Nat.le_succ n), newtonHitLower_right (by omega : n ≤ m)]

private theorem hit_lower_on_q {m n : ℕ} (hm : n+1 ≤ m) (i : Fin d) :
    newtonHitLower m (he i) * newtonHitQ n = (hitCreator e he ho n i).adjoint * newtonHitQ n := by
  let Q := newtonHitQ n
  let C := hitCreator e he ho n i
  let L := newtonHitLower m (he i)
  let R := hitOccCut e he ho n
  ext v
  change L (Q v) = C.adjoint (Q v)
  symm
  apply hit_eq_of_q n
  intro k hk
  let D := hitCreator e he ho k i
  have hCut : C.adjoint = R * D.adjoint := by
    have h := congrArg ContinuousLinearMap.adjoint (hit_creator_cut e he ho hk i)
    change (D * R).adjoint = C.adjoint at h
    have hR : R.adjoint = R := wickOccupationCut_adjoint (hitOccColumns e he ho) n
    rw [hit_adjoint_mul, hR] at h
    exact h.symm
  have h : newtonHitQ k * (C.adjoint * Q) = L * Q := calc
    _ = R * ((newtonHitQ k * D.adjoint) * Q) := by
      rw [hCut, ← mul_assoc (newtonHitQ k) (R * D.adjoint), ← mul_assoc (newtonHitQ k) R,
        ← (hit_cut_commutes e he ho n k).eq, mul_assoc R, mul_assoc R]
    _ = R * (L * Q) := by
      rw [← hit_lower_q_exact, newtonHitLower_right (show n ≤ k+1 by omega),
        newtonHitLower_right (show n ≤ m by omega)]
    _ = L * Q := by
      rw [← hit_lower_preserves_q e he hm i, ← mul_assoc, hit_selected_q]
  exact DFunLike.congr_fun h v

end QG.Scalar.Laboratory
