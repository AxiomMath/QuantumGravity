import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationLadder
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationSupport

/-! The uncapped middle factor is the physical creator on each fixed sector. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Oscillator

open private countNumberSector countNumberSector_adjoint from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock
open private countMiddleOccupations mem_countMiddleOccupations countMiddleEmbedding
  countMiddleEmbedding_adjoint from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountMiddle

private theorem wickOccupation_total {H : Hilbert} {d : ℕ} (T : Columns H (Occupation d)) :
    Total (fun p : Occupation d × T.rem.E => T.V p.1 p.2) := by
  apply (totalSpan _).mpr
  convert T.total using 3
  ext v
  simp only [Set.mem_range, Set.mem_iUnion, Prod.exists]

private def wickOccupationCut {H : Hilbert} {d : ℕ} (T : Columns H (Occupation d))
    (cap : ℕ) : Op H :=
  ∑ a ∈ countMiddleOccupations cap, (countMiddleEmbedding T a).comp (countMiddleEmbedding T a).adjoint

private theorem wickOccupationCut_adjoint {H : Hilbert} {d : ℕ} (T : Columns H (Occupation d))
    (cap : ℕ) : (wickOccupationCut T cap).adjoint = wickOccupationCut T cap := by
  rw [wickOccupationCut, map_sum]
  exact Finset.sum_congr rfl fun a _ => by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

private theorem wickOccupationCut_apply {H : Hilbert} {d : ℕ} (T : Columns H (Occupation d))
    (cap : ℕ) (a : Occupation d) (w : T.rem.E) :
    wickOccupationCut T cap (T.V a w) = if level a ≤ cap then T.V a w else 0 := by
  simp only [wickOccupationCut, sum_apply, ContinuousLinearMap.comp_apply,
    countMiddleEmbedding_adjoint, apply_ite (countMiddleEmbedding T _), map_zero,
    Finset.sum_ite_eq', mem_countMiddleOccupations]
  rfl

variable {H : Hilbert} (S : Sectors H) {d : ℕ}
  (e : Fin d → Amp) (he : ∀ i, Amplitude (e i))
  (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)

private theorem wickOccupation_outside_sector (m : ℕ) (a : Occupation d)
    (ha : m < level a) (w : (relativeEntry_wickOccupationColumns S e he ho).rem.E) :
    countNumberSector S m ((relativeEntry_wickOccupationColumns S e he ho).V a w) = 0 := by
  let v := (relativeEntry_wickOccupationColumns S e he ho).V a w
  let A := relativeEntry_countBandNumber (Set.univ : Set Space3) MeasurableSet.univ
  let Q := (A.spectral S).P (Set.Ici (level a : ℝ))
  have hQ : Q v = v := relativeEntry_wickOccupation_band_support S e he ho MeasurableSet.univ
    (fun _ => ae_of_all _ fun _ hx => (hx (Set.mem_univ _)).elim) a w
  have hAn (n : ℕ) (k : Shell n) : A.value n k = n := by
    simp [A, relativeEntry_countBandNumber]
  apply S.ext
  intro n
  have hP := ShellObservable.number.spectral_event S {(m : ℝ)} (measurableSet_singleton _) n v
  filter_upwards [hP, A.spectral_event S (Set.Ici (level a : ℝ)) measurableSet_Ici n v,
    S.wave_smul n (0 : ℂ) v] with k hp hn hz
  change S.wave n (((ShellObservable.number.spectral S).P {(m : ℝ)}) v) k = S.wave n 0 k
  simp only [zero_smul, Pi.zero_apply] at hz
  rw [hz, hp]
  by_cases hnm : n = m
  · subst n
    rw [show (A.spectral S).P (Set.Ici (level a : ℝ)) v = v from hQ, hAn] at hn
    have hnot : (m : ℝ) ∉ Set.Ici (level a : ℝ) := by
      change ¬(level a : ℝ) ≤ (m : ℝ)
      exact not_le.mpr (by exact_mod_cast ha)
    rw [ite_eq_right hnot] at hn
    simp [ShellObservable.number, hn]
  · have hnot : ShellObservable.number.value n k ∉ ({(m : ℝ)} : Set ℝ) := by
      simpa only [ShellObservable.number, Set.mem_singleton_iff, Nat.cast_inj] using hnm
    rw [ite_eq_right hnot]

private theorem wickOccupationCut_sector (m cap : ℕ) (hm : m ≤ cap) :
    (countNumberSector S m).comp
      (wickOccupationCut (relativeEntry_wickOccupationColumns S e he ho) cap) =
        countNumberSector S m := by
  apply onTotal (wickOccupation_total (relativeEntry_wickOccupationColumns S e he ho))
  rintro ⟨a,w⟩
  simp only [ContinuousLinearMap.comp_apply, wickOccupationCut_apply]
  by_cases ha : level a ≤ cap
  · rw [ite_eq_left ha]
  · rw [ite_eq_right ha, map_zero, wickOccupation_outside_sector S e he ho m a
      (hm.trans_lt (lt_of_not_ge ha))]

/-- Choosing the cap at least as large as the original sector count
removes the cap exactly when the smooth profile is replaced by one. -/
theorem relativeEntry_wickOccupation_uncutCreator (m cap : ℕ) (hm : m ≤ cap) (j : Fin d) :
    let T := relativeEntry_wickOccupationColumns S e he ho
    (relativeEntry_countMiddle T cap j (fun _ => 1)).comp (countNumberSector S m) =
      (relativeEntry_countAnnihilation S m (relativeEntry_countProbe_memLp (he j) 0)).adjoint := by
  intro T
  let P := countNumberSector S m
  let R := wickOccupationCut T cap
  let M := relativeEntry_countMiddle T cap j (fun _ => 1)
  let A := relativeEntry_countAnnihilation S m (relativeEntry_countProbe_memLp (he j) 0)
  have hR : P.comp R = P := wickOccupationCut_sector S e he ho m cap hm
  have hM : P.comp M.adjoint = A := by
    apply onTotal S.total
    rintro ⟨f,hf⟩
    change P (M.adjoint (S.expVec f)) = A (S.expVec f)
    have hc : M.adjoint (S.expVec f) = pairAmp (e j) f • R.adjoint (S.expVec f) := by
      apply eqByTotal (wickOccupation_total T)
      rintro ⟨a,w⟩
      change ⟪T.V a w, M.adjoint (S.expVec f)⟫_ℂ =
        ⟪T.V a w, pairAmp (e j) f • R.adjoint (S.expVec f)⟫_ℂ
      rw [inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
        ContinuousLinearMap.adjoint_inner_right]
      have hp := relativeEntry_wickOccupation_ladder_pair S e he ho a j w hf
      change (Real.sqrt ((a j : ℝ) + 1) : ℂ) * ⟪T.V (a + step j) w,S.expVec f⟫_ℂ =
        pairAmp (e j) f * ⟪T.V a w,S.expVec f⟫_ℂ at hp
      dsimp only [M,R]
      rw [relativeEntry_countMiddle_apply, wickOccupationCut_apply]
      by_cases ha : level a ≤ cap
      · rw [ite_eq_left ha, ite_eq_left ha, inner_smul_left, one_mul, Complex.conj_ofReal, hp]
      · rw [ite_eq_right ha, ite_eq_right ha, inner_zero_left, mul_zero]
    rw [hc, show R.adjoint = R from wickOccupationCut_adjoint T cap, map_smul,
      show P (R (S.expVec f)) = P (S.expVec f) from DFunLike.congr_fun hR _,
      relativeEntry_wickAnnihilation_coherent S m (he j) hf]
  have h := congrArg ContinuousLinearMap.adjoint hM
  change (P.comp M.adjoint).adjoint = A.adjoint at h
  rwa [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    show P.adjoint = P from countNumberSector_adjoint S m] at h

end QG.Scalar.Fields
