import QG.Scalar.Scattering.Transport.FieldFibrePhase
import QG.Scalar.Scattering.Delay.FieldSpatialPhase
import QG.Scalar.Scattering.LateTime.Waves.FieldMany
import QG.Scalar.Scattering.Delay.DelayPairChart
import Mathlib.MeasureTheory.Measure.Haar.Disintegration

/-! The phase of a relative Fourier multiplier. Translating two legs
oppositely fixes one group total or varies two group totals at fixed sum. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set
namespace QG.Scalar.Scattering
open ScalarModel
open private fieldSpatialPhase_pair_quasi from QG.Scalar.Scattering.Delay.FieldSpatialPhase
open private measurable_delayCartesianPair from QG.Scalar.Scattering.Delay.DelayPairChart

private theorem fieldPairShift_fixedTotal :
    ∀ᵐ p : Space3 ∂volume, (volume : Measure Space3).map
      (fun k => ‖k‖ + ‖p - k‖) ≪ (volume : Measure ℝ) := by
  let μ := (volume : Measure Space3)
  let e (z : Space3 × Space3) := ‖z.2‖ + ‖z.1 - z.2‖
  have he : Measurable e := measurable_snd.norm.add (measurable_fst.sub measurable_snd).norm
  have hc : MeasurePreserving (Function.uncurry delayCartesianPair) (μ.prod μ) volume := by
    refine ⟨measurable_delayCartesianPair, Measure.ext_of_lintegral _ fun f hf => ?_⟩
    rw [lintegral_map hf measurable_delayCartesianPair, lintegral_pair_spatial_total hf]
    exact lintegral_prod _ (hf.comp measurable_delayCartesianPair).aemeasurable
  have h := fieldSpatialPhase_pair_quasi.comp hc.quasiMeasurePreserving
  have hfun : (fun q : Shell 2 => ((total q).2, (total q).1)) ∘
      Function.uncurry delayCartesianPair = fun z => (z.1, e z) := by
    funext z
    simp [Function.uncurry, delayCartesianPair, total, Fin.sum_univ_two, nullVec, e]
  rw [hfun] at h
  simpa only [mem_univ, ofPred_true, restrict_univ] using
    fieldFibrePhase_ac μ μ MeasurableSet.univ he (by rw [restrict_univ]; exact h.absolutelyContinuous)

private theorem fieldPairShift_sum {n : ℕ} {i : Fin n} {B C : Finset (Fin n)}
    (hi : i ∈ B) (hBC : Disjoint B C) :
    QuasiMeasurePreserving (fun q : Shell n => (∑ k ∈ B, q k) + ∑ k ∈ C, q k)
      volume volume := by
  let L : Shell n →ₗ[ℝ] Space3 :=
    (∑ k ∈ B, LinearMap.proj k) + ∑ k ∈ C, LinearMap.proj k
  have hL (q : Shell n) : L q = (∑ k ∈ B, q k) + ∑ k ∈ C, q k := by
    simp [L, LinearMap.sum_apply]
  have hs : Function.Surjective L := by
    intro z
    have hiC := Finset.disjoint_left.mp hBC hi
    exact ⟨Pi.single i z, by simp [hL, Pi.single_apply, hi, hiC]⟩
  rw [← funext hL]
  refine ⟨L.continuous_of_finiteDimensional.measurable, ?_⟩
  obtain ⟨d,_,hd⟩ := L.exists_map_addHaar_eq_smul_addHaar volume volume hs
  rw [hd]
  exact Measure.AbsolutelyContinuous.rfl.smul_left d

variable {n : ℕ}

private theorem fieldPairShift_split (c : Constants) {g : ℕ} {π : SignedPhasePartition n}
    (hp : FieldBlocks g π) {B C : Finset (Fin n)} (hb : (B,false) ∈ π)
    (hc : (C,false) ∈ π) (hne : B ≠ C) {i j : Fin n} (hi : i ∈ B) (hj : j ∈ C)
    {s : ℝ} (hs : s ≠ 0) :
    ∀ᵐ q : Shell n ∂volume, (volume : Measure Space3).map
      (fun h => signedPhaseEnergy c π (q - ((Pi.single i (s • h) : Shell n) - (Pi.single j (s • h) : Shell n)))) ≪
        (volume : Measure ℝ) := by
  obtain ⟨hBC,_⟩ := fieldPairEnergy c hp hb hc hne i j hi hj 0
  have hij : i ≠ j := fun h => Finset.disjoint_left.mp hBC (h ▸ hi) hj
  have hsum := (fieldPairShift_sum hi hBC).comp
    (quasiMeasurePreserving_smul (volume : Measure (Shell n)) c.quantum.ne')
  filter_upwards [hsum.ae fieldPairShift_fixedTotal] with q hq
  let p := c.hbar • q
  let a := ∑ k ∈ B, p k
  let b := ∑ k ∈ C, p k
  obtain ⟨_,D,hd⟩ := fieldPairEnergy c hp hb hc hne i j hi hj p
  let R (h : Space3) := a + (-(c.hbar * s)) • h
  have hR : QuasiMeasurePreserving R volume volume :=
    (measurePreserving_add_left volume a).quasiMeasurePreserving.comp
      (quasiMeasurePreserving_smul volume (neg_ne_zero.mpr (mul_ne_zero c.quantum.ne' hs)))
  have hpair : QuasiMeasurePreserving (fun k => ‖k‖ + ‖a + b - k‖)
      (volume : Measure Space3) volume := ⟨by fun_prop,hq⟩
  have heq : (fun h : Space3 =>
      signedPhaseEnergy c π (q - ((Pi.single i (s • h) : Shell n) - (Pi.single j (s • h) : Shell n)))) =
      (fun r : ℝ => D + r) ∘ (fun k => ‖k‖ + ‖a + b - k‖) ∘ R := by
    funext h
    let u : Shell n := q - ((Pi.single i (s • h) : Shell n) - (Pi.single j (s • h) : Shell n))
    have hf (k : Fin n) (hki : k ≠ i) (hkj : k ≠ j) : (c.hbar • u) k = p k := by
      simp [u,p,Pi.single_eq_of_ne hki,Pi.single_eq_of_ne hkj]
    have ha : p i + ∑ k ∈ B.erase i, p k = a := Finset.add_sum_erase B p hi
    have hb' : p j + ∑ k ∈ C.erase j, p k = b := Finset.add_sum_erase C p hj
    have h₁ : (c.hbar • u) i + (∑ k ∈ B.erase i, p k) = R h := by
      change (c.hbar • u) i + _ = a + _
      rw [← ha]
      simp only [u,p,Pi.smul_apply,Pi.sub_apply,Pi.single_eq_same,Pi.single_eq_of_ne hij,
        sub_zero,smul_sub,smul_smul,neg_smul]
      abel
    have h₂ : (c.hbar • u) j + (∑ k ∈ C.erase j, p k) = a + b - R h := by
      unfold R
      rw [← hb']
      simp only [u,p,Pi.smul_apply,Pi.sub_apply,Pi.single_eq_same,Pi.single_eq_of_ne hij.symm,
        zero_sub,smul_sub,smul_neg,smul_smul,neg_smul]
      abel
    change signedPhaseEnergy c π u = D + (‖R h‖ + ‖a + b - R h‖)
    simpa only [inv_smul_smul₀ c.quantum.ne', h₁, h₂] using hd (c.hbar • u) hf
  rw [heq]
  exact ((measurePreserving_add_left volume D).quasiMeasurePreserving.comp
    (hpair.comp hR)).absolutelyContinuous

/-- Dichotomy for every pair in the exact finite product of close-position tests. -/
theorem fieldPairShift (c : Constants) {π : SignedPhasePartition n} (hp : FieldMany π)
    (i j : Fin n) (s : ℝ) :
    (∀ (q : Shell n) (h : Space3), signedPhaseEnergy c π (q - ((Pi.single i (s • h) : Shell n) - (Pi.single j (s • h) : Shell n))) =
      signedPhaseEnergy c π q) ∨
    ∀ᵐ q : Shell n ∂volume, (volume : Measure Space3).map
      (fun h => signedPhaseEnergy c π (q - ((Pi.single i (s • h) : Shell n) - (Pi.single j (s • h) : Shell n)))) ≪
        (volume : Measure ℝ) := by
  by_cases hs : s = 0
  · exact Or.inl fun q h => by simp [hs]
  obtain ⟨g,hp,_⟩ := hp
  obtain ⟨X,⟨hX,hi⟩,hui⟩ := hp.1.2.1 i
  obtain ⟨Y,⟨hY,hj⟩,huj⟩ := hp.1.2.1 j
  by_cases he : X.1 = Y.1
  · left
    intro q h
    unfold signedPhaseEnergy
    refine Finset.sum_congr rfl fun Z hZ => ?_
    have hij : i ∈ Z.1 ↔ j ∈ Z.1 := by
      constructor
      · intro h
        rw [hui Z ⟨hZ,h⟩, he]
        exact hj
      · intro h
        rw [huj Z ⟨hZ,h⟩, ← he]
        exact hi
    simp only [Pi.sub_apply, ← Finset.smul_sum, Finset.sum_sub_distrib]
    simp [Pi.single_apply, hij]
  · have hb : (X.1,false) ∈ π := by rwa [← hp.2.1 X hX, Prod.mk.eta]
    have hc : (Y.1,false) ∈ π := by rwa [← hp.2.1 Y hY, Prod.mk.eta]
    exact Or.inr (fieldPairShift_split c hp hb hc he hi hj hs)

end QG.Scalar.Scattering
