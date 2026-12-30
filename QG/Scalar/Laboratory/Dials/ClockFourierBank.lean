import QG.Scalar.Laboratory.Dials.ClockFourierBumps
import QG.Boson.AmpSpace
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Normalized TT Fourier modes orthogonal to an arbitrary supplied finite plane. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate ContDiff Topology

namespace QG.Scalar.Laboratory.ClockFourier

open ScalarModel Boson

private theorem pair_zero_of_disjoint {f g : Amp}
    (h : Disjoint (tsupport f) (tsupport g)) : pairAmp f g = 0 := by
  unfold pairAmp
  have hzero (k : Space3) : (∑ a, conj (f k a) * g k a) = 0 := by
    by_cases hk : k ∈ tsupport f
    · have hg := image_eq_zero_of_notMem_tsupport (fun hg => Set.disjoint_left.mp h hk hg)
      simp [hg]
    · have hf := image_eq_zero_of_notMem_tsupport hk
      simp [hf]
  simp [hzero]

private theorem pair_reflected_of_positiveBand {R : ℝ} (hR : 0 < R) {f g : Amp}
    (hf : tsupport f ⊆ positiveBand R) (hg : tsupport g ⊆ positiveBand R) :
    pairAmp f (realMate g) = 0 := by
  unfold pairAmp
  have hzero (k : Space3) : (∑ a, conj (f k a) * realMate g k a) = 0 := by
    by_cases hk : k ∈ tsupport f
    · have hg0 : g (-k) = 0 := image_eq_zero_of_notMem_tsupport (fun hk' => by
        have hkpos := (hf hk).1
        have hneg := (hg hk').1
        rw [PiLp.neg_apply] at hneg
        linarith)
      simp [realMate, hg0]
    · have hf0 := image_eq_zero_of_notMem_tsupport hk
      simp [hf0]
  simp [hzero]

private theorem amplitude_finiteSum {D : Type*} (s : Finset D) (f : D → Amp)
    (hf : ∀ j, Amplitude (f j)) : Amplitude (∑ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => simpa using zero_amplitude
  | insert j s hj ih => simpa only [Finset.sum_insert hj] using amplitude_add (hf j) ih

private theorem pair_finiteSum {D : Type*} (s : Finset D) {g : Amp} (f : D → Amp)
    (hg : Amplitude g) (hf : ∀ j, Amplitude (f j)) :
    pairAmp g (∑ j ∈ s, f j) = ∑ j ∈ s, pairAmp g (f j) := by
  induction s using Finset.induction_on with
  | empty => simp [pairAmp]
  | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj,
        pair_add_right (hf j) (amplitude_finiteSum s f hf) hg, ih]

private def constraintMap {D J : Type*} [Fintype D] (test : J → Amp) (f : D → Amp) :
    (D → ℂ) →ₗ[ℂ] (J → ℂ) where
  toFun z j := ∑ d, z d * pairAmp (test j) (f d)
  map_add' z w := by
    ext j
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c z := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc, RingHom.id_apply]

private theorem exists_nonzero_kernel {D J : Type*} [Fintype D] [Fintype J]
    (T : (D → ℂ) →ₗ[ℂ] (J → ℂ)) (hcard : Fintype.card J < Fintype.card D) :
    ∃ z, z ≠ 0 ∧ T z = 0 := by
  by_contra! h
  have hinj : Function.Injective T := by
    intro z w hzw
    apply sub_eq_zero.mp
    by_contra hne
    exact h (z - w) hne (by rw [map_sub, hzw, sub_self])
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simp only [Module.finrank_fintype_fun_eq_card] at this
  omega

private theorem normAmp_pos_of_smooth {f : Amp} (hf : Amplitude f)
    (hs : ∀ a, Continuous (fun k => f k a)) (hne : f ≠ 0) : 0 < normAmp f := by
  rw [← ampLp_norm hf, norm_pos_iff]
  intro h
  have hae : f =ᵐ[volume] 0 :=
    (frameRep_ampLp hf).symm.trans (h ▸ realFrame_rep_zero)
  exact hne (Measure.eq_of_ae_eq hae (continuous_pi hs) continuous_const)

private theorem normalized_pair {f : Amp} (hf : Amplitude f) (hn : 0 < normAmp f) :
    pairAmp (((normAmp f : ℂ)⁻¹) • f) (((normAmp f : ℂ)⁻¹) • f) = 1 := by
  have h : (normAmp f : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn.ne'
  rw [pair_smul_left, pair_smul_right, map_inv₀, Complex.conj_ofReal, pair_norm_sq hf]
  field_simp

private theorem weightedSum_ne_zero {D : Type*} [Fintype D] {f : D → Amp}
    (hf : ∀ d, f d ≠ 0)
    (hsep : Pairwise (fun d e => Disjoint (tsupport (f d)) (tsupport (f e))))
    {z : D → ℂ} (hz : z ≠ 0) : (∑ d, z d • f d) ≠ 0 := by
  obtain ⟨d, hd⟩ : ∃ d, z d ≠ 0 := by
    by_contra! he
    exact hz (funext he)
  obtain ⟨k, hk⟩ : ∃ k, f d k ≠ 0 := by
    by_contra! he
    exact hf d (funext he)
  have hsum : (∑ e, z e • f e) k = z d • f d k := by
    simp only [Finset.sum_apply, Pi.smul_apply]
    apply Finset.sum_eq_single d
    · intro e _ he
      have hde := Set.disjoint_left.mp (hsep he.symm)
      have he0 : f e k = 0 := image_eq_zero_of_notMem_tsupport
        (hde (subset_tsupport (f d) hk))
      rw [he0, smul_zero]
    · simp
  intro he
  rw [he] at hsum
  exact hk ((smul_eq_zero.mp hsum.symm).resolve_left hd)

/-- One finite bank, all in a fixed positive axial band. Its reflected
copy is disjoint in momentum and both copies are orthogonal to every
supplied vector, with complex pairings for Lebesgue one-particle L². -/
theorem exists_bank (I J : Type*) [Fintype I] [Fintype J] {R : ℝ} (hR : 0 < R)
    (g : J → Amp) (hg : ∀ j, Amplitude (g j)) :
    ∃ f : I → Amp,
      (∀ i, Annular (f i) ∧ (∀ k, f i k sc = 0) ∧ tsupport (f i) ⊆ positiveBand R) ∧
      (∀ i l, pairAmp (f i) (f l) = (if i = l then 1 else 0) ∧
        pairAmp (f i) (realMate (f l)) = 0) ∧
      ∀ i j, pairAmp (f i) (g j) = 0 ∧ pairAmp (realMate (f i)) (g j) = 0 := by
  let D := Fin (Fintype.card (J ⊕ J) + 1)
  let g' : J ⊕ J → Amp := Sum.elim g (realMate ∘ g)
  have hg' (j : J ⊕ J) : Amplitude (g' j) := by
    cases j with
    | inl j => exact hg j
    | inr j => exact mate_valid (hg j)
  obtain ⟨b, hb, hsep⟩ := exists_disjoint_bumps (I × D) hR
  let K (i : I) : Set Space3 := ⋃ d : D, tsupport (b (i, d))
  have hKclosed (i : I) : IsClosed (K i) := isClosed_iUnion_of_finite fun _ => isClosed_tsupport _
  have hKband (i : I) : K i ⊆ positiveBand R := by
    intro k hk
    obtain ⟨d, hd⟩ := mem_iUnion.mp hk
    exact (hb (i, d)).2.2.2.1 hd
  have hKsep {i l : I} (hil : i ≠ l) : Disjoint (K i) (K l) := by
    apply Set.disjoint_left.mpr
    intro k hk hk'
    obtain ⟨d, hd⟩ := mem_iUnion.mp hk
    obtain ⟨e, he⟩ := mem_iUnion.mp hk'
    exact Set.disjoint_left.mp (hsep (fun h => hil (congrArg Prod.fst h))) hd he
  let T (i : I) := constraintMap g' (fun d : D => b (i, d))
  have hz (i : I) : ∃ z, z ≠ 0 ∧ T i z = 0 :=
    exists_nonzero_kernel (T i) (by simp [D])
  choose z hzne hz0 using hz
  let u (i : I) : Amp := ∑ d : D, z i d • b (i, d)
  have hu (i : I) : Amplitude (u i) :=
    amplitude_finiteSum _ _ (fun d => amplitude_smul _ (hb (i, d)).1)
  have huSmooth (i : I) (a : Component) : ContDiff ℝ ∞ (fun k => u i k a) := by
    simpa only [u, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      (ContDiff.sum (s := Finset.univ) (fun d _ => contDiff_const.mul ((hb (i, d)).2.1 a)) :
        ContDiff ℝ ∞ (fun k => ∑ d : D, z i d * b (i, d) k a))
  have huZero (i : I) (k : Space3) : u i k sc = 0 := by
    simp [u, (hb (i, _)).2.2.1]
  have huSupport (i : I) : tsupport (u i) ⊆ K i := by
    apply closure_minimal _ (hKclosed i)
    intro k hk
    by_contra hK
    apply hk
    have hz' (d : D) : b (i, d) k = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hd => hK (mem_iUnion.mpr ⟨d, hd⟩))
    simp [u, hz']
  have huNe (i : I) : u i ≠ 0 :=
    weightedSum_ne_zero (fun d => (hb (i, d)).2.2.2.2)
      (fun _ _ h => hsep (fun he => h (congrArg Prod.snd he))) (hzne i)
  have huPair (i : I) (j : J ⊕ J) : pairAmp (g' j) (u i) = 0 := by
    change pairAmp (g' j) (∑ d : D, z i d • b (i, d)) = 0
    rw [pair_finiteSum _ _ (hg' j) (fun d => amplitude_smul _ (hb (i, d)).1)]
    simp_rw [pair_smul_right]
    exact congrFun (hz0 i) j
  let f (i : I) : Amp := ((normAmp (u i) : ℂ)⁻¹) • u i
  have hfs (i : I) : tsupport (f i) ⊆ K i := by
    apply (closure_mono (t := Function.support (u i)) ?_).trans (huSupport i)
    intro k hk
    contrapose! hk
    simp [f, Function.notMem_support.mp hk]
  have hfPair (i : I) (j : J ⊕ J) : pairAmp (f i) (g' j) = 0 := by
    change pairAmp (((normAmp (u i) : ℂ)⁻¹) • u i) (g' j) = 0
    rw [← pair_conj, pair_smul_right, huPair, mul_zero, map_zero]
  refine ⟨f, fun i => ⟨?_, ?_, (hfs i).trans (hKband i)⟩, fun i l => ⟨?_, ?_⟩,
    fun i j => ⟨hfPair i (.inl j), ?_⟩⟩
  · exact annular_of_positiveBand hR (amplitude_smul _ (hu i))
      (fun a => contDiff_const.mul (huSmooth i a)) ((hfs i).trans (hKband i))
  · intro k
    simp [f, huZero]
  · by_cases h : i = l
    · subst l
      simpa only [ite_true] using
        normalized_pair (hu i) (normAmp_pos_of_smooth (hu i)
          (fun a => (huSmooth i a).continuous) (huNe i))
    · simp only [h, ite_false]
      exact pair_zero_of_disjoint ((hKsep h).mono (hfs i) (hfs l))
  · exact pair_reflected_of_positiveBand hR ((hfs i).trans (hKband i)) ((hfs l).trans (hKband l))
  · rw [← mate_involutive (g j), mate_pair]
    change conj (pairAmp (f i) (g' (.inr j))) = 0
    rw [hfPair, map_zero]

end QG.Scalar.Laboratory.ClockFourier
