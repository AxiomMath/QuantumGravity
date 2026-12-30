import QG.Scalar.Geometry.Normalization.Difference
import QG.Scalar.Geometry.Flow.Composition
import QG.Boson.Ordinary
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.Order

/-! Positivity of the Weyl characteristic at each finite prior stage. -/

noncomputable section

open Filter MeasureTheory Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace

namespace QG.Scalar.Geometry.PriorGaussian
open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson
open DifferenceProof

variable (p : Prior) (n : ℕ) (S : Tangent)

private theorem part_is_amplitude (f : Amp) : Amplitude (part p n f) :=
  amplitudeSum _ fun i _ => amplitude_smul _ (p.modes.1.1 i).1

private theorem part_mode_pair {i : ℕ} (hi : i ∈ Finset.range (p.count n)) (f : Amp) :
    pairAmp (p.e i) (part p n f) = pairAmp (p.e i) f := by
  rw [Composite.part, pairSumRight _ (fun j _ => amplitude_smul _ (p.modes.1.1 j).1)
    (p.modes.1.1 i).1]
  simp only [pair_smul_right, p.modes.1.2.1]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · exact fun h => (h hi).elim

private theorem part_pair_complement {u v : Amp} (hv : Amplitude v) :
    pairAmp (part p n u) (v - part p n v) = 0 := by
  rw [Composite.part, pairSumLeft _ (fun j _ => amplitude_smul _ (p.modes.1.1 j).1)
    (amplitude_sub hv (part_is_amplitude p n v))]
  apply Finset.sum_eq_zero
  intro i hi
  rw [pair_smul_left, sub_eq_add_neg,
    pair_add_right hv (amplitude_neg (part_is_amplitude p n v)) (p.modes.1.1 i).1,
    show -(part p n v) = (-1 : ℂ) • part p n v from (neg_one_smul ℂ _).symm,
    pair_smul_right, part_mode_pair p n hi]
  ring

/-- The two terms of the prescribed Gaussian are a symplectic splitting:
the first stays at the prior date and only the complement is returned. -/
theorem split_pair_im {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    let P := part p n
    let Q := fun f => S.direct f - P (S.direct f)
    (pairAmp (P (S.direct f)) (P (S.direct g))).im +
      (pairAmp (S.inverse (Q f)) (S.inverse (Q g))).im = (pairAmp f g).im := by
  intro P Q
  have hfS := mapValid S.continuous.1 hf
  have hgS := mapValid S.continuous.1 hg
  have hPf := part_is_amplitude p n (S.direct f)
  have hPg := part_is_amplitude p n (S.direct g)
  have hQf := amplitude_sub hfS hPf
  have hQg := amplitude_sub hgS hPg
  have hsplit (u : Amp) : P (S.direct u) + Q u = S.direct u := by
    simp [P, Q, add_sub_cancel]
  have hcross₁ : pairAmp (P (S.direct f)) (Q g) = 0 := part_pair_complement p n hgS
  have hcross₂ : pairAmp (Q f) (P (S.direct g)) = 0 := by
    rw [← pair_conj, show pairAmp (P (S.direct g)) (Q f) = 0 from part_pair_complement p n hfS,
      map_zero]
  have hInv := inversePairIm S hQf (mapValid S.continuous.2 hQg)
  rw [realFrame_pair_congr EventuallyEq.rfl (S.onto _ hQg).1] at hInv
  rw [hInv, ← S.symplectic f g hf hg]
  conv_rhs => rw [← hsplit f, ← hsplit g]
  rw [pair_add_left hPf hQf (amplitude_add hPg hQg),
    pair_add_right hPg hQg hPf, pair_add_right hPg hQg hQf, hcross₁,hcross₂, add_zero, zero_add,
    Complex.add_im]

private theorem part_sub {u v : Amp} (hu : Amplitude u) (hv : Amplitude v) :
    part p n (u - v) = part p n u - part p n v := by
  unfold Composite.part
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← sub_smul, sub_eq_add_neg, pair_add_right hu (amplitude_neg hv) (p.modes.1.1 i).1,
    show -v = (-1 : ℂ) • v from (neg_one_smul ℂ v).symm, pair_smul_right]
  ring_nf

private theorem part_congr {u v : Amp} (h : u =ᵐ[volume] v) : part p n u = part p n v := by
  unfold Composite.part
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (· • p.e i) (realFrame_pair_congr EventuallyEq.rfl h)

/-- The overlap of ordinary displaced vacua in each of the two factors
is the Weyl phase times the Gaussian of their difference. -/
private theorem displacement_gram {H : Hilbert} (F : Sectors H)
    {u v : Amp} (hu : Amplitude u) (hv : Amplitude v) :
    ⟪F.displacement u (F.expVec 0),F.displacement v (F.expVec 0)⟫_ℂ =
      Complex.exp (Complex.I * (pairAmp u v).im - (normAmp (v-u) ^ 2 : ℝ) / 2) := by
  rw [← (F.displacement u).symm.inner_map_map, (F.displacement u).symm_apply_apply,
    F.displacement_symm hu, F.displacement_mul (amplitude_neg hu) hv,
    inner_smul_right, add_comm (-u) v, ← sub_eq_add_neg, F.displacement_expect (amplitude_sub hv hu),
    ordinaryPhase, ← Complex.exp_add, pair_norm_sq (amplitude_sub hv hu)]
  rw [show -u = (-1 : ℂ) • u from (neg_one_smul ℂ u).symm, pair_smul_left]
  simp only [map_neg, map_one, neg_one_mul, Complex.neg_im]
  push_cast
  congr 1
  ring

/-- All finite Weyl matrices for the actual split covariance are positive
semidefinite. The matrix is the Schur product of the two ordinary vacuum
Gram matrices, with the complete incoming Weyl phase. -/
theorem characteristic_positive {H : Hilbert} (F : Sectors H)
    {ι : Type*} [Fintype ι] (f : ι → Amp) (hf : ∀ i, Amplitude (f i)) :
    (of fun i j : ι => Complex.exp (Complex.I * (pairAmp (f i) (f j)).im -
      (gaussian p n S (f j - f i) : ℂ) / 2)).PosSemidef := by
  let P : Amp → Amp := part p n
  let q (w : Amp) : Amp := S.direct w - P (S.direct w)
  let U (i : ι) := P (S.direct (f i))
  let V (i : ι) := S.inverse (q (f i))
  have hU (i : ι) : Amplitude (U i) := part_is_amplitude p n _
  have hV (i : ι) : Amplitude (V i) :=
    mapValid S.continuous.2 (amplitude_sub (mapValid S.continuous.1 (hf i)) (hU i))
  classical
  let X := gram ℂ (fun i => F.displacement (U i) (F.expVec 0))
  let Y := gram ℂ (fun i => F.displacement (V i) (F.expVec 0))
  have hG : (X ⊙ Y).PosSemidef := (posSemidef_gram _ _).hadamard (posSemidef_gram _ _)
  convert hG using 1
  ext i j
  have hD : S.direct (f j - f i) =ᵐ[volume] S.direct (f j) - S.direct (f i) :=
    mapSub S.continuous.1 (hf j) (hf i)
  have hP : P (S.direct (f j - f i)) = U j - U i :=
    (part_congr p n hD).trans (part_sub p n
      (mapValid S.continuous.1 (hf j)) (mapValid S.continuous.1 (hf i)))
  have hq : q (f j - f i) =ᵐ[volume] q (f j) - q (f i) := by
    filter_upwards [hD] with k hk
    change S.direct (f j - f i) k - P (S.direct (f j - f i)) k =
      (S.direct (f j) k - U j k) - (S.direct (f i) k - U i k)
    rw [hk,hP]
    change (S.direct (f j) k - S.direct (f i) k) - (U j k - U i k) =
      (S.direct (f j) k - U j k) - (S.direct (f i) k - U i k)
    abel
  have hqValid (i : ι) : Amplitude (q (f i)) :=
    amplitude_sub (mapValid S.continuous.1 (hf i)) (hU i)
  have hVsub : S.inverse (q (f j - f i)) =ᵐ[volume] V j - V i :=
    (boundedReal_congr S.continuous.2
      (amplitude_sub (mapValid S.continuous.1 (amplitude_sub (hf j) (hf i))) (part_is_amplitude p n _))
      (amplitude_sub (hqValid j) (hqValid i)) hq).trans (mapSub S.continuous.2 (hqValid j) (hqValid i))
  have hg : gaussian p n S (f j - f i) = normAmp (U j - U i) ^ 2 + normAmp (V j - V i) ^ 2 := by
    change normAmp (P (S.direct (f j - f i))) ^ 2 + normAmp (S.inverse (q (f j - f i))) ^ 2 = _
    rw [hP, normCongr hVsub]
  have hIm : (pairAmp (U i) (U j)).im + (pairAmp (V i) (V j)).im = (pairAmp (f i) (f j)).im :=
    split_pair_im p n S (hf i) (hf j)
  change Complex.exp (Complex.I * (pairAmp (f i) (f j)).im -
    (gaussian p n S (f j - f i) : ℂ) / 2) = ⟪F.displacement (U i) (F.expVec 0),F.displacement (U j) (F.expVec 0)⟫_ℂ *
    ⟪F.displacement (V i) (F.expVec 0),F.displacement (V j) (F.expVec 0)⟫_ℂ
  rw [displacement_gram F (hU i) (hU j), displacement_gram F (hV i) (hV j), ← Complex.exp_add,
    hg, ← hIm]
  push_cast
  congr 1
  ring

end QG.Scalar.Geometry.PriorGaussian
