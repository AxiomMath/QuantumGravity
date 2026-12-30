import QG.Scalar.Laboratory.Newton.Probes.NewtonHitBounded
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitCCR
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitStable
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitTranslate

/-! Square-integrability and disjoint-support vanishing of translated
commutator rows for bounded-mode polynomials. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Recognition

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem hit_pair_translate (b : Space3) (f g : Amp) :
    pairAmp (newtonHitTranslate (-b) f) g = pairAmp f (newtonHitTranslate b g) := by
  have hPhase (e : ℝ) : conj (wave 1 (-e)) = wave 1 e := by
    simp [wave, ← Complex.exp_conj]
  unfold pairAmp
  apply integral_congr_ae
  exact ae_of_all _ fun k => Finset.sum_congr rfl fun i _ => by
    simp only [newtonHitTranslate, sharpMomentumPhase, inner_neg_right, Pi.smul_apply,
      smul_eq_mul, map_mul, hPhase]
    ring

private theorem hit_pair_translate_zero {V : Set Space3} {f g : Amp} (b : Space3)
    (hfV : ∀ᵐ k ∂volume, k ∈ V → f k = 0) (hgV : ∀ᵐ k ∂volume, k ∉ V → g k = 0) :
    pairAmp (newtonHitTranslate (-b) f) g = 0 := by
  rw [hit_pair_translate, pairAmp, ← integral_zero (α := Space3) (G := ℂ)]
  apply integral_congr_ae
  filter_upwards [hfV, hgV] with k hf hg
  by_cases hk : k ∈ V
  · simp [hf hk]
  · simp [newtonHitTranslate, sharpMomentumPhase, hg hk]

private def hitOverlapRow {f : Amp} (hf : Amplitude f)
    (A : Op completedHilbert) (m n : ℕ) (b : Space3) : Op completedHilbert :=
  let R := newtonHitLower m (newtonHitTranslate_valid (-b) hf)
  (R * A - A * R) * newtonHitQ n

set_option maxHeartbeats 1000000 in
private theorem hit_overlap_memLp {V : Set Space3} {A : ℕ → Op completedHilbert}
    (hA : A ∈ newtonHitBounded V) {f : Amp} (hf : Amplitude f) :
    ∀ n : ℕ, ∀ᶠ m : ℕ in atTop,
      MemLp (hitOverlapRow hf (A m) m n) 2 volume ∧
      ((∀ᵐ k ∂volume, k ∈ V → f k = 0) →
        ∀ b, hitOverlapRow hf (A m) m n b = 0) := by
  unfold newtonHitBounded at hA
  induction hA using Algebra.adjoin_induction with
  | mem A hA =>
    obtain ⟨g, hg, hgV, ⟨M, hSup⟩, rfl | rfl⟩ := hA
    · intro n
      filter_upwards [eventually_ge_atTop (n + 1)] with m hm
      have he (b : Space3) :
          hitOverlapRow hf (newtonHitLower m hg) m n b = 0 :=
        (newton_hit_ccr hm (newtonHitTranslate_valid (-b) hf) hg).1
      exact ⟨by rw [funext he]; exact MemLp.zero', fun _ => he⟩
    · intro n
      filter_upwards [eventually_ge_atTop (n + 1)] with m hm
      have he (b : Space3) :
          hitOverlapRow hf (newtonHitLower m hg).adjoint m n b =
            pairAmp (newtonHitTranslate (-b) f) g • newtonHitQ n :=
        (newton_hit_ccr hm (newtonHitTranslate_valid (-b) hf) hg).2
      have hPair : MemLp (fun b : Space3 => pairAmp (newtonHitTranslate (-b) f) g) 2 volume := by
        rw [show (fun b : Space3 => pairAmp (newtonHitTranslate (-b) f) g) =
          star (fun b : Space3 => pairAmp (newtonHitTranslate b g) f) from
            funext fun b => by
              change pairAmp (newtonHitTranslate (-b) f) g =
                conj (pairAmp (newtonHitTranslate b g) f)
              rw [hit_pair_translate, pair_conj]]
        exact (newtonHitTranslate_pair_memLp hg hf hSup).star
      refine ⟨?_, fun hfV b => by rw [he, hit_pair_translate_zero b hfV hgV, zero_smul]⟩
      rw [funext he]
      exact ((ContinuousLinearMap.id ℂ ℂ).smulRight (newtonHitQ n)).comp_memLp' hPair
  | algebraMap z =>
    intro n
    refine Eventually.of_forall fun m => ?_
    have he (b : Space3) :
        hitOverlapRow hf ((algebraMap ℂ (ℕ → Op completedHilbert) z) m) m n b = 0 := by
      rw [Algebra.algebraMap_eq_smul_one]
      simp only [hitOverlapRow, Pi.smul_apply, Pi.one_apply, mul_smul_comm, smul_mul_assoc,
        mul_one, one_mul, sub_self, zero_mul]
    exact ⟨by rw [funext he]; exact MemLp.zero', fun _ => he⟩
  | add A B _ _ hA hB =>
    intro n
    filter_upwards [hA n, hB n] with m hAm hBm
    have he (b : Space3) :
        hitOverlapRow hf ((A + B) m) m n b =
          hitOverlapRow hf (A m) m n b + hitOverlapRow hf (B m) m n b := by
      simp only [hitOverlapRow, Pi.add_apply]
      noncomm_ring
    refine ⟨?_, fun hfV b => by rw [he, hAm.2 hfV b, hBm.2 hfV b, add_zero]⟩
    rw [funext he]
    exact hAm.1.add hBm.1
  | mul A B _ hB hAih hBih =>
    intro n
    obtain ⟨k, hk⟩ := (newtonHitAlgebra_sides (newtonHitBounded_le V hB) n).exists
    filter_upwards [hAih k, hBih n, hk] with m hAm hBm hSupport
    have he (b : Space3) :
        hitOverlapRow hf ((A * B) m) m n b =
          hitOverlapRow hf (A m) m k b * (B m * newtonHitQ n) +
            A m * hitOverlapRow hf (B m) m n b := by
      simp only [hitOverlapRow, Pi.mul_apply, mul_assoc, hSupport.1]
      noncomm_ring
    refine ⟨?_, fun hfV b => by rw [he, hAm.2 hfV b, hBm.2 hfV b, zero_mul, mul_zero, add_zero]⟩
    rw [funext he]
    exact (hAm.1.mul_const (B m * newtonHitQ n)).add (hBm.1.const_mul (A m))

/-- On each fixed input cut and eventually in the auxiliary cut, the
commutator has square-integrable operator norm in the translation parameter.
It vanishes for every translation when the probe vanishes on the generator support. -/
theorem newton_hit_overlap {V : Set Space3} {A : ℕ → Op completedHilbert}
    (hA : A ∈ newtonHitBounded V) {f : Amp} (hf : Amplitude f) (n : ℕ) :
    ∀ᶠ m : ℕ in atTop,
      let J := fun b : Space3 =>
        let R := newtonHitLower m (newtonHitTranslate_valid (-b) hf)
        (R * A m - A m * R) * newtonHitQ n
      MemLp (fun b => ‖J b‖) 2 volume ∧
        ((∀ᵐ k ∂volume, k ∈ V → f k = 0) → ∀ b, J b = 0) := by
  filter_upwards [hit_overlap_memLp hA hf n] with m hm
  exact ⟨hm.1.norm, hm.2⟩

end QG.Scalar.Laboratory
