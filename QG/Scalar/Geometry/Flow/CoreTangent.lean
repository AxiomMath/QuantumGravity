import QG.Scalar.Geometry.Flow.AmplitudeCore
import QG.Boson.Cyclic
import QG.Canonical.CarrierLabels

/-! Extending inverse and symplectic identities from the smooth amplitude core. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Geometry
open ScalarModel Boson

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2000000

private theorem ampCore_dense_sequence {c : Constants} {f : Amp} (hf : Amplitude f) :
    ∃ x : ℕ → Amp, (∀ n, AmpCore c (x n)) ∧ L2Limit atTop (toAmp c ∘ x) f := by
  obtain ⟨z, hz⟩ := label_approx c.quantum hf
  let x (n : ℕ) := energyData c (z n)
  have ha (n : ℕ) : Amplitude (toAmp c (x n)) := Fields.energy_toAmp c (z n)
  refine ⟨x, fun n => ⟨Canonical.CarrierLabels.smoothLabels c (z n), ha n⟩,
    hf, Eventually.of_forall ha, (ampLp_tendsto ha hf).mp ?_⟩
  exact hz.congr fun n => (ampLp_congr (ha n) (amplitude_valid c.quantum (z n))
    (Fields.energy_toAmp_ae c (z n))).symm

private theorem boundedReal_amplitude {A : Amp → Amp} (hA : BoundedReal A) {f : Amp}
    (hf : Amplitude f) : Amplitude (A f) := by
  obtain ⟨_, h⟩ := hA
  exact (h f hf).1

private theorem core_inverse {c : Constants} {A B : Amp → Amp} (hA : BoundedReal A)
    (hB : BoundedReal B) (hAB : ∀ x, AmpCore c x → A (B (toAmp c x)) =ᵐ[volume] toAmp c x)
    {f : Amp} (hf : Amplitude f) : A (B f) =ᵐ[volume] f := by
  obtain ⟨x, hX, hlim⟩ := ampCore_dense_sequence (c := c) hf
  have hlimAB := boundedReal_limit hA (boundedReal_limit hB hlim)
  have hseqA (n : ℕ) : Amplitude (A (B (toAmp c (x n)))) :=
    boundedReal_amplitude hA (boundedReal_amplitude hB (hX n).2)
  have hAB' := (ampLp_tendsto hseqA hlimAB.1).mpr hlimAB.2.2
  have hf' := (ampLp_tendsto (fun n => (hX n).2) hf).mpr hlim.2.2
  have heq := tendsto_nhds_unique hAB' (hf'.congr fun n =>
    (ampLp_congr (hseqA n) (hX n).2 (hAB (x n) (hX n))).symm)
  exact (frameRep_ampLp hlimAB.1).symm.trans (heq ▸ frameRep_ampLp hf)

private theorem core_symplectic {c : Constants} {A : Amp → Amp} (hA : BoundedReal A)
    (hs : ∀ x y, AmpCore c x → AmpCore c y →
      (pairAmp (A (toAmp c x)) (A (toAmp c y))).im = (pairAmp (toAmp c x) (toAmp c y)).im)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    (pairAmp (A f) (A g)).im = (pairAmp f g).im := by
  obtain ⟨x, hX, hlimX⟩ := ampCore_dense_sequence (c := c) hf
  obtain ⟨y, hY, hlimY⟩ := ampCore_dense_sequence (c := c) hg
  have hA_X := boundedReal_limit hA hlimX
  have hA_Y := boundedReal_limit hA hlimY
  have hx (n : ℕ) : Amplitude (toAmp c (x n)) := (hX n).2
  have hy (n : ℕ) : Amplitude (toAmp c (y n)) := (hY n).2
  have hax (n : ℕ) : Amplitude (A (toAmp c (x n))) := boundedReal_amplitude hA (hx n)
  have hay (n : ℕ) : Amplitude (A (toAmp c (y n))) := boundedReal_amplitude hA (hy n)
  have hleft := pair_tendsto hax hay hA_X.1 hA_Y.1
    ((ampLp_tendsto hax hA_X.1).mpr hA_X.2.2) ((ampLp_tendsto hay hA_Y.1).mpr hA_Y.2.2)
  have hright := pair_tendsto hx hy hf hg
    ((ampLp_tendsto hx hf).mpr hlimX.2.2) ((ampLp_tendsto hy hg).mpr hlimY.2.2)
  exact tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hleft)
    ((Complex.continuous_im.continuousAt.tendsto.comp hright).congr fun n => (hs _ _ (hX n) (hY n)).symm)

private theorem toAmp_congr {c : Constants} {f g : Amp} (h : f =ᵐ[volume] g) :
    toAmp c f =ᵐ[volume] toAmp c g := by
  filter_upwards [h] with k hk
  simp only [toAmp, weightedAmp, hk]

/-- Bounded extensions of inverse smooth-core operators give a symplectic
amplitude tangent when the direct core operator preserves the symplectic form. -/
theorem core_tangent {c : Constants} {K : ℝ} {T U A B : Amp → Amp}
    (hK : 1 ≤ K) (hT : CoreOperator c K T) (hU : CoreOperator c K U)
    (hA : BoundedReal A) (hB : BoundedReal B)
    (hAK : ∀ f, Amplitude f → normAmp (A f) ≤ K * normAmp f)
    (hBK : ∀ f, Amplitude f → normAmp (B f) ≤ K * normAmp f)
    (ha : ∀ x, AmpCore c x → A (toAmp c x) =ᵐ[volume] toAmp c (T x))
    (hb : ∀ x, AmpCore c x → B (toAmp c x) =ᵐ[volume] toAmp c (U x))
    (hInv : ∀ x, AmpCore c x → T (U x) =ᵐ[volume] x ∧ U (T x) =ᵐ[volume] x)
    (hs : ∀ x y, AmpCore c x → AmpCore c y →
      (pairAmp (toAmp c (T x)) (toAmp c (T y))).im = (pairAmp (toAmp c x) (toAmp c y)).im) :
    ∃ S : ScalarModel.Tangent, S.direct = A ∧ S.inverse = B ∧ TangentBound K S := by
  have hAB (x : Amp) (hx : AmpCore c x) : A (B (toAmp c x)) =ᵐ[volume] toAmp c x :=
    (boundedReal_congr hA (boundedReal_amplitude hB hx.2) (hU.maps x hx).2 (hb x hx)).trans
      ((ha (U x) (hU.maps x hx)).trans (toAmp_congr (hInv x hx).1))
  have hBA (x : Amp) (hx : AmpCore c x) : B (A (toAmp c x)) =ᵐ[volume] toAmp c x :=
    (boundedReal_congr hB (boundedReal_amplitude hA hx.2) (hT.maps x hx).2 (ha x hx)).trans
      ((hb (T x) (hT.maps x hx)).trans (toAmp_congr (hInv x hx).2))
  have hs' (x y : Amp) (hx : AmpCore c x) (hy : AmpCore c y) :
      (pairAmp (A (toAmp c x)) (A (toAmp c y))).im = (pairAmp (toAmp c x) (toAmp c y)).im := by
    rw [realFrame_pair_congr (ha x hx) (ha y hy)]
    exact hs x y hx hy
  let S : Tangent :=
    { direct := A
      inverse := B
      continuous := ⟨hA, hB⟩
      onto := fun _ hf => ⟨core_inverse hA hB hAB hf, core_inverse hB hA hBA hf⟩
      symplectic := fun _ _ hf hg => core_symplectic hA hs' hf hg }
  exact ⟨S, rfl, rfl, hK, fun f hf => ⟨hAK f hf, hBK f hf⟩⟩

end QG.Scalar.Geometry
