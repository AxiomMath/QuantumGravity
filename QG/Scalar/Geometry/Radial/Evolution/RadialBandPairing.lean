import QG.Scalar.Geometry.Dirichlet.SymplecticPair
import QG.Scalar.Geometry.Radial.Evolution.InfraredTransfer
import QG.Scalar.Geometry.Flow.ScaleLimit
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Symplectic transport for the two-sided radial band equation of Volume IV. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Boson QG.Canonical.BH.RegularFlow

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

open private frameCoordinates frameCoordinates_ae from QG.Scalar.Geometry.Dirichlet.PhaseRiesz
open private boundedAmplitudeWeight boundedAmplitudeMap boundedAmplitudeMap_apply
  boundedWeight_valid coordinates_zero_ae from QG.Scalar.Geometry.Flow.AmplitudeCurve

/-- First taper the input of the reduced Hessian and then taper the
output before applying the Hamiltonian multiplier. -/
def radialBandRate (χ : Space3 → ℝ) (H : Amp → Amp) (v : Amp) : Amp :=
  vectorField (weightedAmp (H (weightedAmp v χ)) χ)

private theorem radial_band_pair (χ : Space3 → ℝ) (u v : Amp) :
    pairAmp (weightedAmp u χ) v = pairAmp u (weightedAmp v χ) := by
  unfold pairAmp
  apply integral_congr_ae
  exact Eventually.of_forall fun k => Finset.sum_congr rfl fun i _ => by
    simp only [weightedAmp, Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
    ring

/-- In the radial band equation the same real taper surrounds the
Hessian. Its symmetry preserves the physical amplitude pairing through
both endpoints of the wait. Each path may be started at either endpoint. -/
theorem radial_band_symplectic (c : Constants) (χ : Space3 → ℝ) (H : ℝ → Amp → Amp)
    {l r : ℝ} (hlr : l ≤ r) (v w : ℝ → Amp)
    (hSym : ∀ t ∈ Ioo l r,
      (pairAmp (H t (weightedAmp (v t) χ)) (weightedAmp (w t) χ)).re =
        (pairAmp (H t (weightedAmp (w t) χ)) (weightedAmp (v t) χ)).re)
    (hvA : ∀ t ∈ Icc l r, Amplitude (toAmp c (v t)))
    (hwA : ∀ t ∈ Icc l r, Amplitude (toAmp c (w t)))
    (hvC : ContinuousOn (fun t => ampLp (toAmp c (v t))) (Icc l r))
    (hwC : ContinuousOn (fun t => ampLp (toAmp c (w t))) (Icc l r))
    (hvR : ∀ t ∈ Ioo l r, Amplitude (toAmp c (radialBandRate χ (H t) (v t))))
    (hwR : ∀ t ∈ Ioo l r, Amplitude (toAmp c (radialBandRate χ (H t) (w t))))
    (hvD : ∀ t ∈ Ioo l r, HasDerivAt (fun s => ampLp (toAmp c (v s)))
      (ampLp (toAmp c (radialBandRate χ (H t) (v t)))) t)
    (hwD : ∀ t ∈ Ioo l r, HasDerivAt (fun s => ampLp (toAmp c (w s)))
      (ampLp (toAmp c (radialBandRate χ (H t) (w t)))) t) :
    (pairAmp (toAmp c (v l)) (toAmp c (w l))).im =
      (pairAmp (toAmp c (v r)) (toAmp c (w r))).im := by
  rcases hlr.eq_or_lt with rfl | hlr
  · rfl
  let F (t : ℝ) := (⟪ampLp (toAmp c (v t)), ampLp (toAmp c (w t))⟫_ℂ).im
  have hC : ContinuousOn F (Icc l r) :=
    Complex.continuous_im.comp_continuousOn (hvC.inner hwC)
  have hD (t : ℝ) (ht : t ∈ Ioo l r) : HasDerivAt F 0 t := by
    have hclosed := Ioo_subset_Icc_self ht
    have hd := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
      (HasDerivAt.inner ℂ (hvD t ht) (hwD t ht))
    rw [Complex.imCLM_apply, Complex.add_im, ampLp_inner (hvA t hclosed) (hwR t ht),
      ampLp_inner (hvR t ht) (hwA t hclosed)] at hd
    simp only [radialBandRate] at hd
    rw [toAmp_pair_vectorField_im,
      toAmp_vectorField_pair_im, radial_band_pair, radial_band_pair,
      hSym t ht, neg_add_cancel] at hd
    exact hd
  let m := (l + r) / 2
  have hm : m ∈ Ioo l r := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have he : EqOn F (fun _ => F m) (Ioo l r) := fun t ht => by
    have h := (convex_Ioo l r).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      (f' := fun _ => 0) (fun u hu => (hD u hu).hasDerivWithinAt) (fun _ _ => by simp) hm ht
    rw [zero_mul] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (h.antisymm (norm_nonneg _)))
  have he' := he.of_subset_closure hC continuousOn_const Ioo_subset_Icc_self
    (show Icc l r ⊆ closure (Ioo l r) by rw [closure_Ioo hlr.ne])
  have hLeft : l ∈ Icc l r := ⟨le_rfl, hlr.le⟩
  have hRight : r ∈ Icc l r := ⟨hlr.le, le_rfl⟩
  simpa only [F, ampLp_inner (hvA l hLeft) (hwA l hLeft), ampLp_inner (hvA r hRight) (hwA r hRight)]
    using (he' hLeft).trans (he' hRight).symm

private def radialBandAmplitudeMap (c : Constants) (N : ℕ) : Phase →L[ℝ] RealFrameAmbient :=
  (frameCoordinates.restrictScalars ℝ) ∘L boundedAmplitudeMap c N

private theorem radialBandAmplitudeMap_apply (c : Constants) {b : ℝ} (hb : 0 < b)
    {N : ℕ} (hN : (Real.sqrt (c.hbar * b))⁻¹ ≤ N) {y : Amp} (hy : X 0 y)
    (hs : ∀ᵐ k ∂volume, ‖k‖ < b → y k = 0) :
    Amplitude (toAmp c y) ∧
      radialBandAmplitudeMap c N (coordinates 0 y) = ampLp (toAmp c y) := by
  let z := weightedAmp y (boundedAmplitudeWeight c N)
  have hzX : X 0 z := boundedWeight_valid c N hy
  have hz : Amplitude z := amplitude_norm_of_order hzX |>.1
  have he : z =ᵐ[volume] toAmp c y := by
    filter_upwards [hs] with k hk
    by_cases h : ‖k‖ < b
    · simp only [z, weightedAmp, toAmp, hk h, smul_zero]
    · have hq : Real.sqrt (c.hbar * b) ≤ Real.sqrt (c.hbar * ‖k‖) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (le_of_not_gt h) c.quantum.le)
      have hm := (inv_anti₀ (Real.sqrt_pos.mpr (mul_pos c.quantum hb)) hq).trans hN
      change min (N : ℝ) (Real.sqrt (c.hbar * ‖k‖))⁻¹ • y k =
        (Real.sqrt (c.hbar * ‖k‖))⁻¹ • y k
      rw [min_eq_right hm]
  have hyA : Amplitude (toAmp c y) := by
    refine ⟨fun i => (hz.1 i).ae_eq (he.mono fun k hk => congrFun hk i), ?_⟩
    filter_upwards [hz.2, he] with k hk he
    exact he ▸ hk
  refine ⟨hyA, ?_⟩
  change frameCoordinates (boundedAmplitudeMap c N (coordinates 0 y)) = ampLp (toAmp c y)
  rw [boundedAmplitudeMap_apply c N hy]
  apply frameRep_ext
  apply (frameCoordinates_ae (coordinates 0 z)).trans
  apply EventuallyEq.trans _ (frameRep_ampLp hyA).symm
  filter_upwards [ae_all_iff.mpr (coordinates_zero_ae hzX), he] with k hk he
  exact (funext hk).trans he

/-- The band pairing follows from order-zero energy-coordinate paths.
A single positive lower frequency edge supplies the physical amplitude
derivatives and the endpoint continuity in the fixed band. -/
theorem radial_band_symplectic_of_energy (c : Constants) (χ : Space3 → ℝ)
    (H : ℝ → Amp → Amp) {l r b : ℝ} (hlr : l ≤ r) (hb : 0 < b)
    (hχ : ∀ k : Space3, ‖k‖ < b → χ k = 0) (v w : ℝ → Amp)
    (hSym : ∀ t ∈ Ioo l r,
      (pairAmp (H t (weightedAmp (v t) χ)) (weightedAmp (w t) χ)).re =
        (pairAmp (H t (weightedAmp (w t) χ)) (weightedAmp (v t) χ)).re)
    (hv : ∀ t ∈ Icc l r, X 0 (v t) ∧ (∀ᵐ k ∂volume, ‖k‖ < b → v t k = 0))
    (hw : ∀ t ∈ Icc l r, X 0 (w t) ∧ (∀ᵐ k ∂volume, ‖k‖ < b → w t k = 0))
    (hvC : ContinuousOn (fun t => coordinates 0 (v t)) (Icc l r))
    (hwC : ContinuousOn (fun t => coordinates 0 (w t)) (Icc l r))
    (hvD : ∀ t ∈ Ioo l r, X 0 (radialBandRate χ (H t) (v t)) ∧
      HasDerivAt (fun s => coordinates 0 (v s)) (coordinates 0 (radialBandRate χ (H t) (v t))) t)
    (hwD : ∀ t ∈ Ioo l r, X 0 (radialBandRate χ (H t) (w t)) ∧
      HasDerivAt (fun s => coordinates 0 (w s)) (coordinates 0 (radialBandRate χ (H t) (w t))) t) :
    (pairAmp (toAmp c (v l)) (toAmp c (w l))).im =
      (pairAmp (toAmp c (v r)) (toAmp c (w r))).im := by
  obtain ⟨N, hN⟩ := exists_nat_ge (Real.sqrt (c.hbar * b))⁻¹
  let T := radialBandAmplitudeMap c N
  have hX {y : Amp} (hy : X 0 y) (hs : ∀ᵐ k ∂volume, ‖k‖ < b → y k = 0) :=
    radialBandAmplitudeMap_apply c hb hN hy hs
  have hPath {z : ℝ → Amp}
      (hz : ∀ t ∈ Icc l r, X 0 (z t) ∧ (∀ᵐ k ∂volume, ‖k‖ < b → z t k = 0))
      (hC : ContinuousOn (fun t => coordinates 0 (z t)) (Icc l r))
      (hD : ∀ t ∈ Ioo l r, X 0 (radialBandRate χ (H t) (z t)) ∧
        HasDerivAt (fun s => coordinates 0 (z s)) (coordinates 0 (radialBandRate χ (H t) (z t))) t) :
      (∀ t ∈ Icc l r, Amplitude (toAmp c (z t))) ∧
      ContinuousOn (fun t => ampLp (toAmp c (z t))) (Icc l r) ∧
      ∀ t ∈ Ioo l r, Amplitude (toAmp c (radialBandRate χ (H t) (z t))) ∧
        HasDerivAt (fun s => ampLp (toAmp c (z s)))
          (ampLp (toAmp c (radialBandRate χ (H t) (z t)))) t := by
    have hs (t : ℝ) (ht : t ∈ Icc l r) := hX (hz t ht).1 (hz t ht).2
    refine ⟨fun t ht => (hs t ht).1,
      (T.continuous.comp_continuousOn hC).congr (fun t ht => (hs t ht).2.symm), fun t ht => ?_⟩
    have hr := hX (hD t ht).1 (Eventually.of_forall fun k hk => by
      funext i
      simp [radialBandRate, vectorField, weightedAmp, hχ k hk])
    refine ⟨hr.1, ?_⟩
    have hd := T.hasFDerivAt.comp_hasDerivAt t (hD t ht).2
    change HasDerivAt (fun s => T (coordinates 0 (z s)))
      (T (coordinates 0 (radialBandRate χ (H t) (z t)))) t at hd
    rw [hr.2] at hd
    exact hd.congr_of_eventuallyEq ((show ∀ᶠ s in 𝓝 t, s ∈ Icc l r from Icc_mem_nhds ht.1 ht.2).mono
      fun s hs' => (hs s hs').2.symm)
  obtain ⟨hvA, hvAC, hvAD⟩ := hPath hv hvC hvD
  obtain ⟨hwA, hwAC, hwAD⟩ := hPath hw hwC hwD
  exact radial_band_symplectic c χ H hlr v w hSym hvA hwA hvAC hwAC
    (fun t ht => (hvAD t ht).1) (fun t ht => (hwAD t ht).1)
    (fun t ht => (hvAD t ht).2) (fun t ht => (hwAD t ht).2)

/-- A pair of band solution maps with uniform energy bounds in both
directions has the same uniform bound in ordinary amplitude. The
constant is independent of the lower band edge. -/
theorem radial_band_amplitude_bound (c : Constants) {T U : Amp → Amp} {C : ℝ}
    (hC : 0 < C)
    (hT : ∀ y, AmpCore c y → AmpCore c (T y) ∧ normAmp (T y) ≤ C * normAmp y)
    (hU : ∀ y, AmpCore c y → AmpCore c (U y) ∧ normAmp (U y) ≤ C * normAmp y)
    (hPair : ∀ v w, AmpCore c v → AmpCore c w →
      (pairAmp (toAmp c (T v)) (toAmp c w)).im = (pairAmp (toAmp c v) (toAmp c (U w))).im)
    {v w : Amp} (hv : AmpCore c v) (hw : AmpCore c w) :
    normAmp (toAmp c (T v)) ≤ C * normAmp (toAmp c v) ∧
      normAmp (toAmp c (U w)) ≤ C * normAmp (toAmp c w) := by
  refine ⟨amplitude_transfer_full c hC hT hU hPair v hv,
    amplitude_transfer_full c hC hU hT ?_ w hw⟩
  intro a b ha hb
  have h := congrArg Neg.neg (hPair b a hb ha)
  rw [← Complex.conj_im, ← Complex.conj_im, pair_conj, pair_conj] at h
  exact h.symm

end QG.Scalar.Geometry.Dirichlet
