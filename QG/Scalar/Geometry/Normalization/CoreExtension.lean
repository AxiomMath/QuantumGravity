import QG.Scalar.Geometry.Flow.AmplitudeCore
import QG.Scalar.Geometry.Dirichlet.Buffers
import QG.Scalar.Fields.Operators.LabelDual
import QG.Canonical.CarrierLabels
import Mathlib.Analysis.Normed.Operator.Extend

/-! Extension of a bounded core operator to all physical amplitudes. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Boson

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

private theorem core_toAmp_add (c : Constants) (x y : Amp) :
    toAmp c (x + y) = toAmp c x + toAmp c y := by
  funext k
  exact smul_add _ _ _

private theorem core_toAmp_smul (c : Constants) (a : ℝ) (x : Amp) :
    toAmp c (a • x) = (a : ℂ) • toAmp c x := by
  funext k i
  simp only [toAmp, weightedAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul, mul_left_comm]

private def coreSpace (c : Constants) : Submodule ℝ Amp where
  carrier := {x | AmpCore c x}
  zero_mem' := by
    refine ⟨?_, ?_⟩
    · intro m
      have h : xWeight m 0 = 0 := by
        funext k
        exact smul_zero _
      rw [X, h]
      exact zero_amplitude
    · have h : toAmp c 0 = 0 := by
        funext k
        simp [toAmp, weightedAmp]
      rw [h]
      exact zero_amplitude
  add_mem' := by
    intro x y hx hy
    refine ⟨fun m => x_add (hx.1 m) (hy.1 m), ?_⟩
    rw [core_toAmp_add]
    exact amplitude_add hx.2 hy.2
  smul_mem' := by
    intro a x hx
    refine ⟨fun m => x_smul a (hx.1 m), ?_⟩
    rw [core_toAmp_smul]
    exact amplitude_smul _ hx.2

private def screenOfAmp (f : Amp) : Fields.screenSpace := ⟨ampLp f, by
  by_cases hf : Amplitude f
  · change ∀ᵐ k ∂volume, Screen k (frameRep (ampLp f) k)
    filter_upwards [frameRep_ampLp hf, hf.2] with k he hs
    rwa [he]
  · have hz : ampLp f = 0 := dite_eq_right hf
    rw [hz]
    exact Fields.screenSpace.zero_mem⟩

private theorem screenOfAmp_add {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    screenOfAmp (f + g) = screenOfAmp f + screenOfAmp g :=
  Subtype.ext (ampLp_add hf hg)

private theorem screenOfAmp_smul (a : ℝ) {f : Amp} (hf : Amplitude f) :
    screenOfAmp ((a : ℂ) • f) = a • screenOfAmp f :=
  Subtype.ext (ampLp_smul _ hf)

private theorem screenOfAmp_congr {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (he : f =ᵐ[volume] g) : screenOfAmp f = screenOfAmp g :=
  Subtype.ext (ampLp_congr hf hg he)

private def coreInclusion (c : Constants) : coreSpace c →ₗ[ℝ] Fields.screenSpace where
  toFun x := screenOfAmp (toAmp c x)
  map_add' x y := by
    change screenOfAmp (toAmp c ((x : Amp) + y)) = _
    rw [core_toAmp_add]
    exact screenOfAmp_add x.2.2 y.2.2
  map_smul' a x := by
    change screenOfAmp (toAmp c (a • (x : Amp))) = _
    rw [core_toAmp_smul]
    exact screenOfAmp_smul a x.2.2

private theorem coreInclusion_dense (c : Constants) : DenseRange (coreInclusion c) := by
  intro w
  obtain ⟨z, hz⟩ := label_approx c.quantum (Fields.screen_valid w)
  let x (n : ℕ) : coreSpace c :=
    ⟨energyData c (z n), QG.Canonical.CarrierLabels.smoothLabels c _, Fields.energy_toAmp c _⟩
  refine mem_closure_iff_seq_limit.mpr
    ⟨fun n => coreInclusion c (x n), fun n => mem_range_self (x n), ?_⟩
  apply tendsto_subtype_rng.mpr
  rw [← Fields.screen_rep w]
  refine hz.congr fun n => ?_
  exact (ampLp_congr (Fields.energy_toAmp c _) (amplitude_valid c.quantum _)
    (Fields.energy_toAmp_ae c _)).symm

private def coreImage {c : Constants} {K : ℝ} {T : Amp → Amp} (h : CoreOperator c K T) :
    coreSpace c →ₗ[ℝ] Fields.screenSpace where
  toFun x := screenOfAmp (toAmp c (T x))
  map_add' x y := by
    have hxy := h.linear x y x.2 y.2 1
    simp only [one_smul] at hxy
    have he : toAmp c (T ((x : Amp) + y)) =ᵐ[volume] toAmp c (T x) + toAmp c (T y) := by
      rw [← core_toAmp_add]
      exact hxy.mono fun k hk => by simp only [toAmp, weightedAmp, hk]
    change screenOfAmp (toAmp c (T ((x : Amp) + y))) = _
    exact (screenOfAmp_congr (h.maps _ (x + y).2).2
      (amplitude_add (h.maps _ x.2).2 (h.maps _ y.2).2) he).trans
      (screenOfAmp_add (h.maps _ x.2).2 (h.maps _ y.2).2)
  map_smul' a x := by
    have hz : T 0 =ᵐ[volume] 0 := by
      have h0 := h.linear 0 0 (0 : coreSpace c).2 (0 : coreSpace c).2 1
      simp only [smul_zero, zero_add, one_smul] at h0
      exact h0.mono fun k hk => by
        have hh : T 0 k = T 0 k + T 0 k := hk
        exact left_eq_add.mp hh
    have hx := h.linear x 0 x.2 (0 : coreSpace c).2 a
    have he : toAmp c (T (a • (x : Amp))) =ᵐ[volume] (a : ℂ) • toAmp c (T x) := by
      rw [← core_toAmp_smul]
      filter_upwards [hx, hz] with k hxk hzk
      simp only [add_zero, Pi.add_apply, hzk, Pi.zero_apply] at hxk
      simp only [toAmp, weightedAmp, hxk]
    change screenOfAmp (toAmp c (T (a • (x : Amp)))) = a • screenOfAmp (toAmp c (T x))
    exact (screenOfAmp_congr (h.maps _ (a • x).2).2
      (amplitude_smul _ (h.maps _ x.2).2) he).trans
      (screenOfAmp_smul a (h.maps _ x.2).2)

/-- A bounded real-linear operator on smooth energies extends to the screened
physical L² amplitudes with the same uniform norm bound. -/
theorem CoreOperator.extend {c : Constants} {K : ℝ} {T : Amp → Amp}
    (h : CoreOperator c K T) (hK : 0 ≤ K) :
    ∃ A : Amp → Amp, BoundedReal A ∧
      (∀ f, Amplitude f → normAmp (A f) ≤ K * normAmp f) ∧
      ∀ x, AmpCore c x → A (toAmp c x) =ᵐ[volume] toAmp c (T x) := by
  let J := coreInclusion c
  let S := coreImage h
  have hJ : DenseRange J := coreInclusion_dense c
  have hS (x : coreSpace c) : ‖S x‖ ≤ K * ‖J x‖ := by
    change ‖ampLp (toAmp c (T x))‖ ≤ K * ‖ampLp (toAmp c x)‖
    rw [ampLp_norm (h.maps _ x.2).2, ampLp_norm x.2.2]
    exact h.bound x x.2
  let L := S.extendOfNorm J
  have hL : ‖L‖ ≤ K := LinearMap.opNorm_extendOfNorm_le hJ hK hS
  let A (f : Amp) : Amp := frameRep (L (screenOfAmp f))
  have hA (f : Amp) : Amplitude (A f) := Fields.screen_valid _
  have hbound (f : Amp) (hf : Amplitude f) : normAmp (A f) ≤ K * normAmp f := by
    rw [← ampLp_norm (hA f), ← ampLp_norm hf]
    change ‖ampLp (frameRep (L (screenOfAmp f)))‖ ≤ K * ‖ampLp f‖
    rw [Fields.screen_rep]
    exact (L.le_opNorm (screenOfAmp f)).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  refine ⟨A, ⟨K, fun f hf => ⟨hA f, hbound f hf, ?_⟩⟩, hbound, ?_⟩
  · intro g hg a
    change frameRep (L (screenOfAmp (((a : ℂ) • f) + g))) =ᵐ[volume]
      (a : ℂ) • frameRep (L (screenOfAmp f)) + frameRep (L (screenOfAmp g))
    rw [screenOfAmp_add (amplitude_smul _ hf) hg, screenOfAmp_smul a hf, map_add, map_smul]
    exact (frameRep_add _ _).trans ((frameRep_smul (a : ℂ) _).add EventuallyEq.rfl)
  · intro x hx
    let x' : coreSpace c := ⟨x, hx⟩
    change frameRep (L (J x')) =ᵐ[volume] toAmp c (T x)
    rw [show L (J x') = S x' from LinearMap.extendOfNorm_eq hJ ⟨K, hS⟩ x']
    exact frameRep_ampLp (h.maps _ hx).2

end QG.Scalar.Geometry
