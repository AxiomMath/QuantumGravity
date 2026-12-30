import QG.Scalar.Fields.Peierls.SourcePeierls
import QG.Scalar.Fields.Operators.LabelDual
import QG.Scalar.Geometry.Normalization.DifferenceCalculus

/-! Identifying the causal free amplitude by testing only on a dense domain. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Interval

namespace QG.Scalar.Fields

open ScalarModel Boson
open QG.Scalar.Geometry.DifferenceProof

/-- The continuous left slot of the physical symplectic form, obtained
from its bounded real right slot by skew symmetry. -/
theorem sourceSymplectic_continuous_left (c : Constants) (v : RealFrameAmbient) :
    Continuous (fun u => sourceSymplectic c u v) := by
  have h : Continuous (fun u => -sourceSymplectic c v u) :=
    (sourceSymplectic c v).continuous.neg
  exact h.congr fun u => (sourceSymplectic_skew c u v).symm

/-- A valid representative lies in the closed physical amplitude space. -/
theorem ampLp_mem_screenSpace {f : Amp} (hf : Amplitude f) :
    ampLp f ∈ screenSpace := by
  change ∀ᵐ k ∂volume, Screen k (frameRep (ampLp f) k)
  filter_upwards [frameRep_ampLp hf, hf.2] with k he hs
  rwa [he]

/-- The actual Schwartz-label amplitudes are norm-dense in the physical
screen, with the ambient Lebesgue norm. -/
theorem screenSpace_subset_closure_labels (c : Constants) :
    (screenSpace : Set RealFrameAmbient) ⊆
      closure (range fun z : Label => ampLp (amplitude c.hbar z)) := by
  intro v hv
  let u : screenSpace := ⟨v,hv⟩
  let f := frameRep v
  have hf : Amplitude f := screen_valid u
  have hrep : ampLp f = v := screen_rep u
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨z,hz⟩ := label_dense c.quantum hf hε
  refine ⟨ampLp (amplitude c.hbar z), ⟨z,rfl⟩, ?_⟩
  rw [dist_comm, dist_eq_norm, ← hrep, ← ampLp_sub (amplitude_valid c.quantum _) hf,
    ampLp_norm (amplitude_sub (amplitude_valid c.quantum _) hf)]
  exact hz

/-- A continuous physical amplitude orbit has its Bochner integral in
the closed screen, also when the endpoints are reversed. -/
theorem screenSpace_intervalIntegral {f : ℝ → RealFrameAmbient}
    (hf : Continuous f) (hS : ∀ t, f t ∈ screenSpace) (l r : ℝ) :
    (∫ t in l..r, f t) ∈ screenSpace := by
  let f' (t : ℝ) : screenSpace := ⟨f t,hS t⟩
  have hcont : Continuous f' := hf.subtype_mk _
  have hint : IntervalIntegrable f' volume l r := hcont.continuousOn.intervalIntegrable
  let incl : screenSpace →L[ℝ] RealFrameAmbient := screenSpace.subtypeL
  have he := incl.intervalIntegral_comp_comm hint
  exact he ▸ (∫ t in l..r, f' t).2

/-- A dense set of transported test directions determines the causal free
amplitude. No regularity of the incoming Bochner integral beyond membership
in the physical Hilbert space is required. -/
theorem sourceSymplectic_eq_neg_of_dense (c : Constants)
    {U : Set RealFrameAmbient} (hU : (screenSpace : Set RealFrameAmbient) ⊆ closure U)
    {a b : RealFrameAmbient} (ha : a ∈ screenSpace) (hb : b ∈ screenSpace)
    (h : ∀ u ∈ U, sourceSymplectic c u a = -sourceSymplectic c u b) :
    a = -b := by
  have he : EqOn (fun u => sourceSymplectic c u a) (fun u => -sourceSymplectic c u b) U := h
  have hclosed := isClosed_eq (sourceSymplectic_continuous_left c a)
    (sourceSymplectic_continuous_left c b).neg
  have hSub : U ⊆ {u | sourceSymplectic c u a = -sourceSymplectic c u b} :=
    fun _ hu => he hu
  have hall (u : RealFrameAmbient) (hu : u ∈ screenSpace) :
      sourceSymplectic c u a = -sourceSymplectic c u b :=
    closure_minimal hSub hclosed (hU hu)
  let v := a + b
  have hvS : v ∈ screenSpace := screenSpace.add_mem ha hb
  have hiS : Complex.I • v ∈ screenSpace := by
    change ∀ᵐ k ∂volume, Screen k (frameRep (Complex.I • v) k)
    filter_upwards [frameRep_smul Complex.I v, hvS] with k he hk
    rw [he]
    exact screen_smul _ hk
  have hz : sourceSymplectic c (Complex.I • v) v = 0 := by
    change sourceSymplectic c (Complex.I • v) (a + b) = 0
    rw [map_add, hall (Complex.I • v) hiS, neg_add_cancel]
  have hnorm : (⟪v,v⟫_ℂ).re = ‖v‖ ^ 2 := by
    rw [← RCLike.re_to_complex, inner_self_eq_norm_sq]
  rw [sourceSymplectic_apply, inner_smul_left] at hz
  simp only [Complex.conj_I, neg_mul, Complex.neg_im, Complex.I_mul_im, hnorm] at hz
  have hv : v = 0 := norm_eq_zero.mp <| by
    have hsq := (mul_eq_zero.mp hz).resolve_left (by have := c.quantum; positivity)
    nlinarith [norm_nonneg v]
  exact eq_neg_of_add_eq_zero_left hv

/-- The causal phase pairing follows from the dense homogeneous tests
and the Ward equality on the restored variation. -/
theorem peierls_pair_of_dense_boundary (c : Constants) {g : Metric4} {J K r a : Source}
    (V : RealFrameAmbient → Source) {U : Set RealFrameAmbient}
    (hU : (screenSpace : Set RealFrameAmbient) ⊆ closure U)
    {jIn kIn kFree : RealFrameAmbient} (hki : kIn ∈ screenSpace) (hkf : kFree ∈ screenSpace)
    (hJ : sourcePair g J (V kFree) = sourceSymplectic c kFree jIn)
    (hK : ∀ u ∈ U, sourcePair g K (V u) = sourceSymplectic c u kIn)
    (hflux : ∀ u ∈ U, sourcePair g K (V u) = -sourceSymplectic c u kFree)
    (hrestore : sourcePair g J (r - a) = sourcePair g J (V kFree)) :
    sourcePair g J (r - a) = 2 * c.hbar * (⟪jIn,kIn⟫_ℂ).im := by
  have hk := sourceSymplectic_eq_neg_of_dense c hU hki hkf
    (fun u hu => (hK u hu).symm.trans (hflux u hu))
  rw [hrestore, hJ, sourceSymplectic_skew, ← map_neg, ← hk, sourceSymplectic_apply]

/-- The two causal representatives may be identified at a common late
date. Testing there against transported Schwartz labels determines both
opening amplitudes, with the retarded sign on each. -/
theorem peierls_pair_of_late_transport (c : Constants) (R : Tangent)
    {jIn kIn : RealFrameAmbient} (hj : jIn ∈ screenSpace) (hk : kIn ∈ screenSpace)
    {jLate kLate : Amp} (hjL : Amplitude jLate) (hkL : Amplitude kLate)
    (hJ : ∀ z : Label, sourceSymplectic c (ampLp (amplitude c.hbar z)) jIn =
      -sourceSymplectic c (ampLp (R.direct (amplitude c.hbar z))) (ampLp jLate))
    (hK : ∀ z : Label, sourceSymplectic c (ampLp (amplitude c.hbar z)) kIn =
      -sourceSymplectic c (ampLp (R.direct (amplitude c.hbar z))) (ampLp kLate)) :
    sourceSymplectic c (ampLp jLate) (ampLp kLate) = sourceSymplectic c jIn kIn := by
  have hBack {u v : Amp} (hu : Amplitude u) (hv : Amplitude v) :
      sourceSymplectic c (ampLp (R.direct u)) (ampLp v) =
        sourceSymplectic c (ampLp u) (ampLp (R.inverse v)) := by
    rw [sourceSymplectic_apply,sourceSymplectic_apply,
      ampLp_inner (mapValid R.continuous.1 hu) hv,
      ampLp_inner hu (mapValid R.continuous.2 hv),transportedSlice_pair R hu hv]
  have hp {u : RealFrameAmbient} (hu : u ∈ screenSpace) {v : Amp} (hv : Amplitude v)
      (hEq : ∀ z : Label, sourceSymplectic c (ampLp (amplitude c.hbar z)) u =
        -sourceSymplectic c (ampLp (R.direct (amplitude c.hbar z))) (ampLp v)) :
      u = -ampLp (R.inverse v) := by
    refine sourceSymplectic_eq_neg_of_dense c (screenSpace_subset_closure_labels c) hu
      (ampLp_mem_screenSpace (mapValid R.continuous.2 hv)) ?_
    rintro _ ⟨z,rfl⟩
    rw [hEq z,hBack (amplitude_valid c.quantum z) hv]
  have hValid := mapValid R.continuous.2 hjL
  have hje : ampLp (R.direct (R.inverse jLate)) = ampLp jLate :=
    ampLp_congr (mapValid R.continuous.1 hValid) hjL (R.onto _ hjL).1
  rw [hp hj hjL hJ,hp hk hkL hK]
  calc
    sourceSymplectic c (ampLp jLate) (ampLp kLate) =
        sourceSymplectic c (ampLp (R.inverse jLate)) (ampLp (R.inverse kLate)) := hje ▸ hBack hValid hkL
    _ = sourceSymplectic c (-ampLp (R.inverse jLate)) (-ampLp (R.inverse kLate)) := by
      rw [sourceSymplectic_skew c (-ampLp (R.inverse jLate)) (-ampLp (R.inverse kLate)),map_neg,
        sourceSymplectic_skew c (-ampLp (R.inverse kLate)) (ampLp (R.inverse jLate)),map_neg]
      simp only [neg_neg]

end QG.Scalar.Fields
