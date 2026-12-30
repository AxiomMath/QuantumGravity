import QG.Scalar.Fields.Returns.Sharp.SharpReturnBandVacuum
import QG.Scalar.Fields.Returns.Sharp.SharpReturnFirstKick
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! The zero-added-count projection for the first kick, realized on the
completed Fock space using the closed span of off-band exponential vectors. -/

noncomputable section

open Filter Set MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition

variable {H : Hilbert}

def sharpOffBand (S : Sectors H) (V : Set Space3) : Submodule ℂ H.E :=
  (Submodule.span ℂ {v | ∃ g : Amp, Amplitude g ∧
    (∀ᵐ k ∂volume, k ∈ V → g k = 0) ∧ v = S.expVec g}).topologicalClosure

instance (S : Sectors H) (V : Set Space3) : (sharpOffBand S V).HasOrthogonalProjection := by
  have hClosed : IsClosed (sharpOffBand S V : Set H.E) := Submodule.isClosed_topologicalClosure _
  let := hClosed.isComplete.completeSpace_coe
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace _

private theorem sharpOffBand_expVec_mem (S : Sectors H) {V : Set Space3}
    {g : Amp} (hg : Amplitude g) (hgV : ∀ᵐ k ∂volume, k ∈ V → g k = 0) :
    S.expVec g ∈ sharpOffBand S V :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨g,hg,hgV,rfl⟩)

private theorem amplitude_offBand {V : Set Space3} (hV : MeasurableSet V)
    {g : Amp} (hg : Amplitude g) : Amplitude (Vᶜ.indicator g) := by
  refine ⟨fun i => ?_, ?_⟩
  · have hp := (hg.1 i).indicator (s := Vᶜ) hV.compl.nullMeasurableSet
    convert hp using 1
    funext k
    by_cases hk : k ∈ V
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hk),
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hk), Pi.zero_apply]
    · rw [Set.indicator_of_mem (Set.mem_compl hk), Set.indicator_of_mem (Set.mem_compl hk)]
  · filter_upwards [hg.2] with k hk
    by_cases hmem : k ∈ V
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem)]
      exact screen_zero k
    · rwa [Set.indicator_of_mem (Set.mem_compl hmem)]

private theorem sharpOffBand_projection_expVec (S : Sectors H) {V : Set Space3}
    (hV : MeasurableSet V) {g : Amp} (hg : Amplitude g) :
    (sharpOffBand S V).starProjection (S.expVec g) = S.expVec (Vᶜ.indicator g) := by
  let h := Vᶜ.indicator g
  have hh : Amplitude h := amplitude_offBand hV hg
  have hexp : S.expVec h ∈ sharpOffBand S V :=
    sharpOffBand_expVec_mem S hh (ae_of_all _ fun k hk => by simp [h,hk])
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hexp
  let F := innerSL ℂ (S.expVec g-S.expVec h)
  have hspan : sharpOffBand S V ≤ F.ker := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨u,hu,huV,rfl⟩
      change ⟪S.expVec g-S.expVec h,S.expVec u⟫_ℂ = 0
      rw [inner_sub_left,S.coherent_pair hg hu,S.coherent_pair hh hu]
      have he : pairAmp g u = pairAmp h u := by
        unfold pairAmp
        apply integral_congr_ae
        filter_upwards [huV] with k hk
        by_cases hmem : k ∈ V
        · rw [hk hmem]
          simp
        · simp [h,hmem]
      rw [he,sub_self]
    · exact F.isClosed_ker
  exact fun u hu => hspan hu

/-- A packet whose momenta all miss the band belongs to the projected
zero-added-count subspace. This identification uses all coherent probes. -/
theorem sharpOffBand_mem_of_wave (S : Sectors H) {V : Set Space3} (hV : MeasurableSet V)
    {v : H.E} (hv : ∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n v k σ ≠ 0 → ∀ j, k j ∉ V) :
    v ∈ sharpOffBand S V := by
  let P := (sharpOffBand S V).starProjection
  have he : P v = v := by
    apply eqByTotal S.total
    rintro ⟨g,hg⟩
    change ⟪S.expVec g,P v⟫_ℂ = _
    rw [← (sharpOffBand S V).inner_starProjection_left_eq_right, sharpOffBand_projection_expVec S hV hg]
    exact expVec_pair_eq_of_wave_outside S (amplitude_offBand hV hg) hg
      (ae_of_all _ fun _ hk => Set.indicator_of_mem (Set.mem_compl hk) _) hv
  exact (sharpOffBand S V).starProjection_eq_self_iff.mp he

/-- The zero-occupation component of the ordinary first kick is exactly
the positive vacuum coefficient times the incident packet. -/
theorem sharpReturn_firstKick_bandProjection (S : Sectors H) {V : Set Space3}
    (hV : MeasurableSet V) {f : Amp} (hf : Amplitude f)
    (hfV : ∀ᵐ k ∂volume, k ∉ V → f k = 0)
    {v : H.E} (hv : ∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n v k σ ≠ 0 → ∀ j, k j ∉ V) :
    (sharpOffBand S V).starProjection (S.displacement f v) =
      ((Real.exp (-(normAmp f)^2/2) : ℝ) : ℂ) • v := by
  let K := sharpOffBand S V
  let β := Real.exp (-(normAmp f)^2/2)
  have hcoeff : Complex.exp (-pairAmp f f / 2) = (β : ℂ) := by
    rw [pair_norm_sq hf]
    push_cast [β]
    rfl
  have hvK : v ∈ K := sharpOffBand_mem_of_wave S hV hv
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K.smul_mem (β : ℂ) hvK)
  let G := innerSL ℂ (S.displacement f v - (β : ℂ) • v)
  have hK : K ≤ G.ker := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨g,hg,hgV,rfl⟩
      change ⟪S.displacement f v - (β : ℂ) • v,S.expVec g⟫_ℂ = 0
      have hpair : pairAmp g f = 0 := by
        unfold pairAmp
        trans ∫ _ : Space3, (0 : ℂ)
        · apply integral_congr_ae
          filter_upwards [hfV,hgV] with k hfk hgk
          by_cases hk : k ∈ V
          · rw [hgk hk]
            simp
          · rw [hfk hk]
            simp
        · simp
      have he := sharpReturn_bandVacuum_coherent_pair S hf hg hfV hv
      rw [hcoeff,hpair,Complex.exp_zero,mul_one] at he
      rw [← inner_conj_symm,inner_sub_right,he,inner_smul_right,sub_self,map_zero]
    · exact G.isClosed_ker
  exact fun y hy => hK hy

/-- The actual first physical kick splits into the vacuum coefficient and a
remainder orthogonal to all off-band coherent vectors in the cut coordinates. -/
theorem sharpReturn_physicalFirstKick_bandSplit {c : Constants} {x : Realized c}
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (w : Field x) (z : Label) (hz : commutingShift z = 0) {L : ℝ} (hL : 0 < L) (b : ℝ)
    (V : Set Space3) (hV : MeasurableSet V) (v : x.H.E)
    (hLabel : ∀ᵐ k ∂volume, k ∉ V → (((L*b) • dilate L (amplitude c.hbar z)) : Amp) k = 0)
    (hPacket : ∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n v k σ ≠ 0 → ∀ j, k j ∉ V) :
    let g : Amp := (L*b) • dilate L (amplitude c.hbar z)
    let β := Real.exp (-(normAmp g)^2/2)
    0 < β ∧ ∃ ξ : x.H.E,
      w.W g (x.J v) = (β : ℂ) • x.J v + ξ ∧
      (sharpOffBand S V).starProjection (x.J.symm ξ) = 0 := by
  dsimp only
  let g : Amp := (L*b) • dilate L (amplitude c.hbar z)
  let β := Real.exp (-(normAmp g)^2/2)
  let u := S.displacement g v - (β : ℂ) • v
  have hg : Amplitude g := amplitude_smul ((L*b : ℝ) : ℂ) (dilate_valid hL (amplitude_valid c.quantum z))
  refine ⟨Real.exp_pos _, x.J u, ?_, ?_⟩
  · rw [sharpReturn_firstKick_eq_ordinary A S B hx w z hz hL b v]
    change x.J (S.displacement g v) = (β : ℂ) • x.J v + x.J u
    rw [show (β : ℂ) • x.J v = x.J ((β : ℂ) • v) by rw [map_smul], ← map_add]
    congr 1
    dsimp only [u]
    abel
  · rw [LinearIsometryEquiv.symm_apply_apply]
    change (sharpOffBand S V).starProjection (S.displacement g v - (β : ℂ) • v) = 0
    rw [map_sub,map_smul,sharpReturn_firstKick_bandProjection S hV hg hLabel hPacket,
      (sharpOffBand S V).starProjection_eq_self_iff.mpr (sharpOffBand_mem_of_wave S hV hPacket),sub_self]

end QG.Scalar.Fields
