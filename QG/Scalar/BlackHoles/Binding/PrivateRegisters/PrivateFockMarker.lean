import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMarkerScale
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingDilation
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerIsometry
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerPhysical

/-! The two correlated three-scalar occupations of the moving digit on
the original Fock space, including the shifted primary fibre factor. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Scalar.Laboratory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.PrivateFockMarker

open PrivateMarkerScale
open PressureFillingDilation (momentumDilation dilation_wave)
open PressureFillingMomentumBump (momentumBump_radial)
open private markerPhysicalValue from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerPhysical

variable {c : Constants} {a τ : ℝ}

/-- The actual unitary pullback includes a Jacobian half-density for each leg. -/
def wave (c : Constants) (primary : Bool) (a τ : ℝ) : Sector 3 :=
  let A := bank primary a
  let s := stretch primary a
  fun k σ => ((s ^ (3/2 : ℝ) : ℝ) : ℂ)^3 *
    oneDateMarkerPhysical c A (A ^ (-1+τ)) (s • k) σ

private theorem scaled_frequency (c : Constants) {s : ℝ} (hs : 0 < s) (k : Space3) :
    frequency c (s • k) = s * frequency c k := by
  simp only [frequency, norm_smul, Real.norm_of_nonneg hs.le]
  ring

private theorem scaled_total (c : Constants) (s : ℝ) (k : Shell 3) :
    c.length • ∑ j, (s • k : Shell 3) j = s • Body.momentum c k := by
  simp only [Pi.smul_apply, ← Finset.smul_sum, Body.momentum, smul_comm c.length s]

/-- On the primary the entire relative coefficient is exactly the shifted
product. The remaining factor depends only on its total momentum. -/
def primaryEnvelope (c : Constants) (a τ : ℝ) (q : Space3) : ℂ :=
  let A := bank true a
  let s := stretch true a
  ((s ^ (3/2 : ℝ) : ℝ) : ℂ)^3 *
    (oneDateMarkerPhysicalEnvelope c A (A ^ (-1+τ)) (s • q) : ℂ)

theorem primary_factor (c : Constants) (ha : 0 < a) (τ : ℝ) (k : Shell 3) :
    wave c true a τ k (fun _ => sc) =
      ((∏ i, Body.marker a true (frequency c (k i))) : ℝ) *
        primaryEnvelope c a τ (Body.momentum c k) := by
  simp only [wave, primaryEnvelope, oneDateMarkerPhysical_factor, scaled_total]
  simp only [Pi.smul_apply, scaled_frequency c (stretch_pos true ha), primary_marker ha,
    Complex.ofReal_mul]
  ring

theorem scalar (c : Constants) (primary : Bool) (a τ : ℝ) (k : Shell 3) (σ : Spins 3)
    (h : wave c primary a τ k σ ≠ 0) : σ = fun _ => sc := by
  by_contra he
  exact h (by simp [wave, oneDateMarkerPhysical, he])

theorem radial (c : Constants) (primary : Bool) (a τ : ℝ)
    (R : Space3 ≃ₗᵢ[ℝ] Space3) (k : Shell 3) (σ : Spins 3) :
    wave c primary a τ (R ∘ k) σ = wave c primary a τ k σ := by
  have he : c.length • stretch primary a • (R ∘ k) =
      R ∘ (c.length • stretch primary a • k : Shell 3) := by
    funext j
    simp only [Function.comp_apply, Pi.smul_apply, map_smul]
  have hR (A ρ : ℝ) := oneDateMarkerWave_rotation A (oneDateMarkerEnvelope ρ)
    (fun q q' h => by
      rw [oneDateMarkerEnvelope, oneDateMarkerEnvelope, momentumBump_radial ρ h]) R
  simp only [wave, oneDateMarkerPhysical, markerPhysicalValue, he, hR]

/-- Both total-momentum cuts and all individual marker legs hold pointwise. -/
theorem eventually_support (c : Constants) (primary : Bool) (hτ : 0 < τ) (hτ' : τ ≤ 1/8) :
    ∀ᶠ a : ℝ in atTop, ∀ k σ, wave c primary a τ k σ ≠ 0 →
      ‖Body.momentum c k‖ ≤ a ^ (-1+τ) ∧
      ∀ i, if primary then Body.marker a true (frequency c (k i)) ≠ 0
           else Body.secondMarker a (frequency c (k i)) := by
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_secondary_marker,
    (bank_atTop primary).eventually (oneDateMarkerRadius_eventually hτ')] with a ha hSecond hA
  obtain ⟨hA,hρ,hw,_⟩ := hA
  have hpos := zero_lt_one.trans_le ha
  have hs := stretch_pos primary hpos
  intro k σ h
  have hb : oneDateMarkerPhysical c (bank primary a) (bank primary a ^ (-1+τ))
      (stretch primary a • k) σ ≠ 0 := right_ne_zero_of_mul h
  obtain ⟨_,hTotal,hLeg⟩ := oneDateMarkerPhysical_support c hA hρ hw hb
  rw [scaled_total, norm_smul, Real.norm_of_nonneg hs.le, mul_comm] at hTotal
  refine ⟨((lt_div_iff₀ hs).mpr hTotal).le.trans (momentum_radius_le primary ha hτ hτ'), ?_⟩
  intro i
  specialize hLeg i
  rw [Pi.smul_apply, scaled_frequency c hs] at hLeg
  cases primary
  · exact hSecond _ hLeg
  · rwa [primary_marker hpos] at hLeg

private theorem congr_valid {n : ℕ} {u v : Sector n} (hu : SymmetricSector u)
    (h : u =ᵐ[volume] v) : SymmetricSector v := by
  refine ⟨fun σ => MemLp.ae_eq (h.mono fun _ hk => congrFun hk σ) (hu.1 σ), fun π => ?_, ?_⟩
  · have hπ := (QG.Boson.shell_perm_preserving π).quasiMeasurePreserving.ae h
    filter_upwards [hπ, h, hu.2.1 π] with k h₁ h₂ hsym σ
    rw [← h₁, ← h₂]
    exact hsym σ
  · filter_upwards [h, hu.2.2] with k hk hScreen σ j
    rw [← hk]
    exact hScreen σ j

/-- The original vector and its exact rescaling. Keeping the bank vector
identifies the same physical occupation in the exterior chart. -/
theorem eventually_unit (x : Realized c) (primary : Bool) (hτ' : τ ≤ 1/8) :
    ∀ᶠ a : ℝ in atTop,
      let A := bank primary a
      let s := stretch primary a
      let g := wave c primary a τ
      SymmetricSector g ∧ (sectorInner g g).re = 1 ∧
        ∃ u : x.H.E, x.F.wave 3 u =ᵐ[volume] oneDateMarkerPhysical c A (A ^ (-1+τ)) ∧
          let v := momentumDilation x s⁻¹ u
          ‖v‖ = 1 ∧ x.F.wave 3 v =ᵐ[volume] g ∧
          ∀ j, j ≠ 3 → x.F.wave j v =ᵐ[volume] 0 := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (bank_atTop primary).eventually (oneDateMarkerRadius_eventually hτ')] with a ha hA
  obtain ⟨hA,hρ,hw,_⟩ := hA
  intro A s g
  have hs : 0 < s := stretch_pos primary ha
  obtain ⟨u,hu,hOn,hOff⟩ := oneDateMarkerPhysical_exists x hA hρ hw
  let v := momentumDilation x s⁻¹ u
  have hv : ‖v‖ = 1 := ((momentumDilation x s⁻¹).norm_map u).trans hu
  have hon : x.F.wave 3 v =ᵐ[volume] g := by
    filter_upwards [dilation_wave x (inv_pos.mpr hs) 3 u,
      (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell 3)) hs.ne').ae hOn]
      with k h kOn
    funext σ
    change x.F.wave 3 u (s • k) = _ at kOn
    change x.F.wave 3 (momentumDilation x s⁻¹ u) k σ = _
    rw [h, inv_inv, kOn]
    rfl
  have hoff (j : ℕ) (hj : j ≠ 3) : x.F.wave j v =ᵐ[volume] 0 := by
    filter_upwards [dilation_wave x (inv_pos.mpr hs) j u,
      (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell j)) hs.ne').ae (hOff j hj.symm)]
      with k h kOff
    funext σ
    change x.F.wave j u (s • k) = 0 at kOff
    change x.F.wave j (momentumDilation x s⁻¹ u) k σ = 0
    rw [h, inv_inv, kOff, Pi.zero_apply, smul_zero]
  refine ⟨congr_valid (x.F.valid 3 v) hon, ?_, u, hOn, hv, hon, hoff⟩
  rw [← vacancyFock_pairing x.F hon hon hoff]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) v).trans (by rw [hv, one_pow])


end QG.Scalar.Binding.PrivateFockMarker
