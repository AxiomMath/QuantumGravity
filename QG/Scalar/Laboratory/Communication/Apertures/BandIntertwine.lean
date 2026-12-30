import QG.Scalar.Laboratory.Communication.Apertures.BandLocal

/-! The coherent band read intertwines exterior-commuting operators on the
whole physical Hilbert space. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition QG.Scalar.Fields
open private sharpOffBand_expVec_mem from QG.Scalar.Fields.Returns.Sharp.SharpReturnBandProjection

variable {c : Constants} {x : Realized c} {j : ℕ}

def BandCoherentLaw (S : Sectors x.H) (j : ℕ)
    (T : x.H.E →L[ℂ] FrameSpace x.H) : Prop :=
  ∀ h g : Amp, Amplitude h → Amplitude g →
    (∀ᵐ k ∂volume, k ∈ lowRegion x → h k = 0) →
    (∀ᵐ k ∂volume, k ∉ lowRegion x → g k = 0) →
    T (S.expVec (h + g)) =ᵐ[volume] (fun X => bandScalar c j h X • S.expVec g)

private theorem band_read_displacement_ae (S : Sectors x.H) (T : x.H.E →L[ℂ] FrameSpace x.H)
    (hT : BandCoherentLaw S j T) {h : Amp} (hh : Amplitude h)
    (hhV : ∀ᵐ k ∂volume, k ∈ lowRegion x → h k = 0)
    {u : x.H.E} (hu : u ∈ sharpOffBand S (lowRegion x)ᶜ) :
    T (S.displacement h u) =ᵐ[volume]
      (fun X => Complex.exp (-pairAmp h h / 2) • (bandScalar c j h X • u)) := by
  let α := Complex.exp (-pairAmp h h / 2)
  let s := (innerSL ℂ S.vac).compLp (T (S.expVec (h + 0)))
  let B : x.H.E →L[ℂ] FrameSpace x.H :=
    (((ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] x.H.E →L[ℂ] x.H.E).flip.compLpL₂
      2 (volume : Measure Forty)).flip s)
  have hs : ⇑s =ᵐ[volume] bandScalar c j h := by
    have h0 := hT h 0 hh zero_amplitude hhV (ae_of_all _ (fun _ _ => rfl))
    filter_upwards [(innerSL ℂ S.vac).coeFn_compLp (T (S.expVec (h + 0))), h0] with X hsX h0X
    rw [hsX, h0X]
    change ⟪S.vac, bandScalar c j h X • S.vac⟫_ℂ = _
    rw [inner_smul_right, S.vac_unit, mul_one]
  have hB (v : x.H.E) : B v =ᵐ[volume] (fun X => bandScalar c j h X • v) := by
    let L := (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] x.H.E →L[ℂ] x.H.E).flip v
    change L.compLp s =ᵐ[volume] _
    filter_upwards [L.coeFn_compLp s, hs] with X hLX hsX
    rw [hLX]
    change s X • v = _
    rw [hsX]
  let A := T.comp (unitaryOp (S.displacement h)) - α • B
  have hK : sharpOffBand S (lowRegion x)ᶜ ≤ A.ker := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨g, hg, hgV, rfl⟩
      change T (S.displacement h (S.expVec g)) - α • B (S.expVec g) = 0
      apply sub_eq_zero.mpr
      rw [band_displacement_coherent S hh hg hhV hgV, map_smul]
      change α • T (S.expVec (h + g)) = α • B (S.expVec g)
      congr 1
      exact Lp.ext ((hT h g hh hg hhV hgV).trans (hB (S.expVec g)).symm)
    · exact A.isClosed_ker
  have hEq : T (S.displacement h u) = α • B u := sub_eq_zero.mp (hK hu)
  rw [hEq]
  filter_upwards [Lp.coeFn_smul α (B u), hB u] with X hαX hBX
  change (α • B u) X = α • (bandScalar c j h X • u)
  rw [hαX]
  change α • (B u) X = α • (bandScalar c j h X • u)
  rw [hBX]

/-- The band read commutes with the pointwise action of a bounded
operator that commutes with all Weyl displacements outside the low region. -/
theorem band_intertwine (S : Sectors x.H) (T : x.H.E →L[ℂ] FrameSpace x.H)
    (hT : BandCoherentLaw S j T) (Q : Op x.H) (hQ : BandCommutes S (lowRegion x) Q)
    (v : x.H.E) : T (Q v) = Q.compLp (T v) := by
  let L := Q.compLpL 2 (volume : Measure Forty)
  have hEq : T.comp Q = L.comp T := by
    apply ContinuousLinearMap.ext_on S.expVec_total
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨h, g, hh, hg, hhV, hgV, rfl⟩ := split_coherent_labels (lowRegion_measurable x) hf
    change T (Q (S.expVec (h + g))) = L (T (S.expVec (h + g)))
    have hgK : S.expVec g ∈ sharpOffBand S (lowRegion x)ᶜ :=
      sharpOffBand_expVec_mem S hg hgV
    have hQgK := band_preserves_low S (lowRegion_measurable x) Q hQ hgK
    have hMove : T (Q (S.displacement h (S.expVec g))) = L (T (S.displacement h (S.expVec g))) := by
      rw [hQ h hh hhV]
      apply Lp.ext
      filter_upwards [band_read_displacement_ae S T hT hh hhV hQgK,
        band_read_displacement_ae S T hT hh hhV hgK, Q.coeFn_compLpL (T (S.displacement h (S.expVec g)))]
        with X hQX hX hLX
      change T (S.displacement h (Q (S.expVec g))) X = (Q.compLpL 2 volume (T (S.displacement h (S.expVec g)))) X
      rw [hQX, hLX, hX, map_smul, map_smul]
    rw [band_displacement_coherent S hh hg hhV hgV] at hMove
    simp only [map_smul] at hMove
    have hc := congrArg (fun w : FrameSpace x.H => (Complex.exp (-pairAmp h h / 2))⁻¹ • w) hMove
    simpa only [smul_smul, inv_mul_cancel₀ (Complex.exp_ne_zero _), one_smul] using hc
  exact DFunLike.congr_fun hEq v

end QG.Scalar.Measurements.Laboratory
