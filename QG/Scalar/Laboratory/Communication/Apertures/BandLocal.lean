import QG.Scalar.Laboratory.Communication.Apertures.BandRead
import QG.Scalar.Fields.Returns.Sharp.SharpReturnBandCommutant

/-! Exterior Weyl commutation preserves the complementary occupation
subspace on the same sectors. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition QG.Scalar.Fields
open private amplitude_offBand sharpOffBand_projection_expVec from
  QG.Scalar.Fields.Returns.Sharp.SharpReturnBandProjection
open private vacuum_pair_of_ray from QG.Scalar.Fields.Returns.Sharp.SharpReturnBandCommutant

variable {H : Hilbert} {V : Set Space3}

def BandCommutes (S : Sectors H) (V : Set Space3) (Q : Op H) : Prop :=
  ∀ f : Amp, Amplitude f → (∀ᵐ k ∂volume, k ∈ V → f k = 0) → ∀ v,
    Q (S.displacement f v) = S.displacement f (Q v)

theorem lowRegion_measurable {c : Constants} (x : Realized c) : MeasurableSet (lowRegion x) :=
  measurableSet_lt (by fun_prop) measurable_const

theorem split_coherent_labels (hV : MeasurableSet V) {f : Amp} (hf : Amplitude f) :
    ∃ h g : Amp, Amplitude h ∧ Amplitude g ∧
      (∀ᵐ k ∂volume, k ∈ V → h k = 0) ∧
      (∀ᵐ k ∂volume, k ∉ V → g k = 0) ∧ h + g = f := by
  classical
  let h := Vᶜ.indicator f
  let g := V.indicator f
  have hg : Amplitude g := by
    simpa only [compl_compl, g] using amplitude_offBand hV.compl hf
  refine ⟨h, g, amplitude_offBand hV hf, hg, ?_, ?_, ?_⟩
  · exact ae_of_all _ (fun k hk => Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hk) _)
  · exact ae_of_all _ (fun k hk => Set.indicator_of_notMem hk _)
  · funext k
    by_cases hk : k ∈ V <;> simp [h, g, hk]

theorem band_pair_zero {h g : Amp}
    (hhV : ∀ᵐ k ∂volume, k ∈ V → h k = 0)
    (hgV : ∀ᵐ k ∂volume, k ∉ V → g k = 0) : pairAmp h g = 0 := by
  unfold pairAmp
  rw [← integral_zero Space3 ℂ]
  apply integral_congr_ae
  filter_upwards [hhV, hgV] with k hhk hgk
  by_cases hk : k ∈ V
  · simp [hhk hk]
  · simp [hgk hk]

theorem band_displacement_coherent (S : Sectors H) {h g : Amp}
    (hh : Amplitude h) (hg : Amplitude g)
    (hhV : ∀ᵐ k ∂volume, k ∈ V → h k = 0)
    (hgV : ∀ᵐ k ∂volume, k ∉ V → g k = 0) :
    S.displacement h (S.expVec g) = Complex.exp (-pairAmp h h / 2) • S.expVec (h + g) := by
  rw [S.ordinary hh hg, shiftCoeff, band_pair_zero hhV hgV, sub_zero]

private theorem exterior_displacement_swap (S : Sectors H) {h g : Amp}
    (hh : Amplitude h) (hg : Amplitude g)
    (hhV : ∀ᵐ k ∂volume, k ∈ V → h k = 0)
    (hgV : ∀ᵐ k ∂volume, k ∉ V → g k = 0) (v : H.E) :
    S.displacement h (S.displacement g v) = S.displacement g (S.displacement h v) := by
  rw [S.displacement_swap hh hg, band_pair_zero hhV hgV, Complex.zero_im,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul]

private theorem band_vacuum_pair (S : Sectors H) (Q : Op H) (hQ : BandCommutes S V Q)
    {f : Amp} (hf : Amplitude f) (hfV : ∀ᵐ k ∂volume, k ∈ V → f k = 0) :
    ⟪S.expVec f,Q S.vac⟫_ℂ = ⟪S.vac,Q S.vac⟫_ℂ := by
  apply vacuum_pair_of_ray S hf (x := Q.adjoint S.vac)
  intro a
  let g := a • f
  have hg : Amplitude g := amplitude_smul a hf
  have hgV : ∀ᵐ k ∂volume, k ∈ V → g k = 0 := hfV.mono fun k hk hm => by
    change a • f k = 0
    rw [hk hm, smul_zero]
  have he : ⟪S.vac,Q (S.displacement g S.vac)⟫_ℂ =
      ⟪(S.displacement g).symm S.vac,Q S.vac⟫_ℂ := by
    rw [hQ g hg hgV]
    simpa only [LinearIsometryEquiv.apply_symm_apply] using
      (S.displacement g).inner_map_map ((S.displacement g).symm S.vac) (Q S.vac)
  have hn : pairAmp (-g) (-g) = pairAmp g g := by simp [pairAmp]
  rw [S.displacement_symm hg, Sectors.vac, S.displacement_vac hg,
    S.displacement_vac (amplitude_neg hg), map_smul, inner_smul_right, inner_smul_left,
    hn, ← Complex.exp_conj] at he
  simp only [map_div₀, map_neg, pair_conj g g, map_ofNat] at he
  rw [Q.adjoint_inner_left]
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) he

private theorem band_matrix_pair (S : Sectors H) (Q : Op H) (hQ : BandCommutes S V Q)
    {h g g' : Amp} (hh : Amplitude h) (hg : Amplitude g) (hg' : Amplitude g')
    (hhV : ∀ᵐ k ∂volume, k ∈ V → h k = 0)
    (hgV : ∀ᵐ k ∂volume, k ∉ V → g k = 0)
    (hg'V : ∀ᵐ k ∂volume, k ∉ V → g' k = 0) :
    ⟪S.expVec (h + g),Q (S.expVec g')⟫_ℂ = ⟪S.expVec g,Q (S.expVec g')⟫_ℂ := by
  let R := (unitaryOp (S.displacement (-g))).comp (Q.comp (unitaryOp (S.displacement g')))
  have hNeg : ∀ᵐ k ∂volume, k ∉ V → (-g) k = 0 :=
    hgV.mono fun k hk hm => by simp [hk hm]
  have hR : BandCommutes S V R := by
    intro f hf hfV v
    change S.displacement (-g) (Q (S.displacement g' (S.displacement f v))) =
      S.displacement f (S.displacement (-g) (Q (S.displacement g' v)))
    rw [← exterior_displacement_swap S hf hg' hfV hg'V, hQ f hf hfV,
      exterior_displacement_swap S hf (amplitude_neg hg) hfV hNeg]
  have hMove (u : H.E) : ⟪u,R S.vac⟫_ℂ =
      ⟪S.displacement g u,Q (S.displacement g' S.vac)⟫_ℂ := by
    change ⟪u,S.displacement (-g) (Q (S.displacement g' S.vac))⟫_ℂ = _
    rw [← S.displacement_symm hg]
    simpa only [LinearIsometryEquiv.apply_symm_apply] using
      ((S.displacement g).inner_map_map u ((S.displacement g).symm (Q (S.displacement g' S.vac)))).symm
  have hMatrix := band_vacuum_pair S R hR hh hhV
  have hPair : pairAmp g h = 0 := by rw [← pair_conj h g, band_pair_zero hhV hgV, map_zero]
  rw [hMove, hMove, S.ordinary hg hh, shiftCoeff, hPair, sub_zero, add_comm g h, Sectors.vac,
    S.displacement_vac hg, S.displacement_vac hg', map_smul, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right] at hMatrix
  exact mul_left_cancel₀ (Complex.exp_ne_zero _)
    (mul_left_cancel₀ ((map_ne_zero (starRingEnd ℂ)).2 (Complex.exp_ne_zero _)) hMatrix)

private theorem band_projection_split (S : Sectors H) (hV : MeasurableSet V)
    {h g : Amp} (hh : Amplitude h) (hg : Amplitude g)
    (hhV : ∀ᵐ k ∂volume, k ∈ V → h k = 0)
    (hgV : ∀ᵐ k ∂volume, k ∉ V → g k = 0) :
    (sharpOffBand S Vᶜ).starProjection (S.expVec (h + g)) = S.expVec g := by
  rw [sharpOffBand_projection_expVec S hV.compl (amplitude_add hh hg)]
  apply S.expVec_congr (amplitude_offBand hV.compl (amplitude_add hh hg)) hg
  simp only [compl_compl]
  filter_upwards [hhV, hgV] with k hhk hgk
  by_cases hk : k ∈ V
  · simp [hk, hhk hk]
  · simp [hk, hgk hk]

/-- A bounded operator commuting with exterior ordinary displacements
preserves the closed span of the low coherent vectors. -/
theorem band_preserves_low (S : Sectors H) (hV : MeasurableSet V)
    (Q : Op H) (hQ : BandCommutes S V Q) {u : H.E} (hu : u ∈ sharpOffBand S Vᶜ) :
    Q u ∈ sharpOffBand S Vᶜ := by
  let K := sharpOffBand S Vᶜ
  let A := K.starProjection.comp Q - Q
  have hK : K ≤ A.ker := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨g', hg', hg'V, rfl⟩
      have hFix : K.starProjection (Q (S.expVec g')) = Q (S.expVec g') := by
        apply eqByTotal S.total
        rintro ⟨f, hf⟩
        obtain ⟨h, g, hh, hg, hhV, hgV, rfl⟩ := split_coherent_labels hV hf
        change ⟪S.expVec (h + g),K.starProjection (Q (S.expVec g'))⟫_ℂ =
          ⟪S.expVec (h + g),Q (S.expVec g')⟫_ℂ
        rw [← K.inner_starProjection_left_eq_right, band_projection_split S hV hh hg hhV hgV]
        exact (band_matrix_pair S Q hQ hh hg hg' hhV hgV hg'V).symm
      change K.starProjection (Q (S.expVec g')) - Q (S.expVec g') = 0
      rw [hFix, sub_self]
    · exact A.isClosed_ker
  have hFix : K.starProjection (Q u) - Q u = 0 := hK hu
  exact K.starProjection_eq_self_iff.mp (sub_eq_zero.mp hFix)

end QG.Scalar.Measurements.Laboratory
