import QG.Boson.Irreducible
import QG.Boson.Cyclic

/-! Scalarity of a symmetric graph map using the ordinary coherent orbit. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Integration

open ScalarModel Boson Recognition
open private ray_positive_coeff_zero from QG.Boson.Irreducible

/-- A symmetric map on a domain containing the labelled coherent orbit is
scalar there if it commutes with each labelled displacement on the vacuum. -/
theorem ordinaryGraph_scalar {H : Hilbert} (S : Sectors H) {h : ℝ} (hh : 0 < h)
    {D : Set H.E} (F : H.E → H.E) (hVac : S.vac ∈ D)
    (hDom : ∀ z : Label, S.displacement (amplitude h z) S.vac ∈ D)
    (hSymm : ∀ x ∈ D, ∀ y ∈ D, ⟪F x, y⟫_ℂ = ⟪x, F y⟫_ℂ)
    (hComm : ∀ z : Label, F (S.displacement (amplitude h z) S.vac) =
      S.displacement (amplitude h z) (F S.vac)) :
    ∃ s : ℂ, ∀ v ∈ D, F v = s • v := by
  have hPair (z : Label) : ⟪F S.vac, S.expVec (amplitude h z)⟫_ℂ =
      ⟪S.expVec (-(amplitude h z)), F S.vac⟫_ℂ := by
    let f := amplitude h z
    have hf : Amplitude f := amplitude_valid hh z
    have he := hSymm S.vac hVac (S.displacement f S.vac) (hDom z)
    rw [hComm z] at he
    have hIso := (S.displacement f).inner_map_map ((S.displacement f).symm S.vac) (F S.vac)
    rw [LinearIsometryEquiv.apply_symm_apply] at hIso
    rw [hIso] at he
    have hn : pairAmp (-f) (-f) = pairAmp f f := by simp [pairAmp]
    rw [S.displacement_symm hf] at he
    change ⟪F S.vac, S.displacement f (S.expVec 0)⟫_ℂ =
      ⟪S.displacement (-f) (S.expVec 0), F S.vac⟫_ℂ at he
    rw [S.displacement_vac hf, S.displacement_vac (amplitude_neg hf),
      inner_smul_right, inner_smul_left, hn, ← Complex.exp_conj] at he
    simp only [map_div₀, map_neg, pair_conj f f, map_ofNat] at he
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) he
  have hAll (f : Amp) (hf : Amplitude f) : ⟪F S.vac, S.expVec f⟫_ℂ =
      ⟪S.expVec (-f), F S.vac⟫_ℂ := by
    obtain ⟨z, hz⟩ := label_approx hh hf
    let ha (i : ℕ) := amplitude_valid hh (z i)
    have hu := S.expVec_tendsto ha hf hz
    have hn : Tendsto (fun i => ampLp (-amplitude h (z i))) atTop (𝓝 (ampLp (-f))) := by
      simpa only [ampLp_neg hf, ampLp_neg (ha _)] using hz.neg
    have hw := S.expVec_tendsto (fun i => amplitude_neg (ha i)) (amplitude_neg hf) hn
    exact tendsto_nhds_unique ((tendsto_const_nhds.inner (𝕜 := ℂ) hu).congr (fun i => hPair (z i)))
      (hw.inner tendsto_const_nhds)
  have hZero (n : ℕ) (hn : n ≠ 0) : S.wave n (F S.vac) =ᵐ[volume] 0 := by
    apply sector_zero_of_powers (S.valid n (F S.vac))
    intro g hg
    have h := ray_positive_coeff_zero S hg (x := F S.vac) (y := F S.vac)
      (fun α => hAll (α • g) (amplitude_smul α hg)) hn
    rw [exponential_factor, sector_smul_left, map_inv₀, Complex.conj_ofReal] at h
    exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by positivity)).ne'))
  let s : ℂ := ⟪S.vac, F S.vac⟫_ℂ
  have hs : F S.vac = s • S.vac := vacuum_line (S.fock h) _ hZero
  refine ⟨conj s, fun v hv => eqByTotal S.translate_total ?_⟩
  rintro ⟨g, hg⟩
  obtain ⟨z, hz⟩ := label_approx hh hg
  have hLim := S.displacement_tendsto (fun i => amplitude_valid hh (z i)) hg hz S.vac
  have hTest (i : ℕ) : ⟪S.displacement (amplitude h (z i)) S.vac, F v⟫_ℂ =
      ⟪S.displacement (amplitude h (z i)) S.vac, (conj s) • v⟫_ℂ := by
    rw [← hSymm _ (hDom _) _ hv, hComm, hs, map_smul, inner_smul_left, inner_smul_right]
  exact tendsto_nhds_unique ((hLim.inner (𝕜 := ℂ) tendsto_const_nhds).congr hTest)
    (hLim.inner tendsto_const_nhds)

end QG.Scalar.Integration
