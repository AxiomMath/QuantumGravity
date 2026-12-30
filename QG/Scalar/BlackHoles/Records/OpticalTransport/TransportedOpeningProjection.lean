import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightBeltGraph
import QG.Scalar.BlackHoles.Records.OpticalTransport.OpeningPacketCapture

/-! The literal slit and sharp-window losses control capture by the installed opening. -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff SchwartzMap

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven QG.Canonical.RelayBank
open private openingProjection from QG.Scalar.BlackHoles.Records.OpticalTransport.OpeningPacketCapture
open private optical_distance_space lp_sq_eq from QG.Scalar.BlackHoles.Records.OpticalTransport.TransportedBeltProjection
open private opticalBplus_memLp opticalBplusLp opticalBplusLp_norm from
  QG.Scalar.BlackHoles.Records.OpticalTransport.RadialOpticalTransport

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ}
  {s₀ : ℕ} {t : Schedule F d R s₀} {L : Route t} {H : Harmonics}
  {u : t.Port} {q y δ : ℝ}

/-- The squared projection residual for the slit-cut transport is bounded by
the uncut transport's tail outside the original sharp opening and its
full-line rejected spectral mass. All norms and integrals use Lebesgue measure. -/
theorem transportedOpening_projection_sq_le (A : Opening x H L u q y δ) (hR : 0 < R)
    (hy : y ∈ Icc (1 : ℝ) 4) (b : ℝ) {f : Wave} (hf : positiveBand f)
    (hunit : ‖radialLp hf‖ = 1) :
    let v := radialLp (opticalCutSpectrum_positiveBand L.slit hR b hf)
    let X := aperturePullback L.slit b (Bplus f)
    let S := ∫ z in (openingDistanceWindow d R y)ᶜ, ‖X z‖^2
    let E := ∫ p, ‖opticalRejectedSpectrum L.slit b f 0 p‖^2
    ‖v - openingProjection A v‖^2 ≤ 4 * (2 * S + 8 * E + 4 * Real.sqrt E) := by
  dsimp only
  let g := opticalTransportSpectrum L.slit b f
  let j := opticalRejectedSpectrum L.slit b f 0
  let η := fun p => (L.slit.η p : ℂ)
  let V := opticalCutSpectrum L.slit b f
  let hv := opticalCutSpectrum_positiveBand L.slit hR b hf
  let hw := opticalTransportSpectrum_cut_positiveBand L.slit hR b hf (k := 2) (by decide)
  let W : 𝓢(ℝ, ℂ) := hw.2.1.toSchwartzMap (contDiff_infty.mpr hw.1)
  let X := aperturePullback L.slit b (Bplus f)
  let I := (openingDistanceWindow d R y)ᶜ
  let S := ∫ z in I, ‖X z‖^2
  let E := ∫ p, ‖j p‖^2
  obtain ⟨G, hG⟩ := opticalTransportSpectrum_schwartz L.slit hR b hf
  let Z := G - W
  have hX : Bplus (G : Wave) = X := hG ▸ (opticalTransportSpectrum_Bplus L.slit hR b hf).2
  have hGmass : (∫ p, ‖G p‖^2) = 1 := by
    have h := lp_sq_eq (opticalBplus_memLp hf)
    change ‖opticalBplusLp hf‖^2 = _ at h
    rw [opticalBplusLp_norm hf, hunit, one_pow] at h
    rw [← (opticalBplus_schwartz_plancherel G).2, hX, aperturePullback_mass_univ L.slit hR]
    exact h.symm
  have hsq {g' : Wave} (hg' : MemLp g' 2 volume) :
      Integrable (fun p => ‖g' p‖^2) :=
    (memLp_two_iff_integrable_sq_norm hg'.aestronglyMeasurable).mp hg'
  have hη (p : ℝ) : ‖η p‖ ≤ 1 := by
    have h := L.slit.band.2.1 p
    simpa only [η, Complex.norm_real, Real.norm_of_nonneg h.1] using h.2
  let V₀ : 𝓢(ℝ, ℂ) := hv.2.1.toSchwartzMap (contDiff_infty.mpr hv.1)
  have hj : (G - V₀ : 𝓢(ℝ, ℂ)) = j := by
    funext p
    change G p - η p ^ 1 * g p = j p
    rw [congrFun hG p]
    simp only [j, opticalRejectedSpectrum, pow_zero, mul_one, pow_one, Complex.ofReal_sub,
      Complex.ofReal_one, g, η]
    ring
  have hjI : Integrable (fun p => ‖j p‖^2) := by
    rw [← hj]
    exact hsq ((G - V₀).memLp 2 volume)
  have hZ (p : ℝ) : ‖Z p‖ ≤ 2 * ‖j p‖ := by
    change ‖G p - η p ^ 2 * g p‖ ≤ _
    rw [congrFun hG p, show g p - η p ^ 2 * g p = (1 + η p) * j p from by
      simp only [j, opticalRejectedSpectrum, pow_zero, mul_one, Complex.ofReal_sub,
        Complex.ofReal_one, η, g]
      ring]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      ((norm_add_le _ _).trans (by rw [norm_one]; linarith [hη p])) (norm_nonneg _)
  have hZmass : (∫ p, ‖Z p‖^2) ≤ 4 * E := by
    have h := integral_mono (hsq (Z.memLp 2 volume)) (hjI.const_mul 4) (fun p => by
      have hp := pow_le_pow_left₀ (norm_nonneg _) (hZ p) 2
      convert hp using 1; ring)
    rwa [integral_const_mul] at h
  have hVI : Integrable (fun p => ‖V p‖^2) := hsq (V₀.memLp 2 volume)
  have hVmass : (∫ p, ‖V p‖^2) ≤ 1 := by
    rw [← hGmass]
    refine integral_mono hVI (hsq (G.memLp 2 volume)) (fun p => ?_)
    rw [congrFun hG p]
    change ‖η p ^ 1 * g p‖^2 ≤ ‖g p‖^2
    rw [pow_one, norm_mul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hη p)) _
  have hG₀ : ‖(G.memLp 2 volume).toLp (G : Wave)‖ = 1 := by
    have h := lp_sq_eq (G.memLp 2 volume)
    rw [hGmass] at h
    nlinarith [norm_nonneg ((G.memLp 2 volume).toLp (G : Wave))]
  have hZ₀ : ‖(Z.memLp 2 volume).toLp (Z : Wave)‖ ≤ 2 * Real.sqrt E := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [lp_sq_eq, mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    norm_num
    exact hZmass
  have hW₀ := norm_sub_norm_le ((G.memLp 2 volume).toLp (G : Wave))
    ((W.memLp 2 volume).toLp (W : Wave))
  rw [hG₀, ← MemLp.toLp_sub] at hW₀
  have hle : 1 - ‖(W.memLp 2 volume).toLp (W : Wave)‖ ≤ 2 * Real.sqrt E :=
    hW₀.trans hZ₀
  have hLoss : (∫ p, ‖V p‖^2) - (∫ p, ‖W p‖^2) ≤ 4 * Real.sqrt E := by
    rw [← lp_sq_eq (W.memLp 2 volume)]
    nlinarith [sq_nonneg (‖(W.memLp 2 volume).toLp (W : Wave)‖ - 1)]
  have hSpace : (∫ z in I, ‖Bplus (W : Wave) z‖^2) ≤ 2 * S + 8 * E := by
    have hGI := (opticalBplus_schwartz_plancherel G).1
    rw [hX] at hGI
    have hZI := (opticalBplus_schwartz_plancherel Z).1
    have hpoint (z : ℝ) : ‖Bplus (W : Wave) z‖^2 ≤
        2 * ‖X z‖^2 + 2 * ‖Bplus (Z : Wave) z‖^2 := by
      have he := congrFun (optical_distance_space G W) z
      change Bplus (G : Wave) z = Bplus (W : Wave) z + Bplus (Z : Wave) z at he
      rw [hX] at he
      have hwz : Bplus (W : Wave) z = X z - Bplus (Z : Wave) z := by rw [he, add_sub_cancel_right]
      rw [hwz]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
        (by nlinarith [sq_nonneg (‖X z‖ - ‖Bplus (Z : Wave) z‖)])
    have hI : MeasurableSet I := measurableSet_Ioc.compl
    have hm := setIntegral_mono_on (opticalBplus_schwartz_plancherel W).1.integrableOn
      ((hGI.const_mul 2).add (hZI.const_mul 2)).integrableOn hI (fun z _ => hpoint z)
    change (∫ z in I, ‖Bplus (W : Wave) z‖^2) ≤
      ∫ z in I, 2 * ‖X z‖^2 + 2 * ‖Bplus (Z : Wave) z‖^2 at hm
    rw [integral_add (hGI.const_mul 2).integrableOn (hZI.const_mul 2).integrableOn,
      integral_const_mul, integral_const_mul] at hm
    have hz := setIntegral_le_integral hZI (ae_of_all _ fun _ => sq_nonneg _) (s := I)
    rw [(opticalBplus_schwartz_plancherel Z).2] at hz
    exact hm.trans (by linarith)
  have hdef := openingWindow_defect_sq_le L hR hy hv
  have hηV : (fun p => η p * V p) = (W : Wave) := by
    funext p
    change η p * (η p ^ 1 * g p) = η p ^ 2 * g p
    ring
  change ‖radialLp hv - openingWindowOperator L y (radialLp hv)‖^2 ≤
    (∫ p, ‖V p‖^2 - ‖η p * V p‖^2) + ∫ z in I, ‖Bplus (fun p => η p * V p) z‖^2 at hdef
  rw [show (fun p => ‖V p‖^2 - ‖η p * V p‖^2) =
    (fun p => ‖V p‖^2 - ‖W p‖^2) from
      funext (fun p => by rw [congrFun hηV p]), hηV,
    integral_sub hVI (hsq (W.memLp 2 volume))] at hdef
  have hproj := pow_le_pow_left₀ (norm_nonneg _)
    (openingProjection_error A hR hy (radialLp hv)) 2
  change ‖radialLp hv - openingProjection A (radialLp hv)‖^2 ≤
    4 * (2 * S + 8 * E + 4 * Real.sqrt E)
  exact hproj.trans (by rw [mul_pow]; nlinarith)

end QG.Scalar.Records
