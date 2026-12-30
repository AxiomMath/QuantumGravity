import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysical
import QG.Scalar.Fields.Occupation.FockSector

/-! The norm of a one-leg contraction with a survivor-dependent kernel. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Removal

open private countContract_flip from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountContract
open private countSingleRaw_sq from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysical

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- A uniform bound on each removed-mode fibre gives a bound on the
whole output sector, including every spectator momentum and spin. -/
theorem newton_hit_fibre_norm {H : Hilbert} (S : Sectors H) (k : ℕ) {v y : H.E}
    {K : Modes k × Modes 1 → ℂ} (hK : AEStronglyMeasurable K ((dm k).prod (dm 1)))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hRows : ∀ᵐ q ∂dm k, MemLp (fun x => K (q,x)) 2 (dm 1) ∧
      (∫ x, ‖K (q,x)‖ ^ 2 ∂dm 1) ≤ δ ^ 2)
    (hWave : ∀ᵐ q : Shell k ∂volume, ∀ p : Spins k,
      S.wave k y q p = ∫ x, K ((q,p),x) * raw (S.wave (1+k) v) x (q,p) ∂dm 1)
    (hOther : ∀ m, m ≠ k → S.wave m y =ᵐ[volume] 0) :
    ‖y‖ ≤ (Real.sqrt ((k : ℝ)+1) * δ) * ‖v‖ := by
  have hBound := (regularPairFibre_contract hK (countContract_flip (S.valid (1+k) v)) hδ hRows).2
  have hNorm : ‖y‖ ^ 2 = (sectorInner (S.wave k y) (S.wave k y)).re := by
    have h := congrArg Complex.re (sector_only_pairing S hOther y)
    simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, Complex.ofReal_re] using h
  have hOut : ‖y‖ ^ 2 =
      ∫ z : Modes k, ‖∫ x, K (z,x) * raw (S.wave (1+k) v) x z ∂dm 1‖ ^ 2 ∂dm k := by
    rw [hNorm, ← sector_integral_sq (S.valid k y)]
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hWave] with z hz
    exact congrArg (fun a : ℂ => ‖a‖ ^ 2) (hz z.2)
  have hRaw :
      (∫ z : Modes k × Modes 1, ‖raw (S.wave (1+k) v) z.2 z.1‖ ^ 2 ∂(dm k).prod (dm 1)) =
        ((k : ℝ)+1) * (sectorInner (S.wave (1+k) v) (S.wave (1+k) v)).re := by
    have hSwap : MeasurePreserving
        (MeasurableEquiv.prodComm : Modes k × Modes 1 ≃ᵐ Modes 1 × Modes k)
        ((dm k).prod (dm 1)) ((dm 1).prod (dm k)) := Measure.measurePreserving_swap
    exact (hSwap.integral_comp' (fun z => ‖raw (S.wave (1+k) v) z.1 z.2‖ ^ 2)).trans
      (countSingleRaw_sq (S.valid (1+k) v))
  have hInput : (sectorInner (S.wave (1+k) v) (S.wave (1+k) v)).re ≤ ‖v‖ ^ 2 := by
    have h := Complex.hasSum_re (S.inner v v)
    refine (h.summable.le_tsum (1+k) (fun m _ => ?_)).trans_eq ?_
    · rw [← sector_integral_sq (S.valid m v)]
      positivity
    · simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_pow, Complex.ofReal_re] using h.tsum_eq
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  calc
    ‖y‖ ^ 2 ≤ δ ^ 2 * (((k : ℝ)+1) * (sectorInner (S.wave (1+k) v) (S.wave (1+k) v)).re) := by
      rw [hOut, ← hRaw]
      exact hBound
    _ ≤ δ ^ 2 * (((k : ℝ)+1) * ‖v‖ ^ 2) := by gcongr
    _ = ((Real.sqrt ((k : ℝ)+1) * δ) * ‖v‖) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring

end QG.Scalar.Laboratory
