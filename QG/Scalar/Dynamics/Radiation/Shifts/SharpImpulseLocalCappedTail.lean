import QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocalTail

/-! Active-energy tail bounds from an incident active-energy cap. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

variable {H : Hilbert} {c : Constants}

private theorem impulse_active_graph_of_cap (E : Spectrum H) (hE : E.nonnegative)
    {s q d : ℝ} (hs : 0 ≤ s) (hq : 0 ≤ q) (hd : 0 ≤ d) {v : H.E} (hv : E.P (Iic d) v = v) :
    ∃ z, Graph (E.mult fun e => powerSymbol q (s+e)) v z ∧ ‖z‖ ≤ (1+s+d)^q*‖v‖ := by
  let g (e : ℝ) := powerSymbol q (s+e)
  let I := Icc (0 : ℝ) d
  let p := I.indicator g
  have hg : Measurable g := (powerMeas q).comp (by fun_prop)
  have hB (e : ℝ) : ‖p e‖ ≤ (1+s+d)^q := by
    change ‖I.indicator g e‖ ≤ _
    by_cases he : e ∈ I
    · have hBase : 0 ≤ 1+(s+e) := by linarith [he.1]
      rw [indicator_of_mem he, show g e = (((1+(s+e))^q : ℝ) : ℂ) from rfl, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hBase q)]
      exact Real.rpow_le_rpow hBase (by linarith [he.2]) hq
    · rw [indicator_of_notMem he, norm_zero]
      positivity
  have hp : IsBoundedBorel p := ⟨hg.indicator measurableSet_Icc, _, hB⟩
  have hSupp : ∀ᵐ e ∂E.law v, e ∈ Iic d := by
    have hProj : ∀ᵐ e ∂E.law (E.P (Iic d) v), e ∈ Iic d := by
      rw [projLaw E measurableSet_Iic]
      exact ae_restrict_mem measurableSet_Iic
    rwa [hv] at hProj
  have he : p =ᵐ[E.law v] g := by
    filter_upwards [positiveAE hE v, hSupp] with e he hd'
    exact indicator_of_mem (show e ∈ I from ⟨he, hd'⟩) g
  refine ⟨E.bounded p v, (graphCongr E hp.1 hg he).mp (graphBounded E hp v), ?_⟩
  exact (E.bounded p).le_of_opNorm_le (boundedNorm E hp (by positivity) hB) v

/-- For either orientation the active-energy tail depends only on the
incident active cap. The input has unrestricted exterior energy. -/
theorem shifted_impulse_active_tail (a : Shear c) (S : Sectors H)
    {f : Amp} (hf : Annular f) {δ R q ζ K M : ℝ}
    (hδ : 0 < δ) (hR : 0 ≤ R) (hBand : ∀ k, ¬ (δ ≤ ‖k‖ ∧ ‖k‖ ≤ R) → f k = 0)
    (hq : 0 ≤ q) (hζ : 0 < ζ) (hK : 0 ≤ K) (hM : 0 ≤ M) :
    ∃ C ≥ (1 : ℝ), ∀ {L b t : ℝ}, 1 ≤ L → |b| ≤ M → |t| ≤ K* |b| →
      ∀ (B : WhiteBasis) {V : Set Space3} (hV : MeasurableSet V),
        impulseAnnulus δ R L ⊆ V →
        let E := impulseActiveEnergy S c.hbar hV
        let U := a.W S B (dilate L ((L*t) • f))
        let s := L*b^2
        ∀ {A d : ℝ}, 0 ≤ A → 0 ≤ d → ∀ {v : H.E}, E.P (Iic A) v = v →
          let price := C*L^ζ*((1+s+A)/(1+s+d))^q*‖v‖
          ‖E.P (Ioi d) (U v)‖ ≤ price ∧ ‖E.P (Ioi d) (U.symm v)‖ ≤ price := by
  obtain ⟨C,hC,hG⟩ := shifted_impulse_active a S hf hδ hR hBand hq hζ hK hM
  refine ⟨C,hC,?_⟩
  intro L b t hL hb ht B V hV hSub E U s A d hA hd v hv price
  have hs : 0 ≤ s := mul_nonneg (zero_le_one.trans hL) (sq_nonneg _)
  have hE := impulseActiveEnergy_nonnegative S c.quantum.le hV
  obtain ⟨z,hz,hzN⟩ := impulse_active_graph_of_cap E hE hs hq hA hv
  have hTail {w y : H.E} (hy : Graph (E.mult fun e => powerSymbol q (s+e)) w y)
      (hyN : ‖y‖ ≤ C*L^ζ*‖z‖) : ‖E.P (Ioi d) w‖ ≤ price := by
    have hD : 0 ≤ (1+s+d)^(-q) := by positivity
    have hCL : 0 ≤ C*L^ζ := by positivity [zero_le_one.trans hC, zero_le_one.trans hL]
    calc
      _ ≤ (1+s+d)^(-q)*‖y‖ := impulse_active_tail_of_graph E hs hq hd hy
      _ ≤ (1+s+d)^(-q)*(C*L^ζ*((1+s+A)^q*‖v‖)) :=
        mul_le_mul_of_nonneg_left (hyN.trans (mul_le_mul_of_nonneg_left hzN hCL)) hD
      _ = price := by
        dsimp only [price]
        rw [Real.rpow_neg (by positivity : 0 ≤ 1+s+d), Real.div_rpow (by positivity) (by positivity),
          div_eq_mul_inv]
        ring
  obtain ⟨⟨y,hy,hyN⟩, ⟨w,hw,hwN⟩⟩ := hG hL hb ht B hV hSub hz
  exact ⟨hTail hy hyN, hTail hw hwN⟩

end QG.Scalar.Dynamics.Radiation
