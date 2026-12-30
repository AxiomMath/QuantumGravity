import QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseShell

/-! Rapid physical impulse tails on separated total and active energy scales. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

variable {H : Hilbert} {c : Constants}

/-- Multiplicative enlargement of the total energy shell gives arbitrary
inverse powers of d whenever d is polynomially bounded by L. -/
theorem shifted_impulse_shell_rapid (a : Shear c) (S : Sectors H) {f : Amp} (hf : Annular f)
    {ε β N K M : ℝ} (hε : 0 < ε) (hβ : 0 < β) (hN : 0 ≤ N) (hK : 0 ≤ K) (hM : 0 ≤ M) :
    ∃ C ≥ (1 : ℝ), ∀ {L b t d : ℝ}, 1 ≤ L → |b| ≤ M → |t| ≤ K*|b| → 1 ≤ d → d ≤ L^β →
      ∀ (B : WhiteBasis),
        let E := (S.fock c.hbar).energy
        let U := a.W S B (dilate L ((L*t) • f))
        let s := L*b^2
        ∀ {Dmin Dmax : ℝ}, 0 ≤ Dmin → Dmin ≤ Dmax → 1+s ≤ Dmin*L^(-ε) →
          ∀ {v : H.E}, E.P (Icc Dmin Dmax) v = v →
          let price := C*d^(-N)*‖v‖
          let low := E.P (Iic (Dmin*L^(-ε)))
          let high := E.P (Ioi (Dmax*L^ε))
          (‖low (U v)‖ ≤ price ∧ ‖high (U v)‖ ≤ price) ∧
          (‖low (U.symm v)‖ ≤ price ∧ ‖high (U.symm v)‖ ≤ price) := by
  let q := 1+β*N/ε
  have hq : 0 ≤ q := by dsimp [q]; positivity
  obtain ⟨C,hC,hShell⟩ := shifted_impulse_shell a S hf hq hε hK hM
  refine ⟨C*2^q,one_le_mul_of_one_le_of_one_le hC (Real.one_le_rpow (by norm_num) hq),?_⟩
  intro L b t d hL hb ht hd hdL B E U s Dmin Dmax hmin hOrd hShift v hv price low high
  have hL₀ := zero_lt_one.trans_le hL
  have hs : 0 ≤ s := mul_nonneg hL₀.le (sq_nonneg b)
  have hmax : 0 ≤ Dmax := hmin.trans hOrd
  have hmin' : 0 ≤ Dmin*L^(-ε) := mul_nonneg hmin (Real.rpow_nonneg hL₀.le _)
  have hmax' : 0 ≤ Dmax*L^ε := mul_nonneg hmax (Real.rpow_nonneg hL₀.le _)
  have hShrink : L^(-ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (neg_nonpos.mpr hε.le)
  have hShiftMax : 1+s ≤ Dmax := hShift.trans
    ((mul_le_of_le_one_right hmin hShrink).trans hOrd)
  have hLow : (1+s+Dmin*L^(-ε))/(1+s+Dmin) ≤ 2*L^(-ε) := by
    apply (div_le_iff₀ (by positivity : 0 < 1+s+Dmin)).mpr
    calc
      _ ≤ (2*L^(-ε))*Dmin := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hCancel : L^(-ε)*L^ε = 1 := by rw [← Real.rpow_add hL₀, neg_add_cancel, Real.rpow_zero]
  have hHigh : (1+s+Dmax)/(1+s+Dmax*L^ε) ≤ 2*L^(-ε) := by
    apply (div_le_iff₀ (by positivity : 0 < 1+s+Dmax*L^ε)).mpr
    calc
      _ ≤ 2*Dmax := by linarith
      _ = (2*L^(-ε))*(Dmax*L^ε) := by
        rw [show (2*L^(-ε))*(Dmax*L^ε) = 2*Dmax*(L^(-ε)*L^ε) by ring, hCancel, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hExponent : ε+(-ε)*q = -(β*N) := by dsimp [q]; field_simp; ring
  have hPower : L^(-(β*N)) ≤ d^(-N) := by
    calc
      _ = (L^β)^(-N) := by rw [← Real.rpow_mul hL₀.le]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hd) hdL (neg_nonpos.mpr hN)
  have hPrice {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 2*L^(-ε)) :
      C*L^ε*r^q*‖v‖ ≤ price := by
    have hCL : 0 ≤ C*L^ε := by positivity [zero_le_one.trans hC]
    calc
      _ ≤ C*L^ε*(2*L^(-ε))^q*‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr hr' hq) hCL)
          (norm_nonneg _)
      _ = (C*2^q)*L^(-(β*N))*‖v‖ := by
        rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) (Real.rpow_nonneg hL₀.le _),
          ← Real.rpow_mul hL₀.le, show C*L^ε*(2^q*L^((-ε)*q)) =
            (C*2^q)*(L^ε*L^((-ε)*q)) by ring, ← Real.rpow_add hL₀, hExponent]
      _ ≤ price := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hPower (by positivity [zero_le_one.trans hC])) (norm_nonneg _)
  obtain ⟨⟨hUlo,hUhi⟩, ⟨hAdjlo,hAdjhi⟩⟩ := hShell hL hb ht B hmin hmax hmin' hmax' hv
  have hlo := hPrice (by positivity) hLow
  have hhi := hPrice (by positivity) hHigh
  exact ⟨⟨hUlo.trans hlo, hUhi.trans hhi⟩, ⟨hAdjlo.trans hlo, hAdjhi.trans hhi⟩⟩

/-- When the impulse acts in the outside group, any positive gap between
the input and output active-energy powers gives a rapid upper tail.
One may take α = 1-2θ and β = 1-θ. -/
theorem shifted_impulse_active_tail_rapid (a : Shear c) (S : Sectors H) {f : Amp} (hf : Annular f)
    {r R α β δ N K M : ℝ} (hr : 0 < r) (hR : 0 ≤ R)
    (hBand : ∀ k, ¬ (r ≤ ‖k‖ ∧ ‖k‖ ≤ R) → f k = 0)
    (hGap : α < β) (hδ : 0 < δ) (hN : 0 ≤ N) (hK : 0 ≤ K) (hM : 0 ≤ M) :
    ∃ C ≥ (1 : ℝ), ∀ {L b t d : ℝ}, 1 ≤ L → |b| ≤ M → |t| ≤ K*|b| →
      1 ≤ d → L ≤ d^(1/δ) → ∀ (B : WhiteBasis) {V : Set Space3} (hV : MeasurableSet V),
        impulseAnnulus r R L ⊆ V →
        let E := impulseActiveEnergy S c.hbar hV
        let U := a.W S B (dilate L ((L*t) • f))
        let s := L*b^2
        ∀ {A : ℝ}, 1+s ≤ A → A ≤ d^α → ∀ {v : H.E}, E.P (Iic A) v = v →
          let price := C*d^(-N)*‖v‖
          ‖E.P (Ioi (d^β)) (U v)‖ ≤ price ∧ ‖E.P (Ioi (d^β)) (U.symm v)‖ ≤ price := by
  let q := (N+1)/(β-α)
  have hGap₀ : 0 < β-α := sub_pos.mpr hGap
  have hq : 0 ≤ q := by dsimp [q]; positivity
  obtain ⟨C,hC,hTail⟩ := shifted_impulse_active_tail a S hf hr hR hBand hq hδ hK hM
  refine ⟨C*2^q,one_le_mul_of_one_le_of_one_le hC (Real.one_le_rpow (by norm_num) hq),?_⟩
  intro L b t d hL hb ht hd hLd B V hV hSub E U s A hsA hAd v hv price
  have hd₀ := zero_lt_one.trans_le hd
  have hL₀ := zero_lt_one.trans_le hL
  have hs : 0 ≤ s := mul_nonneg hL₀.le (sq_nonneg _)
  have hA : 0 ≤ A := (by positivity : 0 ≤ 1+s).trans hsA
  have hdβ : 0 ≤ d^β := Real.rpow_nonneg hd₀.le _
  have hRatio : (1+s+A)/(1+s+d^β) ≤ 2*d^(α-β) := by
    have hD : 0 < 1+s+d^β := by positivity
    apply (div_le_iff₀ hD).mpr
    calc
      _ ≤ 2*d^α := by linarith
      _ = (2*d^(α-β))*d^β := by
        rw [mul_assoc, ← Real.rpow_add hd₀, sub_add_cancel]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hLpow : L^δ ≤ d := by
    calc
      _ ≤ (d^(1/δ))^δ := Real.rpow_le_rpow hL₀.le hLd hδ.le
      _ = d := by rw [← Real.rpow_mul hd₀.le, one_div, inv_mul_cancel₀ hδ.ne', Real.rpow_one]
  have hExponent : 1+(α-β)*q = -N := by
    dsimp [q]
    field_simp
    ring
  have hPrice : C*L^δ*((1+s+A)/(1+s+d^β))^q*‖v‖ ≤ price := by
    have hCδ : 0 ≤ C*L^δ := by positivity [zero_le_one.trans hC]
    calc
      _ ≤ C*L^δ*(2*d^(α-β))^q*‖v‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hRatio hq) hCδ) (norm_nonneg _)
      _ ≤ C*d*(2*d^(α-β))^q*‖v‖ := by
        gcongr
      _ = price := by
        dsimp only [price]
        rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) (Real.rpow_nonneg hd₀.le _), ← Real.rpow_mul hd₀.le]
        rw [show C*d*(2^q*d^((α-β)*q)) = (C*2^q)*(d^((1 : ℝ))*d^((α-β)*q)) by rw [Real.rpow_one]; ring,
          ← Real.rpow_add hd₀, hExponent]
  obtain ⟨hForward,hBackward⟩ := hTail hL hb ht B hV hSub hA hdβ hv
  exact ⟨hForward.trans hPrice,hBackward.trans hPrice⟩

end QG.Scalar.Dynamics.Radiation
