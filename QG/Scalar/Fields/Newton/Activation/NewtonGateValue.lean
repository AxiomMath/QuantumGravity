import QG.Scalar.Fields.Newton.Profiles.NewtonAdditiveWave
import QG.Scalar.Fields.Newton.Readings.NewtonReadings
import QG.Scalar.Fields.Newton.Readings.NewtonWaveSum

/-! The scalar term of a joint laboratory multiplier on a displaced column. -/

noncomputable section

open MeasureTheory Filter

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition

set_option autoImplicit false

variable {c : Constants} {H : Hilbert} {ι : Type} [Fintype ι]

private theorem reading_wave_price (S : Sectors H)
    (p : ι → ℝ) (g : (ι → ℝ) → ℝ) (t : ∀ n, Shell n → ι → ℝ)
    (Y : Op H) {K B : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B)
    (u : H.E) (y : ι → H.E) (hy : ∀ i, ‖y i‖ ≤ B)
    (hY : ∀ n, ∀ᵐ k ∂volume, S.wave n (Y u) k = (g (t n k) : ℂ) • S.wave n u k)
    (hDev : ∀ i n, ∀ᵐ k ∂volume,
      S.wave n (y i) k = ((t n k i - p i : ℝ) : ℂ) • S.wave n u k)
    (hLip : ∀ n (k : Shell n), |g (t n k) - g p| ≤ K * ‖t n k - p‖) :
    ‖Y u - g p • u‖ ≤ K * (Fintype.card ι : ℝ) * B := by
  apply newton_wave_sum S hK hB hy
  intro n
  have hSub : S.wave n (Y u - g p • u) =ᵐ[volume] S.wave n (Y u) - (g p : ℂ) • S.wave n u := by
    simpa only [sub_eq_add_neg, neg_smul, Complex.coe_smul] using
      (S.wave_add n (Y u) ((-(g p : ℂ)) • u)).trans
        (EventuallyEq.rfl.add (S.wave_smul n (-(g p : ℂ)) u))
  filter_upwards [hSub, hY n, ae_all_iff.2 (fun i => hDev i n)] with k hsub hgate hdev
  intro σ
  rw [hsub, Pi.sub_apply, hgate, Pi.smul_apply, ← sub_smul, ← Complex.ofReal_sub,
    Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hPi : ‖t n k - p‖ ≤ ∑ i, |t n k i - p i| := by
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2 fun i => ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun j => |t n k j - p j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
  refine (mul_le_mul_of_nonneg_right
    ((hLip n k).trans (mul_le_mul_of_nonneg_left hPi hK)) (norm_nonneg _)).trans_eq ?_
  rw [mul_assoc, Finset.sum_mul]
  exact congrArg (K * ·) (Finset.sum_congr rfl fun i _ => by
    rw [hdev i, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs])

set_option maxHeartbeats 1000000 in
/-- The same free order-one graph controls the joint multiplier at all
dyads and for every allowed list of one-leg weights. Only the slope from
the centre to the actual measured points enters the price. -/
theorem newton_gate_value (c : Constants) (S : Sectors H) :
    ∃ C ≥ (0:ℝ), ∀ {κ r : ℝ}, 0 < κ → 0 < r → ∀ w : ι → Space3 → ℝ,
      (∀ i, Measurable (w i)) → (∀ i k, |w i k| ≤ κ * (c.hbar * ‖k‖)) →
      ∀ {L : ℝ}, 1 ≤ L → ∀ {f : Amp}, Amplitude f →
      (∀ l, Amplitude (weightAmp (labelWeight l) f)) →
      ∀ {v z : H.E}, Graph ((S.fock c.hbar).energy.power 1) v z →
      let p := fun i => newtonReading f L r (w i)
      let u := S.scaling L (S.displacement (L • f) v)
      ∀ (Y : Op H) (g : (ι → ℝ) → ℝ) {K : ℝ}, 0 ≤ K →
        (∀ n, ∀ᵐ k ∂volume, S.wave n (Y u) k = (g (newtonReadings r w k) : ℂ) • S.wave n u k) →
        (∀ n (k : Shell n), |g (newtonReadings r w k) - g p| ≤ K * ‖newtonReadings r w k - p‖) →
        ‖Y u - g p • u‖ ≤ K * (Fintype.card ι : ℝ) *
          (κ * (1 + C * normAmp (weightAmp (labelWeight 2) f)) / r * ‖z‖) := by
  obtain ⟨C,hC,hAdd⟩ := newton_additive_wave (c := c) S
  refine ⟨C,hC,?_⟩
  intro κ r hκ hr w hw hW L hL f hf hfW v z hz p u Y g K hK hY hLip
  have hL₀ := zero_lt_one.trans_le hL
  have hPull := fun i => newton_pulled_weight (c := c) hL₀ hr (hw i) (hW i)
  choose y hy hyWave using fun i =>
    hAdd (mul_pos (div_pos hL₀ hr) hκ) (hPull i).1 (hPull i).2.1 hL hf hfW hz
  have hN : 0 ≤ normAmp (weightAmp (labelWeight 2) f) := Real.sqrt_nonneg _
  refine reading_wave_price S p g (fun _ k => newtonReadings r w k) Y hK
    (by positivity) u y (fun i => (hy i).trans_eq ?_) hY ?_ hLip
  · field_simp
  · intro i n
    filter_upwards [hyWave i n] with k hk
    rw [hk, (hPull i).2.2 k]
    rfl

end QG.Scalar.Fields
