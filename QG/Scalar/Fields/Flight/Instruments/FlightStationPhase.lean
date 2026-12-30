import QG.Scalar.Measurements.Stations.Readout.StationFaceCompression

noncomputable section

open Filter
open scoped Topology InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Canonical.Null Boson Recognition QG.Scalar.Laboratory
open QG.Scalar.Measurements.Stations (StationFlightLimit)

set_option autoImplicit false

/-- A positive vacuum overlap fixes the phase of every subsequential strong
limit and yields convergence uniformly over the date set. -/
theorem flight_station_of_subseq {c : Constants} {x : Realized c} (w : Field x)
    {S : Sectors x.H} (hF : x.F = S.fock c.hbar) (T : History → Tangent)
    (z : Label) (K : Set ℝ)
    (h : ∀ g : Amp, Amplitude g →
      ∀ L t : ℕ → ℝ, Tendsto L atTop atTop → (∀ n, 0 < L n) → (∀ n, t n ∈ K) →
        ∃ (σ : ℕ → ℕ) (p : ℕ → ℂ), StrictMono σ ∧ (∀ n, ‖p n‖ = 1) ∧
          ∀ v, Tendsto (fun n => (p n • (faceFlight w z (L (σ n)) (t (σ n))).pull
            (unitaryOp (w.W (dilate (L (σ n)) ((T [(z,t (σ n))]).direct g))))) v)
            atTop (𝓝 (S.displacement g v))) :
    StationFlightLimit w T z K := by
  classical
  intro g hg
  let U (a : ℝ × ℝ) : Op x.H := (faceFlight w z a.1 a.2).pull
    (unitaryOp (w.W (dilate a.1 ((T [(z,a.2)]).direct g))))
  let overlap (a : ℝ × ℝ) : ℂ := ⟪S.expVec 0, U a (S.expVec 0)⟫_ℂ
  let phase (a : ℝ × ℝ) : ℂ :=
    if overlap a = 0 then 1 else (‖overlap a‖ : ℂ) / overlap a
  refine ⟨phase, ?_, ?_⟩
  · intro a
    by_cases ha : overlap a = 0
    · simp [phase, ha]
    · dsimp only [phase]
      rw [ite_eq_right ha, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr ha)]
  · intro v
    have hD : x.F.D g v = S.displacement g v := by
      rw [hF]
      rfl
    rw [hD]
    change Tendsto (fun a => phase a • U a v)
      ((atTop : Filter ℝ) ×ˢ 𝓟 K) (𝓝 (S.displacement g v))
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    apply eventually_prod_principal_iff.mpr
    by_contra hUniform
    have hBad (n : ℕ) : ∃ L : ℝ, (n : ℝ) + 1 ≤ L ∧ ∃ t ∈ K,
        ¬ dist (phase (L,t) • U (L,t) v) (S.displacement g v) < ε := by
      obtain ⟨L, hL, hFail⟩ := frequently_atTop.mp (not_eventually.mp hUniform) ((n : ℝ) + 1)
      obtain ⟨t, htFail⟩ := not_forall.mp hFail
      obtain ⟨ht, hdist⟩ := not_imp.mp htFail
      exact ⟨L, hL, t, ht, hdist⟩
    choose L hLarge t ht hFail using hBad
    have hL : Tendsto L atTop atTop :=
      tendsto_atTop_mono (fun n => (le_add_of_nonneg_right zero_le_one).trans (hLarge n))
        tendsto_natCast_atTop_atTop
    have hPos (n : ℕ) : 0 < L n :=
      (show 0 < (n : ℝ) + 1 by positivity).trans_le (hLarge n)
    obtain ⟨σ, p, _, hp, hSubseq⟩ := h g hg L t hL hPos ht
    let q (n : ℕ) : ℝ × ℝ := (L (σ n), t (σ n))
    change ∀ u : x.H.E, Tendsto (fun n => p n • U (q n) u)
      atTop (𝓝 (S.displacement g u)) at hSubseq
    let R : ℝ := Real.exp (-(normAmp g)^2 / 2)
    have hR : 0 < R := Real.exp_pos _
    have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    have hVac : ⟪S.expVec 0, S.displacement g (S.expVec 0)⟫_ℂ = (R : ℂ) := by
      rw [S.displacement_expect hg, pair_norm_sq hg]
      simp only [R, Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_neg,
        Complex.ofReal_pow, Complex.ofReal_ofNat]
    let b (n : ℕ) : ℂ := p n * overlap (q n)
    have hb : Tendsto b atTop (𝓝 (R : ℂ)) := by
      simpa only [b, overlap, inner_smul_right, hVac] using
        (tendsto_const_nhds (x := S.expVec 0)).inner (𝕜 := ℂ) (hSubseq (S.expVec 0))
    have hbNorm : Tendsto (fun n => (‖b n‖ : ℂ)) atTop (𝓝 (R : ℂ)) := by
      have hNorm := (Complex.continuous_ofReal.tendsto _).comp hb.norm
      change Tendsto (fun n => (‖b n‖ : ℂ)) atTop (𝓝 (‖(R : ℂ)‖ : ℂ)) at hNorm
      simpa only [Complex.norm_real, Real.norm_of_nonneg hR.le] using hNorm
    have hRatio : Tendsto (fun n => (‖b n‖ : ℂ) / b n) atTop (𝓝 1) := by
      have hDiv := hbNorm.div hb hRne
      change Tendsto (fun n => (‖b n‖ : ℂ) / b n) atTop (𝓝 ((R : ℂ) / R)) at hDiv
      simpa only [div_self hRne] using hDiv
    have hCorrection : Tendsto (fun n => phase (q n) / p n) atTop (𝓝 1) := by
      apply hRatio.congr'
      filter_upwards [hb.eventually_ne hRne] with n hn
      have ha : overlap (q n) ≠ 0 := by
        intro hz
        exact hn (by simp [b, hz])
      have hNorm : ‖b n‖ = ‖overlap (q n)‖ := by
        simp only [b, norm_mul, hp n, one_mul]
      simp only [hNorm, phase, ite_eq_right ha, div_div, b, mul_comm (overlap (q n)) (p n)]
    have hCanon : Tendsto (fun n => phase (q n) • U (q n) v)
        atTop (𝓝 (S.displacement g v)) := by
      have hpne (n : ℕ) : p n ≠ 0 := by
        intro hz
        simpa [hz] using hp n
      simpa only [one_smul, smul_smul, div_mul_cancel₀ _ (hpne _)] using
        hCorrection.smul (hSubseq v)
    obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp hCanon ε hε).exists
    exact hFail (σ n) hn

end QG.Scalar.Fields
