import QG.Scalar.Fields.Returns.Closing.RareReturnWickStone
import QG.Scalar.Fields.Returns.Closing.RareReturnKickPower
import QG.Scalar.Fields.Returns.Laws.RareSingle
import QG.Scalar.Fields.Returns.Closing.RareReturnFilteredColumn

/-! The exact one-particle term and quadratic Wick term of a physical Stone column. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace NNReal

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral Removal
open private config_total from QG.Boson.Removal.Extension
open private fieldMap_preserves_vacuum from QG.Scalar.Fields.Returns.Closing.RareReturnKickPower

private theorem single_coherent_pair {H : Hilbert} (S : Sectors H) {f g : Amp}
    (hg : Amplitude g) {v : H.E} (hv : S.wave 1 v =ᵐ[volume] rareSingleSector f)
    (hZero : ∀ n, n ≠ 1 → S.wave n v =ᵐ[volume] 0) :
    ⟪S.expVec g, v⟫_ℂ = pairAmp g f := by
  have hsum := S.inner (S.expVec g) v
  have h1 := sectorInner_congr (S.exponential hg 1) hv
  rw [rareSingleSector_exponential, exponential_inner] at h1
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at h1
  have hother (n : ℕ) (hn : n ≠ 1) : sectorInner (S.wave n (S.expVec g)) (S.wave n v) = 0 := by
    rw [sectorInner_congr EventuallyEq.rfl (hZero n hn)]
    simp [sectorInner]
  have h' := hasSum_single (f := fun n => sectorInner (S.wave n (S.expVec g)) (S.wave n v)) 1 hother
  rw [h1] at h'
  exact hsum.unique h'

private theorem real_power_coeff_zero {a : ℕ → ℝ}
    (h : ∀ t : ℝ, HasSum (fun n => a n * t^n) 0) (n : ℕ) : a n = 0 := by
  let p := FormalMultilinearSeries.ofScalars ℝ a
  have hs : Summable a := by simpa using (h 1).summable
  have hr : 1 ≤ p.radius := by
    have hnorm : Summable (fun j => ‖p j‖ * ((1 : ℝ≥0) : ℝ)^j) := by
      simpa only [p, FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one, one_pow, mul_one]
        using hs.norm
    exact mod_cast p.le_radius_of_summable hnorm
  have hp : HasFPowerSeriesAt 0 p 0 := by
    refine ⟨1, hr, by norm_num, ?_⟩
    intro t _
    simpa only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, Pi.zero_apply]
      using h t
  simpa only [p, FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one]
    using hp.apply_eq_zero n 1

private theorem complex_coeff_real_power_zero {a : ℕ → ℂ}
    (h : ∀ t : ℝ, HasSum (fun n => a n * (t : ℂ)^n) 0) (n : ℕ) : a n = 0 := by
  apply Complex.ext
  · apply real_power_coeff_zero (a := fun j => (a j).re) _ n
    intro t
    simpa only [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_re, mul_zero, sub_zero] using
      Complex.hasSum_re (h t)
  · apply real_power_coeff_zero (a := fun j => (a j).im) _ n
    intro t
    simpa only [← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_im, mul_zero, zero_add] using
      Complex.hasSum_im (h t)

private theorem coeff_of_quadratic_pair {H : Hilbert} (S : Sectors H) {q : H.E} {u : realFrameSpace}
    {d : ℂ} (hq : ∀ t : ℝ, ⟪S.expVec (configuration (t • u)), q⟫_ℂ = (t : ℂ)^2 * d) :
    ∀ n : ℕ, n ≠ 2 → sectorInner (S.wave n (S.expVec (configuration u))) (S.wave n q) = 0 := by
  let a (n : ℕ) := sectorInner (S.wave n (S.expVec (configuration u))) (S.wave n q)
  let e (n : ℕ) := if n = 2 then d else 0
  have ha (t : ℝ) : HasSum (fun n => a n * (t : ℂ)^n) ((t : ℂ)^2 * d) := by
    rw [← hq t]
    apply (S.inner _ _).congr_fun
    intro n
    have hv (u₀ : realFrameSpace) := S.exponential (config_valid u₀) n
    have hCfg := S.expVec_congr (config_valid (t • u))
      (amplitude_smul (t : ℂ) (config_valid u)) (config_smul t u)
    rw [hCfg, sectorInner_congr (S.exponential (amplitude_smul (t : ℂ) (config_valid u)) n)
      EventuallyEq.rfl, exponential_scale, sector_smul_left, map_pow, Complex.conj_ofReal]
    rw [show a n = sectorInner (exponentialSector (configuration u) n) (S.wave n q) from
      sectorInner_congr (hv u) EventuallyEq.rfl, mul_comm]
  have he (t : ℝ) : HasSum (fun n => e n * (t : ℂ)^n) ((t : ℂ)^2 * d) := by
    have hh (n : ℕ) (hn : n ≠ 2) : e n * (t : ℂ)^n = 0 := by
      simp [e, hn]
    simpa only [e, ite_true, mul_comm d] using hasSum_single _ hh
  have h (t : ℝ) : HasSum (fun n => (a n - e n) * (t : ℂ)^n) 0 := by
    simpa only [sub_mul, sub_self] using (ha t).sub (he t)
  intro n hn
  simpa only [e, ite_eq_right hn, sub_zero] using complex_coeff_real_power_zero h n

private theorem quadratic_vacuum_graph_two {H : Hilbert} (S : Sectors H) (B : WhiteBasis)
    (Q : WickForm) (hL : Q.L = 0) (hr : Q.r = 0) :
    ∃ q, Graph (Q.stoneSpectrum S B).operator S.vac q ∧
      (∀ u : realFrameSpace, ⟪S.expVec (configuration u), q⟫_ℂ = -(Q.B u u : ℂ)) ∧
      ∀ n, n ≠ 2 → S.wave n q =ᵐ[volume] 0 := by
  obtain ⟨q, hq, hCoeff⟩ := Q.coherent_graph S B 0
  have hVac : S.expVec (configuration 0) = S.vac :=
    S.expVec_congr (config_valid 0) zero_amplitude config_zero
  rw [hVac] at hq
  have hPair (u : realFrameSpace) : pairAmp (configuration u) (configuration 0) = 0 := by
    rw [realFrame_pair_congr EventuallyEq.rfl config_zero]
    simp [pairAmp]
  have hQuadratic (u : realFrameSpace) :
      ⟪S.expVec (configuration u), q⟫_ℂ = -(Q.B u u : ℂ) := by
    rw [hCoeff, hPair, Complex.exp_zero, mul_one, hr, hL]
    simp only [zero_sub, map_neg, neg_apply, neg_neg, zero_apply, neg_zero, Complex.ofReal_zero,
      mul_zero, sub_zero]
  refine ⟨q, hq, hQuadratic, ?_⟩
  intro n hn
  obtain ⟨v, hv, hv₀⟩ := single_sector S (S.valid n q)
  have hvZero : v = 0 := by
    apply eqByTotal (config_total S)
    intro u
    rw [inner_zero_right]
    have hScale (t : ℝ) : ⟪S.expVec (configuration (t • u)), q⟫_ℂ =
        (t : ℂ)^2 * (-(Q.B u u : ℂ)) := by
      rw [hQuadratic]
      simp only [map_smul, smul_apply, smul_eq_mul, Complex.ofReal_mul]
      ring
    have hCoefficient := coeff_of_quadratic_pair S hScale n hn
    have hsum := S.inner (S.expVec (configuration u)) v
    have hother (m : ℕ) (hm : m ≠ n) :
        sectorInner (S.wave m (S.expVec (configuration u))) (S.wave m v) = 0 := by
      rw [sectorInner_congr EventuallyEq.rfl (hv₀ m hm)]
      simp [sectorInner]
    have hs := hasSum_single _ hother
    rw [sectorInner_congr EventuallyEq.rfl hv, hCoefficient] at hs
    exact hsum.unique hs
  exact hv.symm.trans (hvZero ▸ wave_zero S n)

/-- Before the assigned change of coordinates, the physical vacuum column
is the single occupation of the incident amplitude plus the exact centered
quadratic Stone column. The physical field map applies to the whole sum. -/
theorem rareReturn_opening_stone_column {c : Constants} {x : Realized c}
    {factors : Factors x} (hAssigned : Assigned x factors) (w : Field x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) {g : Amp} (hg : Amplitude g) :
    let Q := (A.form (shift g)).quadraticPart
    ∃ a q : x.H.E, S.wave 1 a =ᵐ[volume] rareSingleSector g ∧
      (∀ n, n ≠ 1 → S.wave n a =ᵐ[volume] 0) ∧
      Graph (Q.stoneSpectrum S B).operator S.vac q ∧
      (∀ n, n ≠ 2 → S.wave n q =ᵐ[volume] 0) ∧ Graph (w.Φ g).operator x.o
        (x.J ((-Complex.I) • a + ((-1 / c.hbar : ℝ) : ℂ) • q)) := by
  let Q := (A.form (shift g)).quadraticPart
  obtain ⟨a, ha, ha₀⟩ := exists_rareSingleVector S hg
  obtain ⟨q, hq, hCoeff, hq₀⟩ := quadratic_vacuum_graph_two S B Q rfl rfl
  have hCfg : S.expVec (configuration 0) = S.vac :=
    S.expVec_congr (config_valid 0) zero_amplitude config_zero
  obtain ⟨y, hy, hSymbol⟩ := fieldAt_graph x A S B hx w hg 0
  have ho : x.o = S.vac := by
    change x.C.D.S.vacuum = S.vac
    rw [x.Q.vacuum, hx]
    rfl
  have hVac : x.J S.vac = x.o := ho ▸ fieldMap_preserves_vacuum hAssigned
  rw [hCfg, hVac] at hy
  refine ⟨a, q, ha, ha₀, hq, hq₀, ?_⟩
  let z := x.J.symm y
  have hEq : z = (-Complex.I) • a + ((-1 / c.hbar : ℝ) : ℂ) • q := by
    apply eqByTotal (config_total S)
    intro u
    have hOverlap : pairAmp (configuration u) (configuration 0) = 0 := by
      rw [realFrame_pair_congr EventuallyEq.rfl config_zero]
      simp [pairAmp]
    have hPair : pairAmp g (configuration 0) = 0 := by
      rw [realFrame_pair_congr EventuallyEq.rfl config_zero]
      simp [pairAmp]
    have hz : ⟪S.expVec (configuration u), z⟫_ℂ = ⟪x.J (S.expVec (configuration u)), y⟫_ℂ := by
      rw [← x.J.inner_map_map, show x.J z = y from x.J.apply_symm_apply y]
    rw [hz, hSymbol, inner_add_right, inner_smul_right, inner_smul_right,
      single_coherent_pair S (config_valid u) ha ha₀, hCoeff,
      hOverlap, Complex.exp_zero, Shear.symbol, hPair]
    simp only [Q, WickForm.quadraticPart, sub_zero, zero_sub, mul_one, map_neg, neg_apply, neg_neg,
      A.form_B, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    ring
  have hY := congrArg x.J hEq
  rw [show x.J z = y from x.J.apply_symm_apply y] at hY
  exact hY ▸ hy

/-- The derivative of the signed registered closing exit is the two
transported opening columns, each written in its actual cut single and
quadratic Wick occupations before applying the full output identification. -/
theorem rareReturn_exitDerivative_opening_columns {c : Constants} {x : Realized c}
    {factors : Factors x} (hAssigned : Assigned x factors) (w : Field x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (z : Label) (hz : Annular (amplitude c.hbar z))
    (T : ℝ) {L : ℝ} (hL : 0 < L) :
    let g₁ := L • dilate L (amplitude c.hbar z)
    let g₂ := L • dilate L (-freeFlight T (amplitude c.hbar z))
    let Q₁ := (A.form (shift g₁)).quadraticPart
    let Q₂ := (A.form (shift g₂)).quadraticPart
    let τ := ((-1 / c.hbar : ℝ) : ℂ) * Complex.I
    let V := (x.J.trans x.energyMap).trans (x.F.scaling L).symm
    ∃ a₁ a₂ q₁ q₂ : x.H.E,
      S.wave 1 a₁ =ᵐ[volume] rareSingleSector g₁ ∧ (∀ n, n ≠ 1 → S.wave n a₁ =ᵐ[volume] 0) ∧
      S.wave 1 a₂ =ᵐ[volume] rareSingleSector g₂ ∧ (∀ n, n ≠ 1 → S.wave n a₂ =ᵐ[volume] 0) ∧
      Graph (Q₁.stoneSpectrum S B).operator S.vac q₁ ∧ (∀ n, n ≠ 2 → S.wave n q₁ =ᵐ[volume] 0) ∧
      Graph (Q₂.stoneSpectrum S B).operator S.vac q₂ ∧ (∀ n, n ≠ 2 → S.wave n q₂ =ᵐ[volume] 0) ∧
      rareReturn_exitDerivative w (closingPulse c T z hz) L =
        x.F.free T (V (a₁ + τ • q₁)) + V (a₂ + τ • q₂) := by
  intro g₁ g₂ Q₁ Q₂ τ V
  have h₁ : Amplitude g₁ := line_valid (dilate_valid hL hz.1) _
  have h₂ : Amplitude g₂ := line_valid (dilate_valid hL (amplitude_neg (freeFlight_valid T hz.1))) _
  obtain ⟨a₁, q₁, ha₁, ha₁₀, hq₁, hq₁₀, hv₁⟩ :=
    rareReturn_opening_stone_column hAssigned w A S B hx h₁
  obtain ⟨a₂, q₂, ha₂, ha₂₀, hq₂, hq₂₀, hv₂⟩ :=
    rareReturn_opening_stone_column hAssigned w A S B hx h₂
  refine ⟨a₁, a₂, q₁, q₂, ha₁, ha₁₀, ha₂, ha₂₀, hq₁, hq₁₀, hq₂, hq₂₀, ?_⟩
  have hF : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  have h := (rareReturn_twoKick_derivative w S hF z hz T hL hv₁ hv₂).deriv
  have he (a q : x.H.E) :
      Complex.I • (x.J ((-Complex.I) • a + ((-1 / c.hbar : ℝ) : ℂ) • q)) =
        x.J (a + τ • q) := by
    rw [← map_smul, smul_add, smul_smul, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    rw [show Complex.I * ((-1 / c.hbar : ℝ) : ℂ) = τ by exact mul_comm _ _]
  simpa only [rareReturn_exitDerivative, he, V, LinearIsometryEquiv.trans_apply] using h

end QG.Scalar.Fields
