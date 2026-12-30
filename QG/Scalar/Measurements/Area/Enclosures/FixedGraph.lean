import QG.Scalar.Measurements.Area.Enclosures.Charge
import QG.Scalar.Measurements.Area.Enclosures.White
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingDilation
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureRadialOccupationForm
import QG.Scalar.Fields.Energy.Traces.SignedCorrectionFreeTrace
import QG.Scalar.Geometry.Normalization.PriorGaussianWhiteLaw

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null
open QG.Boson QG.Recognition QG.Spectral QG.Scalar.Integration QG.Scalar.Laboratory QG.Scalar.Laboratory.Enlargement
open QG.Scalar.Geometry.NativeCoherentAnalytic (sectors)
open scoped Topology

namespace QG.Scalar.Measurements.Area.Physical

open private full_displacement BallBounded from QG.Scalar.Laboratory.Paths.PathLoadAdditive
open private configuration_point_zero_iff from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosurePhysicalWhite
open private amplitude_congr from QG.Scalar.Geometry.Flow.Composition

private theorem amplitude_weight_of_support {f : Amp} (hf : Amplitude f)
    {w : Space3 → ℝ} (hw : Measurable w) {C : ℝ}
    (h : ∀ᵐ k ∂volume, |w k| ≤ C ∨ f k = 0) :
    Amplitude (weightAmp w f) := by
  refine ⟨fun i => ((hf.1 i).const_smul C).mono
    (hw.aestronglyMeasurable.smul (hf.1 i).aestronglyMeasurable) ?_, ?_⟩
  · filter_upwards [h] with k hk
    change ‖w k • f k i‖ ≤ ‖C • f k i‖
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases hk with hk | hk
    · exact mul_le_mul_of_nonneg_right (hk.trans (le_abs_self _)) (norm_nonneg _)
    · simp [hk]
  · exact hf.2.mono fun k hk => screen_smul (w k : ℂ) hk

private theorem joint_label_weight {c : Constants} {f : Amp} (hf : Amplitude f)
    (hE : Amplitude (toEnergy c f)) :
    Amplitude (weightAmp (fun k => Real.sqrt (c.hbar * ‖k‖ + 1)) f) := by
  let u (k : Space3) := Real.sqrt (c.hbar * ‖k‖)
  let w (k : Space3) := Real.sqrt (c.hbar * ‖k‖ + 1)
  let r (k : Space3) := w k / (1 + u k)
  have hr : Measurable r := by dsimp [r, w, u]; fun_prop
  have hPos (k : Space3) : 0 < 1 + u k := by dsimp [u]; positivity
  have hW (k : Space3) : |r k| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (hPos k).le),
      div_le_iff₀ (hPos k), one_mul]
    apply (Real.sqrt_le_iff).2
    refine ⟨(hPos k).le, ?_⟩
    have hSq : u k ^ 2 = c.hbar * ‖k‖ := Real.sq_sqrt (by positivity [c.quantum.le])
    nlinarith only [hSq, Real.sqrt_nonneg (c.hbar * ‖k‖)]
  have he : weightAmp w f = weightAmp r (f + toEnergy c f) := by
    funext k
    change w k • f k = r k • (f k + u k • f k)
    have hEq := div_mul_cancel₀ (w k) (hPos k).ne'
    have hSum : f k + u k • f k = (1 + u k) • f k := by rw [add_smul, one_smul]
    rw [hSum, smul_smul, show r k * (1 + u k) = w k from hEq]
  rw [show (fun k => Real.sqrt (c.hbar * ‖k‖ + 1)) = w from rfl, he]
  exact amplitude_weight_of_support (amplitude_add hf hE) hr (ae_of_all _ fun k => Or.inl (hW k))

private theorem displacement_jointHalf {H : Hilbert} (S : Sectors H) {h : ℝ} (hh : 0 < h)
    {f : Amp} (hf : Amplitude f)
    (hw : Amplitude (weightAmp (fun k => Real.sqrt (h * ‖k‖ + 1)) f))
    {v y : H.E} (hy : Graph ((S.jointEnergy h 1).power (1/2)) v y) :
    ∃ z, Graph ((S.jointEnergy h 1).power (1/2)) (S.displacement f v) z := by
  let E := S.jointEnergy h 1
  have hShell (n : ℕ) (k : Shell n) : 0 ≤ (shellEnergy h 1).value n k := by
    change 0 ≤ ∑ i : Fin n, (h * ‖k i‖ + 1)
    apply Finset.sum_nonneg
    intro i _
    exact add_nonneg (mul_nonneg hh.le (norm_nonneg _)) zero_le_one
  obtain ⟨r, hr, _⟩ := shellGraph_of_domination S (shellEnergy h 1) (shellEnergy h 1)
    radMeas (powerMeas (1/2)) zero_le_one (C := 1) (by
      intro n k
      rw [rad, powerSymbol, ← Real.sqrt_eq_rpow, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _), one_mul]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one)) hy
  let ω (k : Space3) := h * ‖k‖ + 1
  have hm : Measurable ω := by dsimp [ω]; fun_prop
  have hp (k : Space3) : 0 ≤ ω k := add_nonneg (mul_nonneg hh.le (norm_nonneg _)) zero_le_one
  have hb : BallBounded ω := by
    intro R
    refine ⟨h * |R| + 1, by positivity, fun k hk => ?_⟩
    rw [abs_of_nonneg (hp k)]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (hk.trans (le_abs_self _)) hh.le) 1
  have hE : (weightedCountShell hm).spectral S = E := rfl
  have hr' : Graph (Spectrum.root ((weightedCountShell hm).spectral S)) v r := hE.symm ▸ hr
  obtain ⟨z, hz, _⟩ := full_displacement S hh hm hp hb hf hw hr'
  have hSum := graphAdd (A := E) radMeas measurable_const (hE ▸ hz)
    (graphConst E (S.displacement f v) (1 : ℂ))
  obtain ⟨z', hz', _⟩ := shellGraph_of_domination S (shellEnergy h 1) (shellEnergy h 1)
    (powerMeas (1/2)) (radMeas.add measurable_const) zero_le_one (C := 1) (by
      intro n k
      rw [powerSymbol, ← Real.sqrt_eq_rpow, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), one_mul]
      simp only [Pi.add_apply, rad, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_of_nonneg (show 0 ≤ Real.sqrt ((shellEnergy h 1).value n k) + 1 by positivity)]
      apply (Real.sqrt_le_iff).2
      refine ⟨by positivity, ?_⟩
      nlinarith only [Real.sq_sqrt (hShell n k), Real.sqrt_nonneg ((shellEnergy h 1).value n k)]) hSum
  exact ⟨z', hz'⟩

theorem enclosureBudget_eq {H : Hilbert} {h R : ℝ} (S : Sectors H) :
    enclosureBudgetSpectrum (S.fock h) R = S.jointEnergy 1 R := by
  cases S
  rfl

theorem jointHalf_change_price {H : Hilbert} (S : Sectors H)
    {h s h' s' C : ℝ} (hC : 1 ≤ C) (hp : h' ≤ C * h) (hq : s' ≤ C * s)
    {v y : H.E} (hy : Graph ((S.jointEnergy h s).power (1/2)) v y) :
    ∃ z, Graph ((S.jointEnergy h' s').power (1/2)) v z ∧ ‖z‖ ≤ Real.sqrt C * ‖y‖ := by
  apply shellGraph_of_domination S (shellEnergy h' s') (shellEnergy h s)
    (powerMeas (1/2)) (powerMeas (1/2)) (Real.sqrt_nonneg C) _ hy
  intro n k
  rw [powerSymbol, powerSymbol, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_mul (zero_le_one.trans hC)]
  apply Real.sqrt_le_sqrt
  dsimp only [shellEnergy]
  rw [mul_add, Finset.mul_sum]
  refine add_le_add (by simpa only [mul_one] using hC) (Finset.sum_le_sum fun j _ => ?_)
  rw [mul_add, ← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right hp (norm_nonneg _)) hq

theorem enclosureBudget_of_unit {H : Hilbert} {h R : ℝ} (S : Sectors H) (hR : 1 ≤ R)
    {v y : H.E} (hy : Graph ((S.jointEnergy 1 1).power (1/2)) v y) :
    ∃ z, Graph ((enclosureBudgetSpectrum (S.fock h) R).power (1/2)) v z ∧
      ‖z‖ ≤ Real.sqrt R * ‖y‖ := by
  rw [enclosureBudget_eq]
  exact jointHalf_change_price S hR (by simpa only [mul_one] using hR) (by rw [mul_one]) hy

open private shift_imaginary_configuration from QG.Scalar.Fields.Energy.Traces.SignedCorrectionFreeTrace
open private dilate_one_eq from QG.Scalar.Geometry.Normalization.PriorGaussianWhiteLaw

private theorem wickWeyl_jointHalf {H : Hilbert} {c : Constants} (a : Shear c)
    (S : Sectors H) (b : WhiteBasis) {f : Amp} (hf : Amplitude f)
    (hEnergy : Amplitude (toEnergy c f)) :
    ∃ y, Graph ((S.jointEnergy c.hbar 1).power (1/2)) (a.W S b f S.vac) y := by
  obtain ⟨d, hForm, hSupport⟩ := exists_support_form_eq a (shift f)
  let g : Amp := ((1/2 : ℝ) : ℂ) • (Complex.I • configuration d)
  have hI : Amplitude (Complex.I • configuration d) := amplitude_smul _ (config_valid d)
  have hg : Amplitude g := amplitude_smul _ hI
  have hShift : shift g = d := by
    rw [show g = ((1/2 : ℝ) : ℂ) • (Complex.I • configuration d) from rfl, shift_smul _ hI,
      shift_imaginary_configuration, smul_smul]
    norm_num
  have hGSupport : ∀ᵐ k ∂volume, shearRadius a < ‖k‖ → g k = 0 := by
    filter_upwards [hSupport] with k hk hgt
    have hd := (configuration_point_zero_iff _ _).mpr (hk hgt)
    simp only [g, Pi.smul_apply, hd, smul_zero]
  have hX : X 2 g := by
    apply amplitude_weight_of_support hg (w := fun k => bracket k ^ 2) (by unfold bracket; fun_prop)
      (C := 1 + shearRadius a ^ 2)
    filter_upwards [hGSupport] with k hk
    by_cases h : shearRadius a < ‖k‖
    · exact Or.inr (hk h)
    · apply Or.inl
      rw [abs_of_nonneg (sq_nonneg _), bracket, Real.sq_sqrt (by positivity)]
      exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) (le_of_not_gt h) 2)
  have hWeighted {w : Space3 → ℝ} (hw : Measurable w) {M : ℝ}
      (hM : ∀ k, ‖k‖ ≤ shearRadius a → |w k| ≤ M) : Amplitude (weightAmp w g) := by
    apply amplitude_weight_of_support hg hw
    filter_upwards [hGSupport] with k hk
    by_cases h : shearRadius a < ‖k‖
    · exact Or.inr (hk h)
    · exact Or.inl (hM k (le_of_not_gt h))
  have hUnit : Amplitude (weightAmp (fun k => Real.sqrt (1 * ‖k‖ + 1)) g) := by
    apply hWeighted (by fun_prop) (M := Real.sqrt (1 * shearRadius a + 1))
    intro k hk
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hCWeighted : Amplitude (weightAmp (fun k => Real.sqrt (c.hbar * ‖k‖ + 1)) g) := by
    apply hWeighted (by fun_prop) (M := Real.sqrt (c.hbar * shearRadius a + 1))
    intro k hk
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (add_le_add (mul_le_mul_of_nonneg_left hk c.quantum.le) le_rfl)
  have hNeg : Amplitude (weightAmp (fun k => Real.sqrt (c.hbar * ‖k‖ + 1)) (-g)) := by
    have hEq : weightAmp (fun k => Real.sqrt (c.hbar * ‖k‖ + 1)) (-g) =
        -(weightAmp (fun k => Real.sqrt (c.hbar * ‖k‖ + 1)) g) := by
      funext k
      simp [weightAmp]
    exact hEq.symm ▸ amplitude_neg hCWeighted
  obtain ⟨C, _, hRate⟩ := areaWick_comoving_column_momentum_rate a S b
    (normAmp (xWeight 2 g)) (by unfold normAmp; positivity)
  obtain ⟨r, hr, _⟩ := hRate (L := 1) le_rfl hg hX le_rfl
  have hDiff : Graph ((S.jointEnergy 1 1).power (1/2))
      (a.W S b g S.vac - S.displacement g S.vac) r := by
    have hScale (v : H.E) : (S.scaling 1).symm v = v := by
      apply (S.scaling 1).injective
      rw [LinearIsometryEquiv.apply_symm_apply, S.scaling_one]
    simpa only [areaComovingWeylDefect, hScale, dilate_one_eq] using hr
  obtain ⟨z, hz⟩ := displacement_jointHalf S zero_lt_one hg hUnit
    (areaWick_jointVacuum S 1 1 (1/2))
  have hG : Graph ((S.jointEnergy 1 1).power (1/2)) (a.W S b g S.vac) (r+z) := by
    simpa only [sub_add_cancel] using
      (graphMem.mpr (((S.jointEnergy 1 1).power (1/2)).graph.add_mem
        (graphMem.mp hDiff) (graphMem.mp hz)))
  let M := max 1 c.hbar
  have hM : 1 ≤ M := le_max_left _ _
  obtain ⟨z', hz', _⟩ := jointHalf_change_price S hM
    (by simpa only [mul_one] using le_max_right 1 c.hbar)
    (by simpa only [mul_one] using hM) hG
  obtain ⟨y, hy⟩ := displacement_jointHalf S c.quantum (amplitude_neg hg) hNeg hz'
  have hTwist : S.displacement (-g) (a.W S b g S.vac) = a.twist S b (shift f) S.vac := by
    rw [a.W_apply]
    unfold Shear.twist
    rw [hShift, hForm]
    simpa only [neg_neg] using S.displacement_inv (amplitude_neg hg)
      ((a.form d).action S b (-1 / c.hbar) S.vac)
  rw [hTwist] at hy
  rw [a.W_apply]
  exact displacement_jointHalf S c.quantum hf (joint_label_weight hf hEnergy) hy

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {H : Harmonics} {I : Band}

private theorem dilate_energy_amp {L : ℝ} (hL : 0 < L)
    {f : Amp} (h : Amplitude (toEnergy c f)) : Amplitude (toEnergy c (dilate L f)) := by
  have he : toEnergy c (dilate L f) = (Real.sqrt L)⁻¹ • dilate L (toEnergy c f) := by
    funext k i
    have hK : ‖L • k‖ = L * ‖k‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hL]
    have hR : Real.sqrt (c.hbar * ‖L • k‖) = Real.sqrt L * Real.sqrt (c.hbar * ‖k‖) := by
      rw [hK, mul_left_comm, Real.sqrt_mul hL.le]
    simp only [toEnergy, weightedAmp, dilate, Pi.smul_apply, Complex.real_smul, hR,
      Complex.ofReal_inv, Complex.ofReal_mul]
    have hL' : (Real.sqrt L : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hL).ne'
    field_simp
  have hSmul (r : ℝ) (g : Amp) : r • g = (r : ℂ) • g := by
    funext k i
    simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [he, hSmul]
  exact amplitude_smul _ (dilate_valid hL h)

private theorem scaling_jointHalf (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {L R : ℝ} (hL : 0 < L) {v y : x.H.E}
    (hy : Graph ((S.jointEnergy L R).power (1/2)) v y) :
    Graph ((S.jointEnergy 1 R).power (1/2)) ((S.scaling L).symm v) ((S.scaling L).symm y) := by
  let p := powerMeas (1/2)
  have hWave (n : ℕ) (u : x.H.E) := QG.Scalar.Binding.PressureFillingDilation.dilation_wave x hL n u
  simp only [QG.Scalar.Binding.PressureFillingDilation.momentumDilation, hF] at hWave
  apply ((shellEnergy 1 R).spectral_graph S p _ _).mpr
  intro n
  have h := ((shellEnergy L R).spectral_graph S p _ _).mp hy n
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure (Shell n))
    (inv_ne_zero hL.ne')).ae h, hWave n v, hWave n y] with k hk hv hky
  have he : (shellEnergy L R).value n (L⁻¹ • k) = (shellEnergy 1 R).value n k := by
    change (∑ j : Fin n, (L * ‖(L⁻¹ • k) j‖ + R)) = ∑ j : Fin n, (1 * ‖k j‖ + R)
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL),
      ← mul_assoc, mul_inv_cancel₀ hL.ne']
  funext i
  have hyv : S.wave n ((S.scaling L).symm y) k i =
      (↑(L⁻¹ ^ (3 / 2 : ℝ)) : ℂ)^n • S.wave n y (L⁻¹ • k) i := hky i
  have hvv : S.wave n ((S.scaling L).symm v) k i =
      (↑(L⁻¹ ^ (3 / 2 : ℝ)) : ℂ)^n • S.wave n v (L⁻¹ • k) i := hv i
  rw [hyv, Pi.smul_apply, hvv, hk, Pi.smul_apply, he, smul_comm]

/-- Every smooth profile has the actual occupied column in the enlarged
half-graph at every fixed positive dilation. Only its finite amplitude and
first one-particle energy are needed. -/
theorem column_enlargedHalf (w : Field x) (B : FlatInverse e H I)
    {L R : ℝ} {Y : Profile} (hL : 0 < L) (hR : 1 ≤ R) (hY : smoothList Y I.range)
    {factors : Factors x} (hAssigned : Assigned x factors)
    (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hBoundary : x.θ.boundary = a.boundary S b) :
    ∃ y, Graph ((enclosureBudgetSpectrum x.F R).power (1/2)) (column w B L Y) y := by
  have hF := fock_eq a S b hBoundary
  have hf : Amplitude (B.test Y) := (B.finite Y hY).1
  have hE : Amplitude (toEnergy c (B.test Y)) := (B.finite Y hY).2
  obtain ⟨y, hy⟩ := wickWeyl_jointHalf a S b (dilate_valid hL hf) (dilate_energy_amp hL hE)
  let C := max (L / c.hbar) R
  have hC : 1 ≤ C := hR.trans (le_max_right _ _)
  have hL' : L ≤ C * c.hbar := (div_le_iff₀ c.quantum).mp (le_max_left _ _)
  have hR' : R ≤ C * 1 := by rw [mul_one]; exact le_max_right _ _
  obtain ⟨z, hz, _⟩ := jointHalf_change_price S hC hL' hR' hy
  rw [column_eq w B hL hY hAssigned a S b hBoundary, hF, enclosureBudget_eq]
  exact ⟨(S.scaling L).symm z, scaling_jointHalf S hF hL hz⟩

/-- At the cutoff that encloses the Wick multiplier, the squared graph
price of the physical defect decays as (1 + log L)^5 divided by L. -/
theorem column_enlargedDefect (w : Field x) (B : FlatInverse e H I)
    {Y : Profile} (hY : B.Admitted Y) {factors : Factors x} (hAssigned : Assigned x factors)
    (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hBoundary : x.θ.boundary = a.boundary S b) :
    ∃ C > (0 : ℝ), ∀ L ≥ 1, let R := max 1 (L * shearRadius a)
      ∃ y, Graph ((enclosureBudgetSpectrum x.F R).power (1/2))
          (column w B L Y - x.F.D (B.test Y) x.F.o) y ∧
        ‖y‖ ^ 2 ≤ C * (1 + Real.log L)^5 / L := by
  have hF := fock_eq a S b hBoundary
  obtain ⟨D, hD, hDef⟩ := column_defect_jointHalf w B hY hAssigned a S b hBoundary
  let K := max 1 (shearRadius a)
  have hK : 1 ≤ K := le_max_left _ _
  refine ⟨K * D^2, by positivity, ?_⟩
  intro L hL R
  have hLpos := zero_lt_one.trans_le hL
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR : R ≤ K * L := by
    apply max_le
    · exact hL.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hK hLpos.le)
    · rw [mul_comm L]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hLpos.le
  obtain ⟨v, hv, hNv⟩ := hDef L hL
  obtain ⟨y, hy, hNy⟩ := enclosureBudget_of_unit (h := c.hbar) S hR1 hv
  refine ⟨y, ?_, ?_⟩
  · rw [hF]
    exact hy
  · have hLog : 0 ≤ (1 + Real.log L)^5 := by positivity [Real.log_nonneg hL]
    have hY : ‖y‖ ^ 2 ≤ R * (D * (Real.sqrt ((1 + Real.log L)^5) / L)) ^ 2 := by
      have hP := pow_le_pow_left₀ (norm_nonneg y)
        (hNy.trans (mul_le_mul_of_nonneg_left hNv (Real.sqrt_nonneg _))) 2
      rwa [mul_pow, Real.sq_sqrt (zero_le_one.trans hR1)] at hP
    calc
      ‖y‖ ^ 2 ≤ R * (D * (Real.sqrt ((1 + Real.log L)^5) / L)) ^ 2 := hY
      _ ≤ K * L * (D * (Real.sqrt ((1 + Real.log L)^5) / L)) ^ 2 :=
        mul_le_mul_of_nonneg_right hR (sq_nonneg _)
      _ = K * D^2 * (1 + Real.log L)^5 / L := by
        rw [mul_pow, div_pow, Real.sq_sqrt hLog]
        field_simp

end QG.Scalar.Measurements.Area.Physical
