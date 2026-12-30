import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockNumberTransport
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockFirstKickTail
import QG.Scalar.Fields.Returns.Gap.RareReturnScheduledClosingBoundary

/-! Inverse occupation decay on the full first kick, before the colours. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition QG.Spectral
open private scaled_annular_label from QG.Scalar.Fields.Returns.Gap.RareReturnReachedIncidentStrengthPrice
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private closing_nonlinear_vac_graph from QG.Scalar.Fields.Returns.Closing.RareReturnClosingNonlinearQuadratic
open private shift_support from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
open private freePrice_add freePrice_nat from QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrices
open private radialSubpower_const radialSubpower_mul from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private closing_weighted_amplitude from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonAnnular
open private closing_scaled_multiplier from QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockCenteredEnergy
open private markedEnergyOccupation_cut_support marked_number_scalar from
  QG.Scalar.Fields.Operators.MarkedNumberSaving

variable {H : Hilbert} {c : Constants}

private theorem closing_mean_lower {h δ M : ℝ} (hh : 0 ≤ h) (hM : 0 ≤ M)
    {f : Amp} (hf : Amplitude f)
    (hBand : ∀ᵐ k ∂volume, ¬(δ ≤ ‖k‖ ∧ ‖k‖ ≤ M) → f k = 0) :
    h*δ*(normAmp f)^2 ≤ (pairAmp f (weightAmp (fun k => h*‖k‖) f)).re := by
  let ω (k : Space3) := h*‖k‖
  have hω : Amplitude (weightAmp ω f) := (closing_weighted_amplitude hf
    (measurable_const.mul continuous_norm.measurable) (mul_nonneg hh hM)
    (hBand.mono fun k hk hnz => by
      change |ω k| ≤ h*M
      rw [show |ω k| = h*‖k‖ from abs_of_nonneg (by dsimp [ω]; positivity)]
      exact mul_le_mul_of_nonneg_left (by by_contra h; exact hnz (hk h) : δ ≤ ‖k‖ ∧ ‖k‖ ≤ M).2 hh)).1
  have hRe (g : Amp) (hg : Amplitude g) :
      (pairAmp f g).re = ∫ k, (∑ i : Component, conj (f k i)*g k i).re := by
    exact (integral_re (amplitude_integrable hf hg)).symm
  have hEq (k : Space3) (w : ℝ) :
      (∑ i : Component, conj (f k i)*((w : ℂ)*f k i)).re =
        w * ∑ i : Component, ‖f k i‖^2 := by
    rw [Finset.mul_sum]
    change Complex.reLm (∑ i : Component, conj (f k i)*((w : ℂ)*f k i)) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    rfl
  have hSelf (k : Space3) :
      (∑ i : Component, conj (f k i)*f k i).re = ∑ i : Component, ‖f k i‖^2 := by
    simpa only [Complex.ofReal_one, one_mul] using hEq k 1
  have hSelf₀ : 0 ≤ (pairAmp f f).re := by
    rw [hRe f hf]
    exact integral_nonneg fun k => by rw [hSelf]; positivity
  rw [normAmp, Real.sq_sqrt hSelf₀, hRe f hf, hRe _ hω, ← integral_const_mul]
  apply integral_mono_ae ((amplitude_integrable hf hf).re.const_mul _) (amplitude_integrable hf hω).re
  filter_upwards [hBand] with k hk
  change h*δ*(∑ i : Component, conj (f k i)*f k i).re ≤
    (∑ i : Component, conj (f k i)*((ω k : ℂ)*f k i)).re
  rw [hSelf]
  rw [hEq]
  by_cases hs : δ ≤ ‖k‖ ∧ ‖k‖ ≤ M
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs.1 hh) (by positivity)
  · rw [hk hs]
    simp

private theorem closing_inverseNumber_from_moment (S : Sectors H) (h : ℝ)
    (hh : 0 ≤ h) (j : ℕ) {a R L : ℝ} (ha : 0 ≤ a)
    {v y : H.E}
    (hCut : ∀ n, ∀ᵐ k ∂volume, (∃ i : Fin n, R < (L*h)*‖k i‖) → S.wave n v k = 0)
    (hL : 0 ≤ L)
    (hy : Graph ((S.fock h).energy.mult fun e : ℝ => ((L*e-a : ℝ) : ℂ)^(2*j)) v y) :
    (1+a)^j * ‖closingInverseNumber S h j v‖ ≤
      (max 4 (2*max 1 R))^j * (2 : ℝ)^(j-1) * (‖v‖+‖y‖/(1+a)^j) := by
  let Q := markedEnergyOccupation (L*h)
  let E := Q.spectral S
  let f (q : ℝ × ℝ) := closingInverseNumberSymbol j q.2
  let z (q : ℝ × ℝ) : ℂ := ((q.1-a : ℝ) : ℂ)^(2*j)
  let s : ℝ := (1+a)^j
  let g := (1 : ℝ × ℝ → ℂ) + ((s⁻¹ : ℝ) : ℂ) • z
  let C := (max 4 (2*max 1 R))^j * (2 : ℝ)^(j-1)
  have hs : 0 < s := by dsimp [s]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hz : Measurable z := by dsimp only [z]; fun_prop
  have hg : Measurable g := measurable_const.add (hz.const_smul _)
  have hf : Measurable f := (closingInverseNumberSymbol_borel j).1.comp measurable_snd
  have hF : Graph (E.mult f) v (closingInverseNumber S h j v) := by
    apply (Q.spectral_graph S hf _ _).mpr
    intro n
    exact (S.number_graph (hbar := h) (closingInverseNumberSymbol_borel j).1 _ _).mp
      (graphBounded _ (closingInverseNumberSymbol_borel j) _) n
  have hZ : Graph (E.mult z) v y := by
    apply (Q.spectral_graph S hz _ _).mpr
    intro n
    have hm : Measurable (fun e : ℝ => ((L*e-a : ℝ) : ℂ)^(2*j)) := by fun_prop
    have hEq (k : Fin n → Space3) : (freeTotal (L*h) k).1 = L*(freeTotal h k).1 := by
      simp only [freeTotal_time, Finset.mul_sum, mul_assoc]
    filter_upwards [(S.energy_graph hm _ _).mp hy n] with k hk
    simpa only [Q, markedEnergyOccupation, z, hEq] using hk
  have hG : Graph (E.mult g) v (v + ((s⁻¹ : ℝ) : ℂ) • y) :=
    graphAdd measurable_const (hz.const_smul _) (graphOne E v) (graphSmul hz hZ _)
  have hDom : ∀ᵐ q ∂E.law v, ‖f q‖ ≤ C/s * ‖g q‖ := by
    filter_upwards [markedEnergyOccupation_cut_support S (mul_nonneg hL hh) hCut] with q hq
    obtain ⟨he,hn,hB⟩ := hq
    let X := (q.1-a)^2/(1+a)
    have hX : 0 ≤ X := by dsimp [X]; positivity
    have hA := marked_number_scalar he hn ha hB 0 j j (by omega : 0+j ≤ j)
    simp only [pow_zero, one_mul] at hA
    have hGq : ‖g q‖ = 1+X^j := by
      have hEq : X^j = s⁻¹*(q.1-a)^(2*j) := by
        dsimp only [X,s]
        rw [div_pow, pow_mul, div_eq_inv_mul]
      simp only [g, z, Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul,
        ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← hEq, ← Complex.ofReal_one,
        ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 1+X^j)]
    have hFq : ‖f q‖ = 1/(1+q.2)^j := by
      simp only [f, closingInverseNumberSymbol, abs_of_nonneg hn, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ ((1+q.2)^j)⁻¹), one_div]
    rw [hFq,hGq,div_mul_eq_mul_div,le_div_iff₀ hs,mul_comm _ s]
    calc
      s*(1/(1+q.2)^j) ≤ (max 4 (2*max 1 R))^j * (1+X)^j := hA
      _ ≤ C*(1+X^j) := by
        simpa only [one_pow, C, mul_assoc] using mul_le_mul_of_nonneg_left
          (add_pow_le zero_le_one hX j) (by positivity : 0 ≤ (max 4 (2*max 1 R))^j)
  obtain ⟨u,hu,huN⟩ := graphOfDomination hf hg hG (div_nonneg hC hs.le) hDom
  rw [graphUnique hu hF] at huN
  have hTri : ‖v + ((s⁻¹ : ℝ) : ℂ) • y‖ ≤ ‖v‖+‖y‖/s := by
    simpa only [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
      div_eq_inv_mul] using norm_add_le v (((s⁻¹ : ℝ) : ℂ) • y)
  change s*‖closingInverseNumber S h j v‖ ≤ C*(‖v‖+‖y‖/s)
  exact (mul_le_mul_of_nonneg_left (huN.trans
    (mul_le_mul_of_nonneg_left hTri (div_nonneg hC hs.le))) hs.le).trans_eq (by field_simp)

/-- The exact kicked vacuum has inverse occupation decay at the size of its
comoving displacement, uniformly on the annular norm ball and unit count window. -/
theorem rareReturn_closing_kicked_inverseNumber (A : Shear c) (S : Sectors H)
    {δ M N : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hN : 0 ≤ N) (j : ℕ) :
    ∃ G : ℝ → ℝ, subpower atTop id G 0 ∧ (∀ L, 0 ≤ G L) ∧ ∀ᶠ L in atTop,
      ∀ (B : WhiteBasis) {f : Amp}, Amplitude f →
      (∀ k, ¬(δ ≤ ‖k‖ ∧ ‖k‖ ≤ M) → f k = 0) → normAmp f ≤ N →
      let g := L • dilate L f
      ∀ {opening : H.E}, HasDerivAt (fun b : ℝ => A.W S B ((b : ℂ) • g) S.vac) opening 0 →
      ∀ (b : ℝ), L*b^2 ≤ 1 →
      let p := ((L*b : ℝ) : ℂ) • f
      let u := A.W S B ((b : ℂ) • g) S.vac
      (1+(normAmp p)^2)^j * ‖closingInverseNumber S c.hbar j u‖ ≤ G L := by
  let n := 2*j
  let W := (1+M)^n * (1+δ^(-3/4 : ℝ))
  obtain ⟨J,hJ,hDisplaced⟩ := rareReturn_closing_displaced_annular_centered_power S c.quantum n
  obtain ⟨G,hG,hKick⟩ := rareReturn_closing_centered_firstKick_graph A S n hδ hM
    (show 0 ≤ 2*N by positivity)
  let R (L : ℝ) := (c.hbar*(2*(1+M))) * rareReturn_annularLog δ L
  let D := max 1 (c.hbar*δ)⁻¹
  let K := 2+J*(c.hbar*M*W)*(1+D)
  let C (L : ℝ) := (4*(1+R L))^j * (2 : ℝ)^(j-1)
  have hD : 1 ≤ D := le_max_left _ _
  have hK : 0 ≤ K := by dsimp [K,W]; positivity [c.quantum.le]
  have hR₀ (L : ℝ) : 0 ≤ R L := by
    exact mul_nonneg (by positivity [c.quantum.le]) (zero_le_one.trans (le_max_left _ _))
  have hC₀ (L : ℝ) : 0 ≤ C L := by dsimp [C]; positivity [hR₀ L]
  have hR : subpower atTop id R 0 := radialSubpower_mul (radialSubpower_const _)
    (rareReturn_scheduledClosing_annularLog_subpower hδ)
  have hC : subpower atTop id C 0 := radialSubpower_mul
    (freePrice_nat (radialSubpower_mul (radialSubpower_const 4)
      (freePrice_add (radialSubpower_const 1) hR)) (fun L => by positivity [hR₀ L]) j)
    (radialSubpower_const _)
  have hG' : subpower atTop id (fun L => |G L|) 0 := fun ε hε => by
    simpa only [abs_abs] using hG ε hε
  refine ⟨fun L => D^j*C L*(1+K^n*|G L|),
    radialSubpower_mul (radialSubpower_mul (radialSubpower_const _) hC)
      (freePrice_add (radialSubpower_const 1) (radialSubpower_mul (radialSubpower_const _) hG')),
    fun L => by positivity [hC₀ L], ?_⟩
  filter_upwards [hKick, eventually_gt_atTop (0 : ℝ)] with L hKickL hL
  intro B f hf hfBand hfN g opening hOpening b hb p u
  obtain ⟨hg,hgBand,hgN⟩ := scaled_annular_label hL hf hfBand hfN
  have hp : Amplitude p := amplitude_smul _ hf
  have hpBand : ∀ᵐ k ∂volume, ¬(δ ≤ ‖k‖ ∧ ‖k‖ ≤ M) → p k = 0 :=
    ae_of_all _ fun k hk => by simp [p,hfBand k hk]
  have hpL : dilate L p = (b : ℂ) • g := by
    change dilate L (((L*b : ℝ) : ℂ) • f) = (b : ℂ) • ((L : ℂ) • dilate L f)
    rw [dilate_smul_amp, Complex.ofReal_mul, smul_smul, mul_comm (L : ℂ)]
  let v := (S.scaling L).symm (S.displacement (-((b : ℂ) • g)) u)
  have hRead : S.scaling L (S.displacement p v) = u := by
    rw [S.scaling_displacement hL hp, hpL, show S.scaling L v =
      S.displacement (-((b : ℂ) • g)) u from (S.scaling L).apply_symm_apply _]
    exact S.displacement_inv (amplitude_smul _ hg) u
  have hShift : ‖shift g‖ ≤ L*(2*N) := (shift_bound hg).trans (by linarith only [hgN])
  obtain ⟨z,hz,hzN⟩ := hKickL B hg (shift_support hg hgBand) hShift b hb
    (closing_nonlinear_vac_graph S c.hbar n)
  rw [S.scaling_vac hL] at hz
  rw [S.vac_norm, mul_one] at hzN
  change Graph ((S.fock c.hbar).energy.power n) v z at hz
  let a := (pairAmp p (weightAmp (fun k => c.hbar*‖k‖) p)).re
  obtain ⟨_,y,hy,hyN⟩ := hDisplaced hδ hM hp hpBand hz
  have haLow : c.hbar*δ*(normAmp p)^2 ≤ a := closing_mean_lower c.quantum.le hM hp hpBand
  have ha : 0 ≤ a := (by positivity [c.quantum.le] : 0 ≤ c.hbar*δ*(normAmp p)^2).trans haLow
  have hD' : (normAmp p)^2 ≤ D*a := by
    have hpos : 0 < c.hbar*δ := mul_pos c.quantum hδ
    calc
      _ ≤ (c.hbar*δ)⁻¹*a := by rw [inv_mul_eq_div]; apply (le_div_iff₀ hpos).mpr; rwa [mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) ha
  have hScale : 1+(normAmp p)^2 ≤ D*(1+a) := by nlinarith only [hD,hD']
  have hRoot : Real.sqrt (1+a) ≥ 1 := Real.le_sqrt_of_sq_le (by nlinarith)
  have hNorm : normAmp p ≤ (1+D)*Real.sqrt (1+a) := by
    have hSq : (normAmp p)^2 ≤ ((1+D)*Real.sqrt (1+a))^2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hDsq : D ≤ (1+D)^2 := by nlinarith [sq_nonneg D]
      exact hD'.trans ((mul_le_mul_of_nonneg_left (show a ≤ 1+a by linarith)
        (zero_le_one.trans hD)).trans (mul_le_mul_of_nonneg_right hDsq (by positivity)))
    exact (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp hSq
  have hBase : 2+J*(c.hbar*M*W*normAmp p) ≤ K*Real.sqrt (1+a) := by
    calc
      _ ≤ 2*Real.sqrt (1+a) + (J*(c.hbar*M*W))*((1+D)*Real.sqrt (1+a)) := by
        rw [← mul_assoc J (c.hbar*M*W) (normAmp p)]
        exact add_le_add (by linarith) (mul_le_mul_of_nonneg_left hNorm (by dsimp [W]; positivity [c.quantum.le]))
      _ = _ := by dsimp only [K]; ring
  have hyBound : ‖y‖ ≤ K^n*|G L| *(1+a)^j := by
    change ‖y‖ ≤ (2+J*(c.hbar*M*W*normAmp p))^n*‖z‖ at hyN
    refine hyN.trans ((mul_le_mul (pow_le_pow_left₀ (show 0 ≤ 2+J*(c.hbar*M*W*normAmp p) by dsimp [W,normAmp]; positivity [c.quantum.le]) hBase n)
      (hzN.trans (le_abs_self _)) (norm_nonneg _) (pow_nonneg (mul_nonneg hK (Real.sqrt_nonneg _)) _)).trans_eq ?_)
    rw [mul_pow, show (Real.sqrt (1+a))^n = (1+a)^j by
      dsimp only [n]; rw [pow_mul, Real.sq_sqrt (by positivity)]]
    ring
  have hy' := closing_scaled_multiplier c S hL
    (show Measurable (fun e : ℝ => ((e-a : ℝ) : ℂ)^n) by fun_prop) hy
  rw [hRead] at hy'
  have hCut (k : ℕ) : ∀ᵐ t ∂volume,
      (∃ i : Fin k, R L < (L*c.hbar)*‖t i‖) → S.wave k u t = 0 := by
    obtain ⟨ha',hr'⟩ := rareReturn_closing_incident_annulus A S B hδ hM hL hg hgBand hOpening b
    let r := u - S.vac - (b : ℂ) • opening
    by_cases hk : k = 0
    · subst k
      exact ae_of_all _ fun _ h => False.elim (by simp at h)
    have hSum : r + S.vac + (b : ℂ) • opening = u := by dsimp [r]; abel
    filter_upwards [ha' k, hr' k, vacuum_positive (S.fock c.hbar) hk,
      S.wave_add k (r+S.vac) ((b : ℂ) • opening), S.wave_add k r S.vac,
      S.wave_smul k (b : ℂ) opening] with t ha' hr' hv h₁ h₂ h₃
    rintro ⟨i,hi⟩
    have hOut : ∃ i : Fin k, ¬(δ/(2*L*rareReturn_annularLog δ L) ≤ ‖t i‖ ∧
        ‖t i‖ ≤ 2*(1+M)*rareReturn_annularLog δ L/L) := by
      refine ⟨i,fun hs => hi.not_ge ?_⟩
      have h := (le_div_iff₀ hL).mp hs.2
      dsimp only [R]
      calc
        _ = c.hbar*(‖t i‖*L) := by ring
        _ ≤ c.hbar*(2*(1+M)*rareReturn_annularLog δ L) :=
          mul_le_mul_of_nonneg_left h c.quantum.le
        _ = _ := by ring
    rw [hSum] at h₁
    change S.wave k S.vac t = 0 at hv
    have hr₀ : S.wave k r t = 0 := hr' hOut
    simpa only [h₂,h₃,hr₀,ha' hOut,hv,Pi.add_apply,Pi.smul_apply,Pi.zero_apply,
      smul_zero,add_zero] using h₁
  have hSave := closing_inverseNumber_from_moment S c.hbar c.quantum.le j ha hCut hL.le hy'
  rw [(S.scaling L).norm_map, show ‖u‖ = 1 from
    ((A.W S B ((b : ℂ) • g)).norm_map _).trans S.vac_norm] at hSave
  have hC' : (max 4 (2*max 1 (R L)))^j * (2 : ℝ)^(j-1) ≤ C L := by
    have hmax : max 4 (2*max 1 (R L)) ≤ 4*(1+R L) := by
      apply max_le (by linarith [hR₀ L])
      have h := max_le (show 1 ≤ 1+R L by linarith [hR₀ L])
        (show R L ≤ 1+R L by linarith)
      linarith [hR₀ L]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hmax _) (by positivity)
  have hY : ‖y‖/(1+a)^j ≤ K^n*|G L| := (div_le_iff₀ (by positivity)).mpr hyBound
  calc
    _ ≤ (D*(1+a))^j * ‖closingInverseNumber S c.hbar j u‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hScale _) (norm_nonneg _)
    _ = D^j*((1+a)^j*‖closingInverseNumber S c.hbar j u‖) := by rw [mul_pow, mul_assoc]
    _ ≤ D^j*(C L*(1+K^n*|G L|)) := mul_le_mul_of_nonneg_left
      (hSave.trans (mul_le_mul hC' (add_le_add_right hY 1) (by positivity) (hC₀ L))) (by positivity)
    _ = _ := by ring

end QG.Scalar.Fields
