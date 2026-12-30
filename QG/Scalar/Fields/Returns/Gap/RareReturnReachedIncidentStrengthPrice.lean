import QG.Scalar.Fields.Returns.Gap.RareReturnReachedIncidentCoherent
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitNumber

/-! Strength-relative moments of the original opening column. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private radialSubpower_const radialSubpower_mul from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private freePrice_add from QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrices
open private normAmp_strength shift_support normAmp_flight from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private flight_dilate from QG.Scalar.Fields.Returns.Closing.RareReturnWickPullback
open private flight_smul from QG.Scalar.Fields.Returns.Closing.RareReturnWickCubicFactor

set_option autoImplicit false

variable {c : Constants} {H : Hilbert}

private theorem bounded_annular_joint_displacement (S : Sectors H) (m : ℕ)
    {δ M N : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hN : 0 ≤ N) :
    ∃ C > (0 : ℝ), ∀ {f : Amp}, Amplitude f →
      (∀ᵐ k ∂volume, ¬(δ ≤ ‖k‖ ∧ ‖k‖ ≤ M) → f k = 0) → normAmp f ≤ N →
      ∀ {v y : H.E}, Graph ((S.jointEnergy c.hbar 1).power m) v y →
        (S.jointEnergy c.hbar 1).graphBound m (S.displacement f v) (C*‖y‖) := by
  obtain ⟨C,hC,hDisp⟩ := rareReturn_reached_annular_displacement_joint_power S c.quantum m
  let price (r : ℝ) :=
    (3+C*((c.hbar*M+1)*((1+M)^m*(1+δ^(-3/4 : ℝ)))*r)+(c.hbar*M+1)*r^2)^m
  refine ⟨price N,by dsimp [price]; positivity [c.quantum],?_⟩
  intro f hf hBand hfN v y hy
  obtain ⟨w,hw,hwN⟩ := hDisp hδ hM hf hBand hy
  refine ⟨w,hw,hwN.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  change price (normAmp f) ≤ price N
  have hNorm : 0 ≤ normAmp f := by unfold normAmp; positivity
  dsimp only [price]
  gcongr <;> positivity [c.quantum]

private theorem scaled_annular_label {δ M N L : ℝ} (hL : 0 < L)
    {f : Amp} (hf : Amplitude f)
    (hBand : ∀ k, ¬(δ ≤ ‖k‖ ∧ ‖k‖ ≤ M) → f k = 0) (hfN : normAmp f ≤ N) :
    let g := L • dilate L f
    Amplitude g ∧ (∀ k, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) → g k = 0) ∧ normAmp g ≤ L*N := by
  intro g
  refine ⟨line_valid (dilate_valid hL hf) L, ?_, ?_⟩
  · intro k hk
    have h := hBand (L • k)
    rw [norm_smul,Real.norm_of_nonneg hL.le] at h
    have hz := h fun ⟨h₁,h₂⟩ => hk
      ⟨(div_le_iff₀ hL).mpr (by simpa only [mul_comm] using h₁),
        (le_div_iff₀ hL).mpr (by simpa only [mul_comm] using h₂)⟩
    funext i
    simp [g,dilate,hz]
  · have he : g = (L*1 : ℝ) • dilate L f := by simp [g]
    rw [he, normAmp_strength hL hf, mul_one, abs_of_pos hL]
    exact mul_le_mul_of_nonneg_left hfN hL.le

/-- The first kicked vacuum, with one scalar vacuum component removed,
has arbitrarily high comoving moments carrying a factor `L * |b|`.
The onset and price are uniform over the bounded annular labels. -/
theorem rareReturn_closing_opening_joint_strength (A : Shear c) (S : Sectors H)
    {δ M N : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hN : 0 ≤ N) (m : ℕ) :
    ∃ G : ℝ → ℝ, subpower atTop id G 0 ∧ (∀ L, 0 ≤ G L) ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (B : WhiteBasis) {f : Amp}, Amplitude f →
        (∀ k, ¬(δ ≤ ‖k‖ ∧ ‖k‖ ≤ M) → f k = 0) → normAmp f ≤ N →
        ∀ {b : ℝ}, |L*b| ≤ 1 → ∃ α : ℂ,
          (S.jointEnergy c.hbar 1).graphBound m
            ((S.scaling L).symm (A.W S B ((L*b) • dilate L f) S.vac) - α • S.vac) (G L*(L*|b|)) := by
  have h2N : 0 ≤ 2*N := by positivity
  obtain ⟨G,hG,hGN,hOpen⟩ := rareReturn_incident_opening_centred_joint A S hδ hM h2N m
  obtain ⟨C,hC,hDisp⟩ := bounded_annular_joint_displacement (c := c) S m hδ hM hN
  let D := Real.exp (N^2/2)*C
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨fun L => 2*C*G L+D,
    freePrice_add (radialSubpower_mul (radialSubpower_const _) hG) (radialSubpower_const _),
    fun L => by positivity [hGN L], ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),hOpen] with L hL hOpen
  intro B f hf hfBand hfN b hb
  have hLp : 0 < L := zero_lt_one.trans_le hL
  let g := L • dilate L f
  obtain ⟨hg,hgBand,hgN⟩ := scaled_annular_label hLp hf hfBand hfN
  have hShift : ‖shift g‖ ≤ L*(2*N) := (shift_bound hg).trans (by linarith only [hgN])
  let ξ := ((L*b : ℝ) : ℂ)
  let p := ξ • f
  let J := S.jointEnergy c.hbar 1
  let a := wave (-1/c.hbar) (b^3 * (A.form (shift g)).r)
  let β := Complex.exp (-pairAmp p p/2)
  let u := A.W S B ((b : ℂ) • g) S.vac
  let y := (S.scaling L).symm (S.displacement (-((b : ℂ) • g)) u)
  have hp : Amplitude p := amplitude_smul ξ hf
  have hpBand : ∀ᵐ k ∂volume, ¬(δ ≤ ‖k‖ ∧ ‖k‖ ≤ M) → p k = 0 :=
    ae_of_all _ fun k hk => by simp [p,hfBand k hk]
  have hξ : ‖ξ‖ = L*|b| := by simp [ξ,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hLp]
  have hξ₁ : ‖ξ‖ ≤ 1 := by simpa only [ξ,Complex.norm_real,Real.norm_eq_abs] using hb
  have hpN : normAmp p ≤ N := by
    rw [← ampLp_norm hp, show p = ξ • f from rfl, ampLp_smul _ hf,norm_smul,ampLp_norm hf]
    exact (mul_le_of_le_one_left (by unfold normAmp; positivity) hξ₁).trans hfN
  have hDil : dilate L p = (b : ℂ) • g := by
    rw [show p = ξ • f from rfl,dilate_smul_amp,show ξ = (L : ℂ)*(b : ℂ) from Complex.ofReal_mul _ _,
      mul_comm (L : ℂ),mul_smul]
    rfl
  obtain ⟨r,hr,hrN⟩ := hOpen B hg (shift_support hg hgBand) hShift hb hp hpBand
    (hpN.trans (by linarith only [hN])) hDil
  have hScale (u₀ : H.E) : S.scaling L (S.displacement p u₀) =
      S.displacement ((b : ℂ) • g) (S.scaling L u₀) := by
    rw [S.scaling_displacement hLp hp,hDil]
  have hRead : S.displacement p y = (S.scaling L).symm u := by
    apply (S.scaling L).injective
    rw [hScale, LinearIsometryEquiv.apply_symm_apply]
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact S.displacement_inv (amplitude_smul (b : ℂ) hg) u
  have hVac : Graph (J.power m) S.vac S.vac := relativeEntry_vacuum_joint_graph S c.hbar _
  obtain ⟨r',hr',hr'N⟩ := hDisp hp hpBand hpN hr
  rw [map_sub,map_smul,hRead] at hr'
  obtain ⟨d,hd,hdN⟩ := hDisp hf (ae_of_all _ fun k hk => hfBand k hk) hfN hVac
  rw [S.vac_norm,mul_one] at hdN
  let E : ℂ := Real.exp (normAmp f^2/2)
  have hE : S.expVec f = E • S.displacement f S.vac := by
    rw [show S.displacement f S.vac = Complex.exp (-pairAmp f f/2) • S.expVec f from S.displacement_vac hf,
      smul_smul,pair_norm_sq hf]
    have he : E = Complex.exp ((normAmp f : ℂ)^2/2) := by
      dsimp only [E]
      rw [Complex.ofReal_exp]
      push_cast
      rfl
    rw [he,← Complex.exp_add,
      show (normAmp f : ℂ)^2/2 + -(normAmp f : ℂ)^2/2 = 0 by ring,Complex.exp_zero,one_smul]
  have hd' : Graph (J.power m) (S.expVec f) (E • d) := by
    rw [hE]
    exact graphMem.mpr ((J.power m).graph.smul_mem E (graphMem.mp hd))
  have hEN : ‖E • d‖ ≤ D := by
    rw [norm_smul,show ‖E‖ = Real.exp (normAmp f^2/2) by
      dsimp only [E]; rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _)]]
    have hNorm : 0 ≤ normAmp f := by unfold normAmp; positivity
    apply mul_le_mul (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ hNorm hfN 2) (by norm_num))) hdN (norm_nonneg _) (Real.exp_nonneg _)
  obtain ⟨d',hd',hd'N⟩ := rareReturn_incident_coherent_centred_joint S c.hbar m hf hξ₁ hd'
  have ha : ‖a‖ = 1 := waveNorm _ _
  have hSum := graphMem.mpr ((J.power m).graph.add_mem (graphMem.mp hr')
    ((J.power m).graph.smul_mem a (graphMem.mp hd')))
  have hWord : (S.scaling L).symm u - a • S.displacement p S.vac +
      a • (S.displacement p S.vac - β • S.vac) = (S.scaling L).symm u - (a*β) • S.vac := by
    rw [smul_sub,smul_smul]
    abel
  change Graph (J.power m)
    ((S.scaling L).symm u - a • S.displacement p S.vac + a • (S.displacement p S.vac - β • S.vac))
    (r'+a • d') at hSum
  rw [hWord] at hSum
  have hStrength : |b|+L*b^2 ≤ 2*(L*|b|) := by
    have hAbs : L*|b| ≤ 1 := by simpa only [abs_mul, abs_of_pos hLp] using hb
    have hSq : L*b^2 ≤ |b| := by
      rw [← sq_abs, pow_two, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hAbs (abs_nonneg _)).trans_eq (one_mul _)
    linarith only [hSq,le_mul_of_one_le_left (abs_nonneg b) hL]
  have hU : (L*b) • dilate L f = (b : ℂ) • g := by
    change (L*b) • dilate L f = b • (L • dilate L f)
    rw [smul_smul,mul_comm b L]
  rw [hU]
  refine ⟨a*β, r'+a • d', hSum, (norm_add_le _ _).trans ?_⟩
  rw [norm_smul,ha,one_mul]
  calc
    ‖r'‖+‖d'‖ ≤ C*(G L*(|b|+L*b^2))+‖ξ‖*‖E • d‖ := by
      exact add_le_add (hr'N.trans (mul_le_mul_of_nonneg_left hrN hC.le)) hd'N
    _ ≤ C*(G L*(2*(L*|b|)))+‖ξ‖*D := by gcongr; exact hGN L
    _ = _ := by rw [hξ]; ring


/-- The uncompensated second kick acts on every comoving joint graph
with a subpower price in the unit scaled-strength window. The pricing is
uniform over all signed dates because free flight preserves the annulus
and the amplitude norm. -/
theorem rareReturn_closing_lastKick_joint_strength (A : Shear c) (S : Sectors H)
    {δ M N : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hN : 0 ≤ N) (m : ℕ) :
    ∃ K : ℝ → ℝ, subpower atTop id K 0 ∧ (∀ L, 0 ≤ K L) ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (B : WhiteBasis) {f : Amp}, Amplitude f →
        (∀ k, ¬(δ ≤ ‖k‖ ∧ ‖k‖ ≤ M) → f k = 0) → normAmp f ≤ N →
        ∀ (T : ℝ) {b : ℝ}, |L*b| ≤ 1 → ∀ {u y : H.E},
          Graph ((S.jointEnergy c.hbar 1).power m) u y →
          let q := freeFlight (L*T) ((L*b) • dilate L f)
          (S.jointEnergy c.hbar 1).graphBound m
            ((S.scaling L).symm (A.W S B (-q) (S.scaling L u))) (K L*‖y‖) := by
  obtain ⟨K,hK,hKick⟩ := rareReturn_closing_reached_postKick_joint_graph A S m hδ hM
    (show 0 ≤ 2*N by positivity)
  obtain ⟨C,hC,hDisp⟩ := bounded_annular_joint_displacement (c := c) S m hδ hM hN
  have hKA : subpower atTop id (fun L => |K L|) 0 := by
    intro p hp
    simpa only [abs_abs] using hK p hp
  refine ⟨fun L => |K L| * C, radialSubpower_mul hKA (radialSubpower_const _),
    fun L => by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),hKick] with L hL hKick
  intro B f hf hfBand hfN T b hb u y hy q
  have hLp : 0 < L := zero_lt_one.trans_le hL
  let f' := freeFlight T f
  have hf' : Amplitude f' := freeFlight_valid T hf
  have hf'Band (k : Space3) (hk : ¬(δ ≤ ‖k‖ ∧ ‖k‖ ≤ M)) : f' k = 0 := by
    funext i
    simp [f',freeFlight,hfBand k hk]
  have hf'N : normAmp f' ≤ N := by rwa [show f' = freeFlight T f from rfl,normAmp_flight]
  let g := L • dilate L f'
  obtain ⟨hg,hgBand,hgN⟩ := scaled_annular_label hLp hf' hf'Band hf'N
  have hgShift : ‖shift g‖ ≤ L*(2*N) := (shift_bound hg).trans (by linarith only [hgN])
  let ξ := ((L*b : ℝ) : ℂ)
  let p := -(ξ • f')
  have hp : Amplitude p := amplitude_neg (amplitude_smul ξ hf')
  have hpBand : ∀ᵐ k ∂volume, ¬(δ ≤ ‖k‖ ∧ ‖k‖ ≤ M) → p k = 0 :=
    ae_of_all _ fun k hk => by simp [p,hf'Band k hk]
  have hξ : ‖ξ‖ ≤ 1 := by simpa only [ξ,Complex.norm_real,Real.norm_eq_abs] using hb
  have hpN : normAmp p ≤ N := by
    rw [← ampLp_norm hp,show p = -(ξ • f') from rfl,ampLp_neg (amplitude_smul ξ hf'),norm_neg,
      ampLp_smul _ hf',norm_smul,ampLp_norm hf']
    exact (mul_le_of_le_one_left (by unfold normAmp; positivity) hξ).trans hf'N
  have hq : q = (b : ℂ) • g := by
    change freeFlight (L*T) (ξ • dilate L f) = (b : ℂ) • (L : ℂ) • dilate L f'
    rw [flight_smul,flight_dilate hLp,← mul_smul,show ξ = (b : ℂ)*(L : ℂ) by
      change ((L*b : ℝ) : ℂ) = _
      rw [Complex.ofReal_mul,mul_comm]]
  have hpDil : dilate L p = -((b : ℂ) • g) := by
    have hNeg (v : Amp) : dilate L (-v) = -dilate L v := by
      funext k i
      simp [dilate]
    rw [show p = -(ξ • f') from rfl,hNeg,dilate_smul_amp,show ξ = (b : ℂ)*(L : ℂ) by
      change ((L*b : ℝ) : ℂ) = _
      rw [Complex.ofReal_mul,mul_comm],mul_smul]
    rfl
  have hb₁ : L*b^2 ≤ 1 := by
    have hb' : L*|b| ≤ 1 := by simpa only [abs_mul,abs_of_pos hLp] using hb
    have hbN : |b| ≤ 1 := (le_mul_of_one_le_left (abs_nonneg _) hL).trans hb'
    rw [← sq_abs, pow_two, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hb' (abs_nonneg b)).trans (by simpa only [one_mul] using hbN)
  obtain ⟨w,hw,hwN⟩ := hDisp hp hpBand hpN hy
  obtain ⟨e,he,heN⟩ := hKick B hg (shift_support hg hgBand) hgShift b hb₁ hw
  have hCancel : S.displacement ((b : ℂ) • g) (S.scaling L (S.displacement p u)) =
      S.scaling L u := by
    rw [S.scaling_displacement hLp hp,hpDil]
    exact S.displacement_inv (amplitude_smul (b : ℂ) hg) (S.scaling L u)
  rw [hCancel,← hq] at he
  refine ⟨e,he,heN.trans ?_⟩
  calc
    _ ≤ |K L| * ‖w‖ := mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
    _ ≤ |K L| * (C*‖y‖) := mul_le_mul_of_nonneg_left hwN (abs_nonneg _)
    _ = _ := by ring

end QG.Scalar.Fields
