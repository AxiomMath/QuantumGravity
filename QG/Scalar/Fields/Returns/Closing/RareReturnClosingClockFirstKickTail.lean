import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockCenteredFirstKick
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockCenteredAnnular
import QG.Scalar.Fields.Returns.Gap.RareReturnReachedIncidentStrengthPrice
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingOpeningWait
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingNonlinearQuadratic

/-! The first-kick remainder above the fixed laboratory cap. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private opening_band_edge_eventually from QG.Scalar.Fields.Returns.Closing.RareReturnClosingOpeningWait
open private scaled_annular_label from QG.Scalar.Fields.Returns.Gap.RareReturnReachedIncidentStrengthPrice
open private response_projection_complement from QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport
open private incident_cap_of_wave from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitLocalRate
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private closing_nonlinear_vac_graph from QG.Scalar.Fields.Returns.Closing.RareReturnClosingNonlinearQuadratic
open private shift_support from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
open private freePrice_add from QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrices
open private radialSubpower_const radialSubpower_mul from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate

variable {c : Constants} {x : Realized c}

private theorem closing_firstKick_tail_eq {factors : Factors x} (hAssigned : Assigned x factors)
    (w : Field x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar) (hx : x.θ.boundary = A.boundary S B)
    {δ M L d : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hL : 0 < L) (hd : 0 < d)
    {g : Amp} (hg : Amplitude g)
    (hBand : ∀ k, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) → g k = 0)
    {opening : x.H.E}
    (hOpening : HasDerivAt (fun b : ℝ => A.W S B ((b : ℂ) • g) S.vac) opening 0)
    (hEdge : 2 * (c.hbar * (2*(1+M)*rareReturn_annularLog δ L/L)) ≤ d)
    (b : ℝ) (α : ℂ) :
    let E := x.F.energy
    E.P (Ioi d) (A.W S B ((b : ℂ) • g) S.vac - S.vac - (b : ℂ) • opening) =
      E.P (Ioi d) (A.W S B ((b : ℂ) • g) S.vac - α • S.vac) := by
  intro E
  have hVac : x.F.energy.P (Iic d) S.vac = S.vac := by
    apply incident_cap_of_wave
    intro n
    rw [hF]
    by_cases hn : n = 0
    · subst n
      apply Eventually.of_forall
      intro k hk
      rw [freeTotal_time, Finset.sum_of_isEmpty] at hk
      exact (hd.not_gt hk).elim
    · exact (vacuum_positive (S.fock c.hbar) hn).mono (fun _ h _ => h)
  have hOpen := rareReturn_closing_opening_energy_cap hAssigned w A S B hx
    hδ hM hL hg hBand hOpening hEdge
  have hZero (v : x.H.E) (hv : E.P (Iic d) v = v) : E.P (Ioi d) v = 0 := by
    have hs := response_projection_complement (x := x) (Iic d) measurableSet_Iic v
    rw [compl_Iic] at hs
    change x.F.energy.P (Iic d) v = v at hv
    rw [hv] at hs
    exact add_left_cancel (hs.trans (add_zero v).symm)
  simp only [map_sub, map_smul, hZero _ hOpen, hZero _ hVac, smul_zero, sub_zero]

private theorem closing_zero_center_graph (S : Sectors x.H) (n : ℕ)
    {v z : x.H.E} (hz : Graph ((S.fock c.hbar).energy.power n) v z) :
    ∃ y, Graph ((S.fock c.hbar).energy.mult fun e : ℝ => ((e-0 : ℝ) : ℂ)^n) v y ∧
      ‖y‖ ≤ ‖z‖ := by
  let E := (S.fock c.hbar).energy
  obtain ⟨y,hy,hyN⟩ := graphOfDomination (by fun_prop :
    Measurable (fun e : ℝ => ((e-0 : ℝ) : ℂ)^n)) (powerMeas n) hz zero_le_one (by
      filter_upwards [positiveAE (S.energyScale c.quantum).nonnegative v] with e he
      simp only [sub_zero, norm_pow, Complex.norm_real, Real.norm_of_nonneg he, powerSymbol,
        Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg (by positivity : 0 ≤ 1+e) n), one_mul]
      exact pow_le_pow_left₀ he (by linarith) n)
  exact ⟨y,hy,by simpa only [one_mul] using hyN⟩

/-- Above the fixed laboratory floor, the exact first kick minus vacuum
and the true first jet has arbitrary inverse powers with a relative
strength bound in the range `|L*b| ≤ 1`. -/
theorem rareReturn_closing_firstKick_tail_small {factors : Factors x}
    (hAssigned : Assigned x factors) (w : Field x) (A : Shear c) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (k j : ℕ)
    {δ M N d : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hN : 0 ≤ N) (hd : 0 < d) :
    ∃ G : ℝ → ℝ, subpower atTop id G 0 ∧ (∀ L, 0 ≤ G L) ∧ ∀ᶠ L in atTop,
      ∀ (B : WhiteBasis) (_hx : x.θ.boundary = A.boundary S B)
        {f : Amp}, Amplitude f →
        (∀ a, ¬(δ ≤ ‖a‖ ∧ ‖a‖ ≤ M) → f a = 0) → normAmp f ≤ N →
        let g := L • dilate L f
        ∀ {opening : x.H.E},
          HasDerivAt (fun b : ℝ => A.W S B ((b : ℂ) • g) S.vac) opening 0 →
          ∀ {b : ℝ}, |L*b| ≤ 1 →
          let r := A.W S B ((b : ℂ) • g) S.vac - S.vac - (b : ℂ) • opening
          x.F.energy.graphBound k (x.F.energy.P (Ioi d) r) (G L/L^j*|b|) := by
  let n := k+j+1
  let C := (2*(1+d⁻¹))^k * (2/d)^(n-k)
  have hC : 0 ≤ C := by unfold C; positivity
  obtain ⟨G,hG,hG₀,hKick⟩ := rareReturn_closing_opening_joint_strength A S hδ hM hN n
  refine ⟨fun L => C*G L, radialSubpower_mul (radialSubpower_const _) hG,
    fun L => mul_nonneg hC (hG₀ L), ?_⟩
  filter_upwards [hKick, opening_band_edge_eventually (c := c) hδ hM hd,
    eventually_ge_atTop (1 : ℝ)] with L hKickL hEdge hL
  intro B hx f hf hfBand hfN g opening hOpening b hb r
  have hL₀ := zero_lt_one.trans_le hL
  obtain ⟨hg,hgBand,_⟩ := scaled_annular_label hL₀ hf hfBand hfN
  obtain ⟨α,z,hz,hzN⟩ := hKickL B hf hfBand hfN hb
  have hAmp : (L*b) • dilate L f = (b : ℂ) • g := by
    change ((L*b : ℝ) : ℂ) • dilate L f = (b : ℂ) • ((L : ℂ) • dilate L f)
    rw [Complex.ofReal_mul, smul_smul, mul_comm (L : ℂ)]
  rw [hAmp] at hz
  let v := A.W S B ((b : ℂ) • g) S.vac - α • S.vac
  have hRead : (S.scaling L).symm v =
      (S.scaling L).symm (A.W S B ((b : ℂ) • g) S.vac)-α • S.vac := by
    have hVac := (S.scaling L).symm_apply_eq.mpr (S.scaling_vac hL₀).symm
    simp only [v, map_sub, map_smul, hVac]
  rw [← hRead] at hz
  have hz' : Graph ((S.jointEnergy c.hbar 1).power n) ((x.F.scaling L).symm v) z :=
    by rwa [hF]
  obtain ⟨u,hu,huN⟩ := (rareReturn_reached_registration_joint_moments S hF hL₀
    (Nat.cast_nonneg n) le_rfl le_rfl (Nat.cast_nonneg n) (R := 0) hz').1
  rw [hF] at hu
  obtain ⟨p,hp,hpN⟩ := closing_zero_center_graph S n hu
  obtain ⟨a,ha,haN⟩ := rareReturn_closing_tail_of_centered_power c S hL₀ hd
    (show 0 ≤ L*d/2 by positivity) (show k ≤ n by dsimp [n]; omega) hp
  change ‖a‖ ≤ C/L^n*‖p‖ at haN
  change Graph ((S.fock c.hbar).energy.power k)
    ((S.fock c.hbar).energy.P (Ioi d) (S.scaling L ((S.scaling L).symm v))) a at ha
  rw [LinearIsometryEquiv.apply_symm_apply] at ha
  rw [← hF] at ha
  have hTail := closing_firstKick_tail_eq hAssigned w A S B hF hx hδ hM hL₀ hd
    hg hgBand hOpening hEdge b α
  refine ⟨a, by rw [hTail]; exact ha, ?_⟩
  have hLk : 1 ≤ L^k := one_le_pow₀ hL
  calc
    ‖a‖ ≤ C/L^n*‖p‖ := haN
    _ ≤ C/L^n*(G L*(L*|b|)) := mul_le_mul_of_nonneg_left
      (hpN.trans (huN.trans hzN)) (by positivity)
    _ = ((C*G L)/L^j*|b|)/L^k := by
      dsimp only [n]
      rw [pow_succ, pow_add]
      field_simp [hL₀.ne']
    _ ≤ _ := div_le_self (by positivity [hG₀ L]) hLk

set_option maxHeartbeats 1000000 in
/-- The higher-strength range uses centered energy moments with the
ordinary displacement's exact energy mean. A fixed small count threshold
places that mean below half the laboratory floor. -/
theorem rareReturn_closing_firstKick_tail_large {factors : Factors x}
    (hAssigned : Assigned x factors) (w : Field x) (A : Shear c) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (k j : ℕ)
    {δ M N d : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hN : 0 ≤ N) (hd : 0 < d) :
    let η := min 1 (d/(2*(1+c.hbar*M*N^2)))
    ∃ G : ℝ → ℝ, subpower atTop id G 0 ∧ (∀ L, 0 ≤ G L) ∧ ∀ᶠ L in atTop,
      ∀ (B : WhiteBasis) (_hx : x.θ.boundary = A.boundary S B)
        {f : Amp}, Amplitude f →
        (∀ a, ¬(δ ≤ ‖a‖ ∧ ‖a‖ ≤ M) → f a = 0) → normAmp f ≤ N →
        let g := L • dilate L f
        ∀ {opening : x.H.E},
          HasDerivAt (fun b : ℝ => A.W S B ((b : ℂ) • g) S.vac) opening 0 →
          ∀ {b : ℝ}, L*b^2 ≤ η → 1 ≤ |L*b| →
          let r := A.W S B ((b : ℂ) • g) S.vac - S.vac - (b : ℂ) • opening
          x.F.energy.graphBound k (x.F.energy.P (Ioi d) r) (G L/L^j*|b|) := by
  intro η
  let l := k+j+1
  let n := 2*l
  have hkn : k ≤ n := by dsimp [n,l]; omega
  let C := (2*(1+d⁻¹))^k * (2/d)^(n-k)
  have hC : 0 ≤ C := by unfold C; positivity
  let W := (1+M)^n * (1+δ^(-3/4 : ℝ))
  have hW : 0 ≤ W := by unfold W; positivity
  obtain ⟨J,hJ,hDisplaced⟩ := rareReturn_closing_displaced_annular_centered_power S c.quantum n
  let K := 2+J*(c.hbar*M*W*N)
  have hK : 0 ≤ K := by unfold K; positivity [c.quantum.le]
  obtain ⟨G,hG,hKick⟩ := rareReturn_closing_centered_firstKick_graph A S n hδ hM
    (show 0 ≤ 2*N by positivity)
  have hG' : subpower atTop id (fun L => |G L|) 0 := by
    intro ε hε
    simpa only [abs_abs] using hG ε hε
  let G' (L : ℝ) := C*K^n*|G L|
  refine ⟨G', radialSubpower_mul (radialSubpower_const _) hG',
    fun L => by unfold G'; positivity, ?_⟩
  filter_upwards [hKick, opening_band_edge_eventually (c := c) hδ hM hd,
    eventually_ge_atTop (1 : ℝ)] with L hKickL hEdge hL
  intro B hx f hf hfBand hfN g opening hOpening b hb hLarge r
  have hL₀ := zero_lt_one.trans_le hL
  have hb₁ : L*b^2 ≤ 1 := hb.trans (min_le_left _ _)
  obtain ⟨hg,hgBand,hgN⟩ := scaled_annular_label hL₀ hf hfBand hfN
  let p := ((L*b : ℝ) : ℂ) • f
  have hp : Amplitude p := amplitude_smul _ hf
  have hpBand : ∀ᵐ a ∂volume, ¬(δ ≤ ‖a‖ ∧ ‖a‖ ≤ M) → p a = 0 :=
    ae_of_all _ fun a ha => by simp [p, hfBand a ha]
  have hpN : normAmp p ≤ (L*|b|)*N := by
    rw [← ampLp_norm hp, show p = ((L*b : ℝ) : ℂ) • f from rfl,
      ampLp_smul _ hf, norm_smul, Complex.norm_real, Real.norm_eq_abs, ampLp_norm hf,
      abs_mul, abs_of_pos hL₀]
    gcongr
  have hpL : dilate L p = (b : ℂ) • g := by
    change dilate L (((L*b : ℝ) : ℂ) • f) = (b : ℂ) • ((L : ℂ) • dilate L f)
    rw [dilate_smul_amp, Complex.ofReal_mul, smul_smul, mul_comm (L : ℂ)]
  let r₀ := A.W S B ((b : ℂ) • g) S.vac
  let v := (S.scaling L).symm (S.displacement (-((b : ℂ) • g)) r₀)
  have hRead : S.scaling L (S.displacement p v) = r₀ := by
    rw [S.scaling_displacement hL₀ hp, hpL, show S.scaling L v =
      S.displacement (-((b : ℂ) • g)) r₀ from (S.scaling L).apply_symm_apply _]
    exact S.displacement_inv (amplitude_smul _ hg) r₀
  have hShift : ‖shift g‖ ≤ L*(2*N) := (shift_bound hg).trans (by linarith only [hgN])
  obtain ⟨z,hz,hzN⟩ := hKickL B hg (shift_support hg hgBand) hShift b hb₁
    (closing_nonlinear_vac_graph S c.hbar n)
  rw [S.scaling_vac hL₀] at hz
  rw [S.vac_norm, mul_one] at hzN
  change Graph ((S.fock c.hbar).energy.power n) v z at hz
  let a := (pairAmp p (weightAmp (fun k => c.hbar*‖k‖) p)).re
  obtain ⟨ha, y, hy, hyN⟩ := hDisplaced hδ hM hp hpBand hz
  change |a| ≤ c.hbar*M*(normAmp p)^2 at ha
  have hCoef : 0 ≤ c.hbar*M*N^2 := by positivity [c.quantum.le]
  have hη : (L*b^2)*(c.hbar*M*N^2) ≤ d/2 := by
    have h₀ := (le_div_iff₀ (by positivity : 0 < 2*(1+c.hbar*M*N^2))).mp
      (hb.trans (min_le_right _ _))
    have h₁ : 0 ≤ L*b^2 := by positivity
    nlinarith only [h₀, h₁]
  have hFloor : a ≤ L*d/2 := by
    calc
      a ≤ |a| := le_abs_self _
      _ ≤ c.hbar*M*(normAmp p)^2 := ha
      _ ≤ c.hbar*M*((L*|b|)*N)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hpN _) (by positivity [c.quantum.le])
      _ = L*((L*b^2)*(c.hbar*M*N^2)) := by rw [mul_pow, mul_pow, sq_abs]; ring
      _ ≤ L*d/2 := (mul_le_mul_of_nonneg_left hη hL₀.le).trans_eq (by ring)
  obtain ⟨u,hu,huN⟩ := rareReturn_closing_tail_of_centered_power c S hL₀ hd hFloor hkn hy
  rw [hRead, ← hF] at hu
  have hTail := closing_firstKick_tail_eq hAssigned w A S B hF hx hδ hM hL₀ hd
    hg hgBand hOpening hEdge b 0
  simp only [zero_smul, sub_zero] at hTail
  refine ⟨u, by rw [hTail]; exact hu, ?_⟩
  have hRoot : 1 ≤ Real.sqrt L := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hL
  have hBroot : Real.sqrt L*|b| ≤ 1 := by
    have he : (Real.sqrt L*|b|)^2 = L*b^2 := by rw [mul_pow, Real.sq_sqrt hL₀.le, sq_abs]
    exact (sq_le_sq₀ (by positivity) zero_le_one).mp (by simpa only [he, one_pow] using hb₁)
  have hP : normAmp p ≤ Real.sqrt L*N := by
    have he := mul_le_mul_of_nonneg_left hBroot (Real.sqrt_nonneg L)
    rw [← mul_assoc, ← pow_two, Real.sq_sqrt hL₀.le, mul_one] at he
    exact hpN.trans (mul_le_mul_of_nonneg_right he hN)
  have hCoef' : 0 ≤ c.hbar*M*W := by positivity [c.quantum.le]
  have hY : ‖y‖ ≤ (K*Real.sqrt L)^n * |G L| := by
    have he : 2+J*(c.hbar*M*W*normAmp p) ≤ K*Real.sqrt L := by
      dsimp only [K]
      calc
        _ ≤ 2 + J*(c.hbar*M*W*(Real.sqrt L*N)) := by gcongr
        _ ≤ 2*Real.sqrt L + J*(c.hbar*M*W*(Real.sqrt L*N)) := by
          have hTwo := mul_le_mul_of_nonneg_left hRoot (by norm_num : (0 : ℝ) ≤ 2)
          rw [mul_one] at hTwo
          exact add_le_add hTwo le_rfl
        _ = _ := by ring
    have hBase : 0 ≤ 2+J*(c.hbar*M*W*normAmp p) :=
      add_nonneg (by norm_num) (mul_nonneg hJ.le (mul_nonneg hCoef' (Real.sqrt_nonneg _)))
    exact hyN.trans (mul_le_mul (pow_le_pow_left₀ hBase he n)
      (hzN.trans (le_abs_self _)) (norm_nonneg _) (by positivity))
  have hPower : (Real.sqrt L)^n = L^l := by
    dsimp only [n]
    rw [pow_mul, Real.sq_sqrt hL₀.le]
  have hLarge' : 1/L ≤ |b| := by
    apply (div_le_iff₀ hL₀).mpr
    rw [abs_mul, abs_of_pos hL₀, mul_comm L] at hLarge
    exact hLarge
  change ‖u‖ ≤ C/L^n*‖y‖ at huN
  calc
    ‖u‖ ≤ C/L^n*‖y‖ := huN
    _ ≤ C/L^n*((K*Real.sqrt L)^n*|G L|) := mul_le_mul_of_nonneg_left hY (by positivity)
    _ = (G' L/L^j)/L^k*(1/L) := by
      rw [mul_pow K (Real.sqrt L) n, hPower]
      have he : L^n = L^l*L^l := by
        rw [show n = l+l by dsimp only [n]; omega, pow_add]
      have he' : L^l = L^k*L^j*L := by
        dsimp only [l]
        rw [pow_succ, pow_add L k j]
      rw [he, he']
      dsimp only [G']
      field_simp [hL₀.ne']
    _ ≤ G' L/L^j*|b| := by
      exact mul_le_mul (div_le_self (by unfold G'; positivity) (one_le_pow₀ hL)) hLarge'
        (by positivity) (by unfold G'; positivity)

/-- The complete small-count window, including arbitrarily small or zero
signed strengths. The threshold is fixed by the physical floor. -/
theorem rareReturn_closing_firstKick_tail {factors : Factors x}
    (hAssigned : Assigned x factors) (w : Field x) (A : Shear c) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (k j : ℕ)
    {δ M N d : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hN : 0 ≤ N) (hd : 0 < d) :
    let η := min 1 (d/(2*(1+c.hbar*M*N^2)))
    ∃ G : ℝ → ℝ, subpower atTop id G 0 ∧ ∀ᶠ L in atTop,
      ∀ (B : WhiteBasis) (_hx : x.θ.boundary = A.boundary S B)
        {f : Amp}, Amplitude f →
        (∀ a, ¬(δ ≤ ‖a‖ ∧ ‖a‖ ≤ M) → f a = 0) → normAmp f ≤ N →
        let g := L • dilate L f
        ∀ {opening : x.H.E},
          HasDerivAt (fun b : ℝ => A.W S B ((b : ℂ) • g) S.vac) opening 0 →
          ∀ {b : ℝ}, L*b^2 ≤ η →
          let r := A.W S B ((b : ℂ) • g) S.vac - S.vac - (b : ℂ) • opening
          x.F.energy.graphBound k (x.F.energy.P (Ioi d) r) (G L/L^j*|b|) := by
  intro η
  obtain ⟨G,hG,hG₀,hSmall⟩ := rareReturn_closing_firstKick_tail_small hAssigned w A S hF k j hδ hM hN hd
  obtain ⟨F,hF',hF₀,hLarge⟩ := rareReturn_closing_firstKick_tail_large hAssigned w A S hF k j hδ hM hN hd
  refine ⟨fun L => G L+F L, freePrice_add hG hF', ?_⟩
  filter_upwards [hSmall,hLarge,eventually_ge_atTop (1 : ℝ)] with L hSmall hLarge hL
  intro B hx f hf hBand hN g opening hOpen b hb r
  have hPos : 0 < L := zero_lt_one.trans_le hL
  by_cases h : |L*b| ≤ 1
  · obtain ⟨z,hz,hzN⟩ := hSmall B hx hf hBand hN hOpen h
    refine ⟨z,hz,hzN.trans ?_⟩
    gcongr
    exact le_add_of_nonneg_right (hF₀ L)
  · obtain ⟨z,hz,hzN⟩ := hLarge B hx hf hBand hN hOpen hb (le_of_lt (lt_of_not_ge h))
    refine ⟨z,hz,hzN.trans ?_⟩
    gcongr
    exact le_add_of_nonneg_left (hG₀ L)

end QG.Scalar.Fields
