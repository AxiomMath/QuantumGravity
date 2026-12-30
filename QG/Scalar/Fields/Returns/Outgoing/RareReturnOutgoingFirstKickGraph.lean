import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingNormalizedWord
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingCenteredPowers
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount

/-! All ordinary energy graph orders on the full first-kicked incident
column after the exact opening displacement is removed. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Recognition Boson QG.Spectral
open private closing_nonlinear_lab_inputs
  from QG.Scalar.Fields.Returns.Closing.RareReturnClosingNonlinearQuadratic
open private shift_support from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
open private outgoing_bounded_counts_small outgoing_subpower_of_comp
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingIdealWord
open private freePrice_add freePrice_nat
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrices
open private radial_shear_ceiling_subpower from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialOpening
open private radialSubpower_const radialSubpower_mul radialSubpower_rpow
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private positivePower_of_upper_support from QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice
open private rareReturn_spectral_compl from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialSpectralTail

variable {c : Constants} {x : Realized c}

/-- The laboratory opening displacement, including the exact Wick drift. -/
def rareReturnOutgoingFirstKickCentre (A : Shear c) (f : Amp) (L b : ℝ) : Amp :=
  let a := (L*b) • dilate L f
  a + configuration ((A.form (shift a)).drift (-1/c.hbar))

/-- The unitary sending the centred comoving first-kick vector to the
cut coordinates of the installed wait. -/
def rareReturnOutgoingFirstKickFrame (A : Shear c) (S : Sectors x.H)
    (f : Amp) (L b : ℝ) : Unitary x.H x.H :=
  (x.F.scaling L).trans (S.displacement (rareReturnOutgoingFirstKickCentre A f L b))

private theorem first_kick_factor (A : Shear c) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (B : WhiteBasis) {L : ℝ} (hL : 0 < L)
    {f : Amp} (hf : Amplitude f) (b : ℝ) (v : x.H.E) :
    let g := L • dilate L f
    let τ := -1/c.hbar
    let P := ((A.form (shift ((τ : ℂ) • g))).quadraticPart).pullback (dilationFrame hL)
    let a := (L*b) • dilate L f
    let M := A.form (shift a)
    let φ := wave τ M.r * ordinaryPhase a (configuration (M.drift τ))
    ‖φ‖ = 1 ∧
      (rareReturnOutgoingFirstKickFrame (x := x) A S f L b).symm
        (rareReturnOutgoingClosingInput A S B f L b v) =
      φ • P.action S B b ((x.F.scaling L).symm (x.J.symm (x.F.scaling L v))) := by
  intro g τ P a M φ
  let V := S.scaling L
  let w := V.symm (x.J.symm (V v))
  have ha : Amplitude a := line_valid (dilate_valid hL hf) _
  have hg : Amplitude g := line_valid (dilate_valid hL hf) _
  have hLabel : a = (b : ℂ) • g := by
    change ((↑(L*b) : ℂ) • dilate L f) = (b : ℂ) • ((L : ℂ) • dilate L f)
    rw [Complex.ofReal_mul, smul_smul, mul_comm (L : ℂ) (b : ℂ)]
  have hCov := WickForm.action_dilation S B hL P
    (A.form (shift ((τ : ℂ) • g))).quadraticPart (fun _ _ => rfl) (fun _ => rfl) rfl b w
  rw [A.wick_quadratic_smul S B hg, mul_comm b τ, ← A.wick_quadratic_smul S B hg b τ,
    ← hLabel] at hCov
  constructor
  · dsimp only [φ]
    simp [waveNorm, ordinaryPhase, Complex.norm_exp, Complex.mul_re]
  · apply (rareReturnOutgoingFirstKickFrame (x := x) A S f L b).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    simp only [rareReturnOutgoingFirstKickFrame, rareReturnOutgoingClosingInput, hF,
      LinearIsometryEquiv.trans_apply, map_smul]
    change A.W S B a (x.J.symm (V v)) =
      φ • S.displacement (a + configuration (M.drift τ)) (V (P.action S B b w))
    have hw : V w = x.J.symm (V v) := V.apply_symm_apply _
    rw [← hw, hCov, A.W_apply, Shear.twist, WickForm.action_split, map_smul,
      Sectors.M, S.displacement_mul ha (config_valid _), smul_smul]

private theorem first_kick_annular_price (C : ℕ → ℝ) (m : ℕ) {δ M : ℝ}
    (hδ : 0 < δ) (hM : 0 ≤ M) (N : ℝ) :
    let H L := rareReturn_annularLog δ L
    let r L := δ/(2*H L)
    let R L := 2*(1+M)*H L
    subpower atTop id (fun L => C m * ((1+R L)^(m+1) * (1+(r L)^(-1/2 : ℝ)))^2 *
      Real.sqrt ((4*Real.pi/3)*(R L+1)^3)*R L / Real.sqrt ((r L)^3) * N) 0 := by
  intro H r R
  have hH₁ (L : ℝ) : 1 ≤ H L := le_max_left _ _
  have hH₀ (L : ℝ) : 0 ≤ H L := zero_le_one.trans (hH₁ L)
  have hH : subpower atTop id H 0 := by
    have h := radial_shear_ceiling_subpower (B := 1) (by norm_num) hδ
    change subpower atTop id (fun L => max 1 (1 * H L)) 0 at h
    simpa only [one_mul, max_eq_right (hH₁ _)] using h
  have hr₀ (L : ℝ) : 0 ≤ r L := by dsimp only [r]; positivity [hH₀ L]
  have hR₀ (L : ℝ) : 0 ≤ R L := by dsimp only [R]; positivity [hH₀ L]
  have hR : subpower atTop id R 0 := radialSubpower_mul (radialSubpower_const _) hH
  have hR₁ : subpower atTop id (fun L => 1 + R L) 0 := freePrice_add (radialSubpower_const 1) hR
  have hInv (p : ℝ) (hp : 0 ≤ p) : subpower atTop id (fun L => (r L)^(-p)) 0 := by
    have he (L : ℝ) : (r L)^(-p) = ((2/δ)*H L)^p := by
      rw [Real.rpow_neg_eq_inv_rpow]
      congr 1
      dsimp only [r]
      rw [inv_div]
      ring
    simp only [he]
    exact radialSubpower_rpow hp (radialSubpower_mul (radialSubpower_const _) hH)
      (Eventually.of_forall fun L => by positivity [hH₀ L])
  have hA : subpower atTop id (fun L => 1 + (r L)^(-1/2 : ℝ)) 0 :=
    freePrice_add (radialSubpower_const 1) (by simpa only [neg_div] using hInv (1/2) (by norm_num))
  have hBall : subpower atTop id (fun L => Real.sqrt ((4*Real.pi/3) * (R L+1)^3)) 0 := by
    simp only [Real.sqrt_eq_rpow, add_comm (R _) 1]
    exact radialSubpower_rpow (by norm_num)
      (radialSubpower_mul (radialSubpower_const _)
        (freePrice_nat hR₁ (fun L => by positivity [hR₀ L]) 3))
      (Eventually.of_forall fun L => by positivity [hR₀ L, Real.pi_pos])
  have hDiv : subpower atTop id (fun L => (Real.sqrt ((r L)^3))⁻¹) 0 := by
    have he (L : ℝ) : (Real.sqrt ((r L)^3))⁻¹ = (r L)^(-(3/2) : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (r L), ← Real.rpow_mul (hr₀ L),
        Real.rpow_neg (hr₀ L)]
      congr 2
      norm_num
    simpa only [he] using hInv (3/2) (by norm_num)
  simp only [div_eq_mul_inv]
  have hSq := freePrice_nat
    (radialSubpower_mul (freePrice_nat hR₁ (fun L => by positivity [hR₀ L]) (m+1)) hA)
    (fun L => by positivity [hR₀ L, hr₀ L]) 2
  exact radialSubpower_mul (radialSubpower_mul (radialSubpower_mul
    (radialSubpower_mul (radialSubpower_mul (radialSubpower_const _) hSq) hBall) hR) hDiv)
    (radialSubpower_const _)

set_option maxHeartbeats 1000000 in
/-- An arbitrary incident graph is preserved at every integer order
through the full opening, in the exact moving frame. The required
input graph is that of the registered cut entrance. -/
theorem rareReturn_outgoing_first_kick_centered_power (A : Shear c) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (B : WhiteBasis) {f : Amp} (hf : Annular f)
    (L b : ℕ → ℝ) (hL : Tendsto L atTop atTop) (hb : BoundedCounts L b) (m : ℕ) :
    ∀ᶠ n in atTop, ∀ v z : x.H.E,
      Graph (x.F.energy.power m) ((x.F.scaling (L n)).symm (x.J.symm (x.F.scaling (L n) v))) z →
      x.F.energy.graphBound m
        ((rareReturnOutgoingFirstKickFrame A S f (L n) (b n)).symm
          (rareReturnOutgoingClosingInput A S B f (L n) (b n) v))
        (Real.exp 1 * ‖z‖) := by
  obtain ⟨δ, M, hδ, hδM, hfSupp⟩ := hf.2.2
  have hM := (hδ.trans hδM).le
  obtain ⟨C, hC, hControl⟩ := rareReturn_annular_quadratic_graphControl A S hδ hM
  obtain ⟨K, hK⟩ := hb
  let K₀ := max K 0
  let τ := -1/c.hbar
  let N := 2*normAmp f
  let H l := rareReturn_annularLog δ l
  let r l := δ/(2*H l)
  let R l := 2*(1+M)*H l
  let cost l (k : ℕ) := C k * ((1+R l)^(k+1) * (1+(r l)^(-1/2 : ℝ)))^2 *
    Real.sqrt ((4*Real.pi/3)*(R l+1)^3)*R l / Real.sqrt ((r l)^3)
  let D l := cost l m * (|τ| *N)
  have hD : subpower atTop L (fun n => D (L n)) 0 :=
    outgoing_subpower_of_comp hL (first_kick_annular_price C m hδ hM (|τ| *N))
  have hK₀ (n : ℕ) : countScale L b n ≤ K₀ := (hK n).trans (le_max_left _ _)
  filter_upwards [hL.eventually (eventually_gt_atTop (0 : ℝ)),
    outgoing_bounded_counts_small hL (le_max_right K 0) hK₀ hD] with n hn hSmall
  intro v z hz
  let l := L n
  let g := l • dilate l f
  let U := dilationFrame hn
  let P := ((A.form (shift ((τ : ℂ) • g))).quadraticPart).pullback U
  let Cg k := cost l k / l * ‖shift ((τ : ℂ) • g)‖
  obtain ⟨hg, _, hgs, _, hNg, _⟩ := closing_nonlinear_lab_inputs hf.1 hfSupp 0 hn
  have hSupp : ∀ᵐ k ∂volume, ¬(δ/l ≤ ‖k‖ ∧ ‖k‖ ≤ M/l) →
      frameRep (shift ((τ : ℂ) • g)) k = 0 := by
    apply shift_support (line_valid hg τ)
    intro k hk
    simp only [Pi.smul_apply, hgs k hk, smul_zero]
  have hP : P.GraphControl S B (S.fock c.hbar).energy Cg := by
    convert hControl hn (shift ((τ : ℂ) • g)) B hSupp using 2
    dsimp only [Cg, cost, r, R, H]
    ring
  have hH : 0 < H l := zero_lt_one.trans_le (le_max_left _ _)
  have hr : 0 < r l := by dsimp only [r]; positivity
  have hR : 0 ≤ R l := by dsimp only [R]; positivity
  have hCost : 0 ≤ cost l m := by dsimp only [cost]; positivity [hC m]
  have hBound : Cg m ≤ D l := by
    dsimp only [Cg]
    rw [shift_smul τ hg, norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ cost l m / l * (|τ| *(l*N)) := by gcongr
      _ = D l := by dsimp only [D]; field_simp [show l ≠ 0 from hn.ne']
  have hDate : Cg m * |b n| ≤ 1 := by
    calc
      _ ≤ |b n| * |D l| := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (hBound.trans (le_abs_self _)) (abs_nonneg _)
      _ ≤ 1 := hSmall
  obtain ⟨hφ, hFact⟩ := first_kick_factor A S hF B hn hf.1 (b n) v
  rw [hF] at hz hFact ⊢
  obtain ⟨y, hy, hyn⟩ := hP.action_bound (S.energyScale c.quantum).nonnegative m (b n) hz
  rw [hFact]
  let φ := wave τ (A.form (shift ((l*b n) • dilate l f))).r *
    ordinaryPhase ((l*b n) • dilate l f)
      (configuration ((A.form (shift ((l*b n) • dilate l f))).drift τ))
  refine ⟨φ • y, graphMem.mpr (((S.fock c.hbar).energy.power m).graph.smul_mem φ
      (graphMem.mp hy)), ?_⟩
  change ‖φ‖ = 1 at hφ
  rw [norm_smul, hφ, one_mul]
  exact hyn.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hDate) (norm_nonneg _))

/-- A laboratory interval fixed by the installed entrance map gives
exact readback on every dyad whose scaled ceiling fits in the interval. -/
theorem rareReturn_outgoing_first_kick_entry_of_low_fix (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {l R cap d : ℝ} (hl : 0 < l)
    (hCeil : (2*R-1)/l ≤ d) {v : x.H.E} (hv : rareReturnOutgoingBand x.F.energy v R cap)
    (hFix : ∀ u, boundedEnergy x d u → x.J u = u) :
    (x.F.scaling l).symm (x.J.symm (x.F.scaling l v)) = v := by
  let V := x.F.scaling l
  let E := x.F.energy
  have hSupport : ∀ᵐ e ∂E.law v, e ∈ Iic (2*R-1) :=
    hv.mono fun e he => show e ≤ 2*R-1 by linarith [he.2.1]
  have hZero : E.law v (Ioi (2*R-1)) = 0 := by
    rw [← compl_Iic]
    exact ae_iff.mp hSupport
  have hProj : E.P (Iic (2*R-1)) v = v := by
    have h := rareReturn_spectral_compl E (2*R-1) v
    rw [(lawZero E measurableSet_Ioi v).mp hZero, add_zero] at h
    exact h
  have hLow := rareReturn_reached_comoving_cap S hF hl (2*R-1) (V v)
  change V (E.P (Iic (2*R-1)) (V.symm (V v))) = E.P (Iic ((2*R-1)/l)) (V v) at hLow
  rw [V.symm_apply_apply, hProj] at hLow
  have hSupportLab : boundedEnergy x d (V v) := by
    change E.P (Iic d) (V v) = V v
    rw [hLow, show E.P (Iic d) (E.P (Iic ((2*R-1)/l)) (V v)) =
      (E.P (Iic d) * E.P (Iic ((2*R-1)/l))) (V v) from rfl,
      ← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_eq_right.mpr (Iic_subset_Iic.mpr hCeil)]
  rw [x.J.symm_apply_eq.mpr (hFix _ hSupportLab).symm, LinearIsometryEquiv.symm_apply_apply]

/-- A scale-uniform graph price for the exact first-kicked column in its
moving coordinates, given the cut-entrance graph price on the same band. -/
theorem rareReturn_outgoing_first_kick_centered_dyad (A : Shear c) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (B : WhiteBasis) {f : Amp} (hf : Annular f)
    (L b : ℕ → ℝ) (hL : Tendsto L atTop atTop) (hb : BoundedCounts L b) (m : ℕ)
    {J : ℕ → ℝ}
    (hEntry : ∀ᶠ n in atTop, ∀ j : ℕ, (2 : ℝ)^j ≤ (L n)^(1/100 : ℝ) → ∀ v,
      rareReturnOutgoingBand x.F.energy v ((2 : ℝ)^j) ((L n)^(9/10 : ℝ)) →
      x.F.energy.graphBound m ((x.F.scaling (L n)).symm (x.J.symm (x.F.scaling (L n) v)))
        (|J n| * ((2 : ℝ)^j)^m * ‖v‖)) :
    ∀ᶠ n in atTop, ∀ j : ℕ, (2 : ℝ)^j ≤ (L n)^(1/100 : ℝ) → ∀ v,
      rareReturnOutgoingBand x.F.energy v ((2 : ℝ)^j) ((L n)^(9/10 : ℝ)) →
      x.F.energy.graphBound m
        ((rareReturnOutgoingFirstKickFrame A S f (L n) (b n)).symm
          (rareReturnOutgoingClosingInput A S B f (L n) (b n) v))
        (Real.exp 1 * |J n| * ((2 : ℝ)^j)^m * ‖v‖) := by
  filter_upwards [hEntry, rareReturn_outgoing_first_kick_centered_power A S hF B hf L b hL hb m]
    with n hEntry hKick
  intro j hj v hv
  obtain ⟨z, hz, hzn⟩ := hEntry j hj v hv
  obtain ⟨y, hy, hyn⟩ := hKick v z hz
  refine ⟨y, hy, hyn.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left hzn (Real.exp_nonneg _)).trans_eq (by ring)

/-- On retained dyads a fixed positive laboratory identity interval for
the entrance map supplies all of its scaled ordinary energy graphs. -/
theorem rareReturn_outgoing_first_kick_entry_dyad_of_low_fix (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    {d : ℝ} (hd : 0 < d) (hFix : ∀ u, boundedEnergy x d u → x.J u = u) (m : ℕ) :
    ∀ᶠ n in atTop, ∀ j : ℕ, (2 : ℝ)^j ≤ (L n)^(1/100 : ℝ) → ∀ v,
      rareReturnOutgoingBand x.F.energy v ((2 : ℝ)^j) ((L n)^(9/10 : ℝ)) →
      x.F.energy.graphBound m ((x.F.scaling (L n)).symm (x.J.symm (x.F.scaling (L n) v)))
        ((2 : ℝ)^m * ((2 : ℝ)^j)^m * ‖v‖) := by
  have hFloor : Tendsto (fun t : ℝ => 2*t^(-(99/100) : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 99/100)).const_mul 2
  filter_upwards [hL.eventually (eventually_gt_atTop (0 : ℝ)),
    hL.eventually (hFloor.eventually_le_const hd)] with n hn hCeil
  intro j hj v hv
  let R : ℝ := (2 : ℝ)^j
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hSmall : (2*R-1)/L n ≤ d := by
    calc
      _ ≤ (2*(L n)^(1/100 : ℝ))/L n := by gcongr; linarith
      _ = 2*(L n)^(-(99/100) : ℝ) := by
        rw [mul_div_assoc, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn]
        congr 2
        norm_num
      _ ≤ d := hCeil
  rw [rareReturn_outgoing_first_kick_entry_of_low_fix S hF hn hSmall hv hFix]
  have hCap : ∀ᵐ e ∂x.F.energy.law v, e ≤ 2*R-1 :=
    hv.mono fun e he => by linarith [he.2.1]
  obtain ⟨z, hz, hzn⟩ := positivePower_of_upper_support _ (freeOrbit x.F c.quantum).positive
    (Nat.cast_nonneg m) (show 0 ≤ 2*R-1 by linarith) hCap
  refine ⟨z, hz, ?_⟩
  rw [show 1+(2*R-1) = 2*R by ring, Real.rpow_natCast, mul_pow] at hzn
  exact hzn

end QG.Scalar.Fields
