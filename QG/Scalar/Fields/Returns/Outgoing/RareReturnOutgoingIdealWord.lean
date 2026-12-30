import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonIncidentPhase
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingCenteredPowers
import QG.Scalar.Fields.Returns.Closing.RareReturnWickLinear
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingBoundedCounts

/-! The normalized signed ideal closing word on arbitrary incident inputs. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private flight_smul flight_congr from QG.Scalar.Fields.Returns.Closing.RareReturnWickCubicFactor
open private closing_nonlinear_lab_inputs from QG.Scalar.Fields.Returns.Closing.RareReturnClosingNonlinearQuadratic
open private shift_support from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
open private freePrice_add from QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrices
open private radialSubpower_const radialSubpower_mul from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private positivePower_of_upper_support from QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice

/-- The cubic factorization with the explicit incident-independent phase. -/
private theorem outgoing_cubic_factor {H : Hilbert} {c : Constants} (A : Shear c)
    (S : Sectors H) (B : WhiteBasis) (t : ℝ) {g : Amp} (hg : Amplitude g)
    (b : ℝ) (v : H.E) :
    let q := freeFlight t g
    let P := A.form (shift g)
    let Q := A.form (shift q)
    let τ := -1 / c.hbar
    let D := configuration (Q.drift (-τ)) + freeFlight t (configuration (P.drift τ))
    let d := (Q.quadraticPart.translated (shift D)).drift 1
    let phase := rareReturn_closing_incident_phase A t b g
    ‖phase‖ = 1 ∧
      A.W S B (-((b : ℂ) • q)) ((S.fock c.hbar).free t (A.W S B ((b : ℂ) • g) v)) =
        phase • S.displacement (((b^2 : ℝ) : ℂ) • D)
          (S.M (((-τ)*b^3) • d)
            (Q.quadraticPart.action S B ((-τ)*b)
              ((S.fock c.hbar).free t (P.quadraticPart.action S B (τ*b) v)))) := by
  let q := freeFlight t g
  let P := A.form (shift g)
  let Q := A.form (shift q)
  let τ := -1 / c.hbar
  let D := configuration (Q.drift (-τ)) + freeFlight t (configuration (P.drift τ))
  let d := (Q.quadraticPart.translated (shift D)).drift 1
  let Pb := A.form (shift ((b : ℂ) • g))
  let Qb := A.form (shift ((b : ℂ) • q))
  let Db := configuration (Qb.drift (-τ)) + freeFlight t (configuration (Pb.drift τ))
  have hq : Amplitude q := freeFlight_valid t hg
  have hDb : Amplitude Db := amplitude_add (config_valid _) (freeFlight_valid t (config_valid _))
  have hD : Amplitude D := amplitude_add (config_valid _) (freeFlight_valid t (config_valid _))
  obtain ⟨hphase, hEq⟩ := rareReturn_closing_incident_phase_free_word A S B t b hg v
  rw [flight_smul] at hEq
  refine ⟨hphase, ?_⟩
  have ha : configuration (Qb.drift (-τ)) =ᵐ[volume]
      ((b^2 : ℝ) : ℂ) • configuration (Q.drift (-τ)) := by
    simpa only [Qb, Q, A.wick_drift_smul hq] using
      (config_smul (b^2) (Q.drift (-τ)))
  have hb : freeFlight t (configuration (Pb.drift τ)) =ᵐ[volume]
      ((b^2 : ℝ) : ℂ) • freeFlight t (configuration (P.drift τ)) := by
    rw [← flight_smul]
    apply flight_congr
    simpa only [Pb, P, A.wick_drift_smul hg] using
      (config_smul (b^2) (P.drift τ))
  have hDbD : Db =ᵐ[volume] ((b^2 : ℝ) : ℂ) • D := by
    simpa only [Db, D, smul_add] using ha.add hb
  have hShift : shift Db = b^2 • shift D := by
    rw [← shift_smul (b^2) hD]
    apply ext_inner_left ℝ
    intro u
    rw [shift_inner u hDb, shift_inner u (amplitude_smul _ hD),
      realFrame_pair_congr EventuallyEq.rfl hDbD]
  have hCubic (y : H.E) :
      (Qb.quadraticPart.translated (shift Db)).withoutScalar.action S B (-τ) y =
        S.M (((-τ)*b^3) • d) (Q.quadraticPart.action S B ((-τ)*b) y) := by
    rw [hShift]
    exact A.centered_quadratic_translate_smul S B hq (shift D) b (-τ) y
  have hQuad (y : H.E) : Pb.quadraticPart.action S B τ y =
      P.quadraticPart.action S B (τ*b) y := A.wick_quadratic_smul S B hg b τ y
  have hDispl (y : H.E) : S.displacement Db y = S.displacement (((b^2 : ℝ) : ℂ) • D) y :=
    DFunLike.congr_fun (S.displacement_congr hDb (amplitude_smul _ hD) hDbD) y
  change _ = _ • S.displacement Db
      ((Qb.quadraticPart.translated (shift Db)).withoutScalar.action S B (-τ)
        ((S.fock c.hbar).free t (Pb.quadraticPart.action S B τ v))) at hEq
  rwa [hDispl, hCubic, hQuad] at hEq

private theorem outgoing_ideal_quadratics {H : Hilbert} (S : Sectors H) (B : WhiteBasis)
    {h : ℝ} (hh : 0 < h) (P Q : WickForm) (K₁ K₂ : ℕ → ℝ)
    (hP : P.GraphControl S B (S.fock h).energy K₁)
    (hQ : Q.GraphControl S B (S.fock h).energy K₂)
    {D : ℝ} (h₁ : ∀ m ≤ 1, K₁ m ≤ D) (h₂ : ∀ m ≤ 1, K₂ m ≤ D)
    (T b : ℝ) {v z : H.E} (hz : Graph ((S.fock h).energy.power 1) v z) :
    let F := S.fock h
    let w := Q.action S B b (F.free T (P.action S B b v))
    F.energy.graphBound 1 w (Real.exp (2*D* |b|)*‖z‖) ∧
      ‖w-F.free T v‖ ≤ 2 * |b| * Real.exp (D* |b|) * D * ‖z‖ := by
  intro F w
  let U := translations F.charge h (-T, 0)
  have hU (y : H.E) : U y = F.free T y := translations_time F T y
  have hE := (S.energyScale hh).nonnegative
  have hFree {u y : H.E} (hy : Graph (F.energy.power 1) u y) :
      Graph (F.energy.power 1) (F.free T u) (F.free T y) :=
    boundedPreserves (powerMeas 1) (forwardBB h T) hy
  have hExp {K : ℝ} (hK : K ≤ D) : Real.exp (K* |b|) ≤ Real.exp (D* |b|) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hK (abs_nonneg _))
  constructor
  · obtain ⟨a, ha, hna⟩ := hP.action_bound hE 1 b (by simpa only [Nat.cast_one] using hz)
    simp only [Nat.cast_one] at ha
    obtain ⟨y, hy, hyn⟩ := hQ.action_bound hE 1 b
      (by simpa only [Nat.cast_one] using hFree ha)
    simp only [Nat.cast_one] at hy
    refine ⟨y, hy, ?_⟩
    rw [← hU, U.norm_map] at hyn
    calc
      ‖y‖ ≤ Real.exp (K₂ 1* |b|) * ‖a‖ := hyn
      _ ≤ Real.exp (D* |b|) * (Real.exp (D* |b|) * ‖z‖) :=
        mul_le_mul (hExp (h₂ 1 le_rfl))
          (hna.trans (mul_le_mul_of_nonneg_right (hExp (h₁ 1 le_rfl)) (norm_nonneg _)))
          (norm_nonneg _) (Real.exp_nonneg _)
      _ = _ := by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  · obtain ⟨a, ha, han⟩ := hP.action_sub_bound hE 0 b (by simpa only [zero_add, Nat.cast_one] using hz)
    obtain ⟨y, hy, hyn⟩ := hQ.action_sub_bound hE 0 b
      (by simpa only [zero_add, Nat.cast_one] using hFree hz)
    rw [Nat.cast_zero, powerZero] at ha hy
    rw [← ha] at han
    rw [← hy, ← hU z, U.norm_map] at hyn
    let P₀ := P.action S B b
    let Q₀ := Q.action S B b
    have he : w - F.free T v = Q₀ (U (P₀ v - v)) + (Q₀ (U v) - U v) := by
      dsimp only [w, P₀, Q₀]
      rw [map_sub, map_sub, hU, hU]
      abel
    have hPrice {K : ℝ} (hK₀ : 0 ≤ K) (hK : K ≤ D) :
        |b| * Real.exp (K* |b|) * K * ‖z‖ ≤ |b| * Real.exp (D* |b|) * D * ‖z‖ := by
      gcongr
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [Q₀.norm_map, U.norm_map, hU]
    exact (add_le_add (han.trans (hPrice (hP.nonneg 0) (h₁ 0 (by decide))))
      (hyn.trans (hPrice (hQ.nonneg 0) (h₂ 0 (by decide))))).trans_eq (by ring)

/-- The two literal Weyl kicks with a laboratory free wait at the signed date. -/
def rareReturnOutgoingIdealLab {H : Hilbert} {c : Constants} (A : Shear c)
    (S : Sectors H) (B : WhiteBasis) (T : ℝ) (f : Amp) (L b : ℝ) (v : H.E) : H.E :=
  let a := (b : ℂ) • (L • dilate L f)
  A.W S B (-freeFlight (L*T) a) ((S.fock c.hbar).free (L*T) (A.W S B a v))

/-- The exact quadratic-strength ordinary drift of the ideal laboratory word. -/
def rareReturnOutgoingIdealDrift {c : Constants} (A : Shear c) (T : ℝ) (f : Amp)
    (L b : ℝ) : Amp :=
  let a := L • dilate L f
  let q := freeFlight (L*T) a
  let τ := -1 / c.hbar
  ((b^2 : ℝ) : ℂ) •
    (configuration ((A.form (shift q)).drift (-τ)) +
      freeFlight (L*T) (configuration ((A.form (shift a)).drift τ)))

/-- The ideal word in comoving coordinates after exact phase and drift removal. -/
def rareReturnOutgoingIdealNormalized {H : Hilbert} {c : Constants} (A : Shear c)
    (S : Sectors H) (B : WhiteBasis) (T : ℝ) (f : Amp) (L b : ℝ) (v : H.E) : H.E :=
  let φ := rareReturn_closing_incident_phase A (L*T) b (L • dilate L f)
  (S.scaling L).symm ((S.displacement (rareReturnOutgoingIdealDrift A T f L b)).symm
    (φ⁻¹ • rareReturnOutgoingIdealLab A S B T f L b (S.scaling L v)))

set_option maxHeartbeats 1400000 in
private theorem outgoing_ideal_graph_price {H : Hilbert} {c : Constants} (A : Shear c)
    (S : Sectors H) (B : WhiteBasis) (T : ℝ) {f : Amp} (hf : Amplitude f)
    {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M)
    (hfSupp : ∀ k, ‖k‖ ∉ Icc δ M → f k = 0) :
    ∃ D K : ℝ → ℝ, subpower atTop id D 0 ∧ subpower atTop id K 0 ∧
      (∀ L, 0 ≤ D L) ∧ (∀ L, 0 ≤ K L) ∧
      ∀ {L : ℝ}, 0 < L → ∀ (b : ℝ) {v z : H.E},
        Graph ((S.fock c.hbar).energy.power 1) v z →
        ‖rareReturnOutgoingIdealNormalized A S B T f L b v - (S.fock c.hbar).free T v‖ ≤
          |b| * (2*D L*Real.exp (D L* |b|) +
            (L*b^2)*K L*Real.exp (|b| *(L*b^2)*K L + 2*D L* |b|)) * ‖z‖ := by
  let τ := -1 / c.hbar
  let N := 2*normAmp f
  have hN : 0 ≤ N := by dsimp [N, normAmp]; positivity
  obtain ⟨C, hC, hControl⟩ := rareReturn_annular_quadratic_graphControl A S hδ hM
  obtain ⟨C₀, hC₀, hCubic⟩ := rareReturn_closing_cubic_graph A S hδ hM
  let Hlog L := rareReturn_annularLog δ L
  let r L := δ/(2*Hlog L)
  let R L := 2*(1+M)*Hlog L
  let cost L (m : ℕ) := C m * ((1+R L)^(m+1) * (1+(r L)^(-1/2 : ℝ)))^2 *
    Real.sqrt ((4*Real.pi/3)*(R L+1)^3)*R L / Real.sqrt ((r L)^3)
  let D L := ∑ m ∈ Finset.range 4, cost L m * (|τ| * N)
  let K L := C₀ 0 * ((1+R L)^2 * (1+(r L)^(-3/4 : ℝ))) * (Hlog L)^8 * |τ|^2 * N^3
  let K₁ L := C₀ 0 * ((1+R L)^1 * (1+(r L)^(-3/4 : ℝ))) * (Hlog L)^8 * |τ|^2 * N^3
  have hH L : 0 < Hlog L := zero_lt_one.trans_le (le_max_left _ _)
  have hr L : 0 < r L := by dsimp only [r]; positivity [hH L]
  have hR L : 0 ≤ R L := by dsimp only [R]; positivity [hH L]
  have hCost L m : 0 ≤ cost L m := by dsimp only [cost]; positivity [hC m, hR L, hr L]
  obtain ⟨hD, hK⟩ := rareReturn_gapNonlinear_free_coefficients C (C₀ 0) τ N hδ hM
  refine ⟨D, K, hD, hK, fun L => Finset.sum_nonneg fun m _ => by positivity [hCost L m],
    fun L => by dsimp only [K]; positivity [hR L, hH L, hC₀ 0], ?_⟩
  intro L hL b v z hz
  let g := L • dilate L f
  let t := L*T
  let q := freeFlight t g
  let F := S.fock c.hbar
  obtain ⟨hg, hq, hgs, hqs, hNg, hNq⟩ := closing_nonlinear_lab_inputs hf hfSupp T hL
  let U := dilationFrame hL
  let P := (A.form (shift ((τ : ℂ) • g))).quadraticPart
  let Q := (A.form (shift (((-τ : ℝ) : ℂ) • q))).quadraticPart
  let Cg m := cost L m / L * ‖shift ((τ : ℂ) • g)‖
  let Cq m := cost L m / L * ‖shift (((-τ : ℝ) : ℂ) • q)‖
  have hSupp {u : Amp} (hu : Amplitude u) (σ : ℝ)
      (hsupport : ∀ k, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) → u k = 0) :
      ∀ᵐ k ∂volume, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) → frameRep (shift (σ • u)) k = 0 := by
    apply shift_support (line_valid hu σ)
    intro k hk
    simp only [Pi.smul_apply, hsupport k hk, smul_zero]
  have hP : (P.pullback U).GraphControl S B F.energy Cg := by
    convert hControl hL (shift ((τ : ℂ) • g)) B (hSupp hg τ hgs) using 2
    dsimp only [Cg, cost, r, R, Hlog]
    ring
  have hQ : (Q.pullback U).GraphControl S B F.energy Cq := by
    convert hControl hL (shift (((-τ : ℝ) : ℂ) • q)) B (hSupp hq (-τ) hqs) using 2
    dsimp only [Cq, cost, r, R, Hlog]
    ring
  have hBound {u : Amp} (hu : Amplitude u) {σ : ℝ} (hσ : |σ| = |τ|)
      (huN : ‖shift u‖ ≤ L*N) (m : ℕ) (hm : m ≤ 1) :
      cost L m / L * ‖shift ((σ : ℂ) • u)‖ ≤ D L := by
    rw [shift_smul σ hu, norm_smul, Real.norm_eq_abs, hσ]
    calc
      _ ≤ cost L m / L * (|τ| * (L*N)) := by gcongr; positivity [hCost L m]
      _ = cost L m * (|τ| * N) := by field_simp
      _ ≤ D L := Finset.single_le_sum (f := fun m => cost L m * (|τ| * N))
        (fun m _ => by positivity [hCost L m]) (Finset.mem_range.mpr (by omega))
  let w := (Q.pullback U).action S B b (F.free T ((P.pullback U).action S B b v))
  have hScale : S.scaling L w =
      (A.form (shift q)).quadraticPart.action S B ((-τ)*b)
        (F.free t ((A.form (shift g)).quadraticPart.action S B (τ*b) (S.scaling L v))) := by
    have hPc := WickForm.action_dilation S B hL (P.pullback U) P
      (fun _ _ => rfl) (fun _ => rfl) rfl b v
    change S.scaling L ((P.pullback U).action S B b v) =
      (A.form (shift ((τ : ℂ) • g))).quadraticPart.action S B b (S.scaling L v) at hPc
    rw [A.wick_quadratic_smul S B hg, mul_comm b τ] at hPc
    have hQb (u : H.E) : Q.action S B b u =
        (A.form (shift q)).quadraticPart.action S B ((-τ)*b) u := by
      change (A.form (shift (((-τ : ℝ) : ℂ) • q))).quadraticPart.action S B b u = _
      rw [A.wick_quadratic_smul S B hq, mul_comm b (-τ)]
    apply (S.scaling L).symm.injective
    rw [LinearIsometryEquiv.symm_apply_apply, ← hPc,
      show t = L*T from rfl, S.free_scaling c.quantum hL, ← hQb,
      WickForm.action_pullback_dilation S B hL]
  obtain ⟨⟨y, hy, hyn⟩, hQuad⟩ := outgoing_ideal_quadratics S B c.quantum
    _ _ Cg Cq hP hQ (hBound hg rfl hNg) (hBound hq (abs_neg _) hNq) T b hz
  change Graph (F.energy.power 1) w y at hy
  let X := configuration ((A.form (shift q)).drift (-τ)) +
    freeFlight t (configuration ((A.form (shift g)).drift τ))
  let e := ((A.form (shift q)).quadraticPart.translated (shift X)).drift 1
  let s := L*b^2
  obtain ⟨a, ha, han⟩ := hCubic hL B g q t τ N hN (shift_support hg hgs)
    (shift_support hq hqs) hNg hNq 0 b (by simpa only [zero_add, Nat.cast_one] using hy)
  rw [Nat.cast_zero] at ha
  change Graph (F.energy.power 0) ((S.scaling L).symm
    (S.M (((-τ)*b^3) • e) (S.scaling L w)) - w) a at ha
  have haEq := (powerZero F.energy _ _).mp ha
  change ‖a‖ ≤ |b| * s * K₁ L * Real.exp (|b| *s*K₁ L) * ‖y‖ at han
  have hKle : K₁ L ≤ K L := by
    simp only [K₁, K, pow_one]
    have hPow : 1+R L ≤ (1+R L)^2 := by nlinarith only [hR L, sq_nonneg (R L)]
    gcongr <;> positivity [hC₀ 0, hH L]
  have hK₁ : 0 ≤ K₁ L := by dsimp only [K₁]; positivity [hR L, hH L, hC₀ 0]
  have hS : 0 ≤ s := by dsimp only [s]; positivity
  have hCubicNorm : ‖a‖ ≤
      |b| * s * K L * Real.exp (|b| *s*K L + 2*D L* |b|) * ‖z‖ := by
    refine han.trans ?_
    rw [Real.exp_add]
    calc
      _ ≤ |b| * s * K L * Real.exp (|b| *s*K L) * (Real.exp (2*D L* |b|)*‖z‖) := by
        have hBK := mul_le_mul_of_nonneg_left hKle (mul_nonneg (abs_nonneg b) hS)
        have hBK₀ := mul_nonneg (mul_nonneg (abs_nonneg b) hS) hK₁
        have hProd := mul_le_mul hBK (Real.exp_le_exp.mpr hBK)
          (Real.exp_nonneg _) (hBK₀.trans hBK)
        exact mul_le_mul hProd hyn (norm_nonneg _) (mul_nonneg (hBK₀.trans hBK) (Real.exp_nonneg _))
      _ = _ := by ring
  let φ := rareReturn_closing_incident_phase A t b g
  obtain ⟨hφ, he⟩ := outgoing_cubic_factor A S B t hg b (S.scaling L v)
  have hφ₀ : φ ≠ 0 := by
    change ‖φ‖ = 1 at hφ
    intro h
    simp [h] at hφ
  have hNormalized : rareReturnOutgoingIdealNormalized A S B T f L b v =
      (S.scaling L).symm (S.M (((-τ)*b^3) • e) (S.scaling L w)) := by
    change (S.scaling L).symm ((S.displacement (((b^2 : ℝ) : ℂ) • X)).symm
      (φ⁻¹ • rareReturnOutgoingIdealLab A S B T f L b (S.scaling L v))) = _
    unfold rareReturnOutgoingIdealLab
    dsimp only
    rw [flight_smul, he, smul_smul, inv_mul_cancel₀ hφ₀, one_smul,
      LinearIsometryEquiv.symm_apply_apply, ← hScale]
  have hDiff : rareReturnOutgoingIdealNormalized A S B T f L b v - F.free T v =
      a + (w-F.free T v) := by rw [hNormalized, ← haEq]; abel
  rw [hDiff]
  exact ((norm_add_le _ _).trans (add_le_add hCubicNorm hQuad)).trans_eq (by ring)

private theorem outgoing_subpower_of_comp {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    {P : ℝ → ℝ} (hP : subpower atTop id P 0) :
    subpower atTop L (fun n => P (L n)) 0 :=
  fun ε hε => hL.eventually (hP ε hε)

private theorem outgoing_bounded_counts_small {L b P : ℕ → ℝ} {C : ℝ}
    (hL : Tendsto L atTop atTop) (hC : 0 ≤ C) (hb : ∀ n, countScale L b n ≤ C)
    (hP : subpower atTop L P 0) :
    ∀ᶠ n in atTop, |b n| * |P n| ≤ 1 := by
  filter_upwards [hL.eventually (eventually_ge_atTop 1), hP (1/4) (by norm_num),
    ((tendsto_rpow_atTop (by norm_num : 0 < (1/4 : ℝ))).comp hL).eventually
      (eventually_ge_atTop (Real.sqrt C))] with n hLn hPn hCpow
  have hL₀ : 0 ≤ L n := zero_le_one.trans hLn
  have hRoot : Real.sqrt (L n) * |b n| ≤ Real.sqrt C := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [mul_pow, Real.sq_sqrt hL₀, sq_abs, Real.sq_sqrt hC]
    exact hb n
  have hs : Real.sqrt (L n) = (L n)^(1/4 : ℝ) * (L n)^(1/4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (zero_lt_one.trans_le hLn)]
    congr 1
    norm_num
  simp only [zero_add] at hPn
  change Real.sqrt C ≤ (L n)^(1/4 : ℝ) at hCpow
  apply (mul_le_mul_iff_right₀ (Real.sqrt_pos.2 (zero_lt_one.trans_le hLn))).mp
  calc
    Real.sqrt (L n) * (|b n| * |P n|) ≤ Real.sqrt C * (L n)^(1/4 : ℝ) := by
      rw [← mul_assoc]
      exact mul_le_mul hRoot hPn (abs_nonneg _) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (L n) * 1 := by
      rw [mul_one, hs]
      exact mul_le_mul_of_nonneg_right hCpow (by positivity)

set_option maxHeartbeats 900000 in
/-- For bounded counts the exact normalized ideal word has norm error
`L^{o(1)} |b| R ‖v‖` on any incident dyad. The coefficient is independent
of the dyad, its upper cutoff, and the incident vector. -/
theorem rareReturn_outgoing_ideal_word_dyad {c : Constants} {x : Realized c}
    (A : Shear c) (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (B : WhiteBasis)
    (T : ℝ) {f : Amp} (hf : Annular f) {L b : ℕ → ℝ}
    (hL : Tendsto L atTop atTop) (hb : BoundedCounts L b) :
    ∃ G : ℕ → ℝ, subpower atTop L G 0 ∧
      ∀ᶠ n in atTop, ∀ (R cap : ℝ), 1 ≤ R → ∀ v : x.H.E,
        rareReturnOutgoingBand x.F.energy v R cap →
        ‖rareReturnOutgoingIdealNormalized A S B T f (L n) (b n) v - x.F.free T v‖ ≤
          |G n| * (|b n| * R) * ‖v‖ := by
  obtain ⟨δ, M, hδ, hδM, hfSupp⟩ := hf.2.2
  obtain ⟨D, K, hD, hK, hD₀, hK₀, hIdeal⟩ :=
    outgoing_ideal_graph_price A S B T hf.1 hδ (hδ.trans hδM).le hfSupp
  obtain ⟨C, hC⟩ := hb
  let C₀ := max C 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  have hCB (n : ℕ) : countScale L b n ≤ C₀ := (hC n).trans (le_max_left _ _)
  let P (l : ℝ) := D l + C₀*K l
  have hP : subpower atTop id P 0 := freePrice_add hD (radialSubpower_mul (radialSubpower_const _) hK)
  have hP₀ l : 0 ≤ P l := add_nonneg (hD₀ l) (mul_nonneg hC₀ (hK₀ l))
  let G (n : ℕ) := 4*Real.exp 3*P (L n)
  refine ⟨G, outgoing_subpower_of_comp hL (radialSubpower_mul (radialSubpower_const _) hP), ?_⟩
  filter_upwards [hL.eventually (eventually_gt_atTop (0 : ℝ)),
    outgoing_bounded_counts_small hL hC₀ hCB (outgoing_subpower_of_comp hL hP)] with n hn hSmall
  intro R cap hR v hv
  let s := L n * (b n)^2
  have hs : 0 ≤ s := mul_nonneg hn.le (sq_nonneg _)
  have hsk : s*K (L n) ≤ C₀*K (L n) :=
    mul_le_mul_of_nonneg_right (hCB n) (hK₀ _)
  have hP₁ : |b n| * P (L n) ≤ 1 := by
    simpa only [abs_of_nonneg (hP₀ _)] using hSmall
  have hD₁ : D (L n)*|b n| ≤ 1 := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hC₀ (hK₀ _)))
      (abs_nonneg _)).trans hP₁
  have hK₁ : |b n| * s*K (L n) ≤ 1 := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hsk.trans (le_add_of_nonneg_left (hD₀ _)))
      (abs_nonneg _)).trans hP₁
  have hCap : ∀ᵐ e ∂x.F.energy.law v, e ≤ 2*R-1 :=
    hv.mono fun e he => by linarith [he.2.1]
  obtain ⟨z, hz, hzn⟩ := positivePower_of_upper_support _ (freeOrbit x.F c.quantum).positive
    (show (0 : ℝ) ≤ 1 by norm_num) (show 0 ≤ 2*R-1 by linarith) hCap
  rw [show 1+(2*R-1) = 2*R by ring, Real.rpow_one] at hzn
  rw [hF] at hz ⊢
  refine (hIdeal hn (b n) hz).trans ?_
  have hExp₁ : Real.exp (D (L n)*|b n|) ≤ Real.exp 3 :=
    Real.exp_le_exp.mpr (hD₁.trans (by norm_num))
  have hExp₂ : Real.exp (|b n| * s*K (L n) + 2*D (L n)*|b n|) ≤ Real.exp 3 :=
    Real.exp_le_exp.mpr (by linarith [hK₁, hD₁])
  have hCost : 2*D (L n)*Real.exp (D (L n)*|b n|) +
      s*K (L n)*Real.exp (|b n| * s*K (L n) + 2*D (L n)*|b n|) ≤ 2*Real.exp 3*P (L n) := by
    calc
      _ ≤ 2*D (L n)*Real.exp 3 + C₀*K (L n)*Real.exp 3 :=
        add_le_add (mul_le_mul_of_nonneg_left hExp₁ (by positivity [hD₀ (L n)]))
          (mul_le_mul hsk hExp₂ (Real.exp_nonneg _) (mul_nonneg hC₀ (hK₀ _)))
      _ ≤ _ := by dsimp only [P]; nlinarith only [mul_nonneg (mul_nonneg hC₀ (hK₀ (L n))) (Real.exp_nonneg 3)]
  rw [abs_of_nonneg (show 0 ≤ G n by dsimp only [G]; positivity [hP₀ (L n)])]
  calc
    _ ≤ |b n| * (2*Real.exp 3*P (L n)) * (2*R*‖v‖) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hCost (abs_nonneg _)) hzn (norm_nonneg _)
        (by positivity [hP₀ (L n)])
    _ = _ := by dsimp only [G]; ring

end QG.Scalar.Fields
