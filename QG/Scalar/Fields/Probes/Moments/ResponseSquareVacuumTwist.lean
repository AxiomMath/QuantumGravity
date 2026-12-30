import QG.Scalar.Fields.Probes.Moments.ResponseSquarePlacement
import QG.Scalar.Fields.Reconstruction.ReconstructRank
import QG.Scalar.Fields.Reconstruction.ReadingBasis
import QG.Scalar.Fields.Returns.Closing.RareReturnWickComoving
import QG.Scalar.Fields.Returns.Sharp.SharpReturnFixedScaleGraphs
import QG.Scalar.Fields.Returns.Closing.RareReturnWickLinearBand
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The actual vacuum twist on a fixed annular input at bounded physical strength. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private affinePart affine_action riesz riesz_apply from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit
open private weighted_configuration_band undilated_configuration_support
  from QG.Scalar.Fields.Returns.Closing.RareReturnWickLinearBand
open private shift_support from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
open private annular_weight_away from QG.Scalar.Fields.Reconstruction.ReconstructRank
open private annular_const_smul from QG.Scalar.Fields.Reconstruction.ReadingBasis
open private square_weight_smul responseSquareLinearLabel_smul response_square_dilate_displacement
  from QG.Scalar.Fields.Probes.Moments.ResponseSquareConjugation
open private sq_real_smul from QG.Scalar.Fields.Operators.Poisson

variable {H : Hilbert} {c : Constants}

private theorem response_vacuum_shifted_graph (S : Sectors H) (p : ℝ) :
    Graph ((S.fock c.hbar).energy.power p) S.vac S.vac := by
  let F := S.fock c.hbar
  change Graph (F.energy.power p) F.o F.o
  rw [charge_power]
  refine (graphCongr _ ((powerMeas p).comp measurable_fst) bbOne.1 ?_).mpr
    (graphOne _ _)
  filter_upwards [vacuum_charge_ae F] with k hk
  simp [hk, powerSymbol]

private theorem response_comoving_drift_graph (S : Sectors H) :
    ∃ C : ℕ → ℝ, (∀ m, 0 < C m) ∧
      ∀ (_B : WhiteBasis) {L r R : ℝ} (_hL : 0 < L) (_hr : 0 < r) (_hR : 0 ≤ R)
      (d : realFrameSpace),
      (∀ᵐ k ∂volume, ¬(r/L ≤ ‖k‖ ∧ ‖k‖ ≤ R/L) → frameRep d k = 0) →
      ∀ (m : ℕ) {v u : H.E}, Graph ((S.fock c.hbar).energy.power m) v u →
      (S.fock c.hbar).energy.graphBound m ((S.scaling L).symm (S.M d (S.scaling L v)))
        (Real.exp (C m * ((1+R)^(m+1) * (1+r^(-3/4 : ℝ))) * ‖d‖) * ‖u‖) := by
  obtain ⟨C, hC, hControl⟩ := WickForm.linear_graphControl S c.quantum
  refine ⟨C, hC, ?_⟩
  intro B L r R hL hr hR d hd m v u hv
  let U := dilationFrame hL
  let z := U.symm d
  let P := affinePart ((InnerProductSpace.toDual ℝ realFrameSpace) (-z)) 0
  have hP : P.drift 1 = z := by
    have hz : (riesz P.L : realFrameSpace) = -z := by
      apply ext_inner_right ℝ
      intro x
      exact riesz_apply (P.L : realFrameSpace →L[ℝ] ℝ) x
    calc
      P.drift 1 = (-1 : ℝ) • (-z) :=
        congrArg ((-1 : ℝ) • ·) hz
      _ = z := (neg_one_smul ℝ (-z)).trans (neg_neg z)
  have hSupport := undilated_configuration_support hL hd
  have hCosts (n : ℕ) := weighted_configuration_band (n+1) hr hR hSupport
  have hG := hControl B P rfl rfl (fun n => by rw [hP]; exact (hCosts n).1)
  have hAct : P.action S B 1 v = S.M z v := by
    have ha : P.action S B 1 v = wave 1 0 • S.M (P.drift 1) v := affine_action S B _ 0 1 v
    rw [ha, hP]
    simp [wave]
  have hCov : (S.scaling L).symm (S.M d (S.scaling L v)) = S.M z v := by
    rw [← U.apply_symm_apply d, ← S.scaling_M hL z v, LinearIsometryEquiv.symm_apply_apply]
  obtain ⟨w, hw, hn⟩ := hG.action_bound (S.energyScale c.quantum).nonnegative m 1 hv
  refine ⟨w, ?_, hn.trans ?_⟩
  · simpa only [hAct, hCov] using hw
  · simp only [abs_one, mul_one]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    rw [hP]
    have hN := (hCosts m).2
    rw [show ‖z‖ = ‖d‖ from U.symm.norm_map d] at hN
    exact (mul_le_mul_of_nonneg_left hN (hC m).le).trans_eq (by ring)

private theorem response_annular_log_pow_div {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    Tendsto (fun L => rareReturn_annularLog δ L ^ m / L) atTop (𝓝 0) := by
  let a := 1 + 2/δ
  have ha : 0 < a := by dsimp [a]; positivity
  have hL : Tendsto (fun L : ℝ => 2 + a*L) atTop atTop :=
    tendsto_atTop_add_const_left atTop 2 (tendsto_id.const_mul_atTop ha)
  have hh : Tendsto (fun L : ℝ => Real.log (2+a*L)^m / (2+a*L)) atTop (𝓝 0) :=
    (Real.isLittleO_pow_log_id_atTop (n := m)).tendsto_div_nhds_zero.comp hL
  have hR : Tendsto (fun L : ℝ => 2 * L⁻¹ + a) atTop (𝓝 a) := by
    simpa only [mul_zero,zero_add] using (tendsto_inv_atTop_zero.const_mul (2 : ℝ)).add_const a
  have ht := hh.mul hR
  rw [zero_mul] at ht
  have hT : Tendsto (fun L : ℝ => Real.log (2+a*L)^m / L) atTop (𝓝 0) := by
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hp
    field_simp [hp.ne', (by positivity : 0 < 2+a*L).ne']
  refine squeeze_zero' ?_ ?_ hT
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
    exact div_nonneg (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _) (zero_le_one.trans hL)
  · filter_upwards [eventually_gt_atTop (0 : ℝ),
      (Real.tendsto_log_atTop.comp hL).eventually (eventually_ge_atTop (1 : ℝ))] with L hp hlog
    change 1 ≤ Real.log (2+a*L) at hlog
    have hlog₀ : 0 ≤ Real.log (2+a*L) := zero_le_one.trans hlog
    have hsq : Real.sqrt (Real.log (2+a*L)) ≤ Real.log (2+a*L) :=
      Real.sqrt_le_iff.mpr ⟨hlog₀, by nlinarith [mul_nonneg hlog₀ (sub_nonneg.mpr hlog)]⟩
    apply div_le_div_of_nonneg_right _ hp.le
    exact pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) (max_le hlog hsq) m

set_option maxHeartbeats 900000 in
private theorem response_annular_budget_bounds {δ M H : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M)
    (hH : 1 ≤ H) (m : ℕ) :
    let r := δ/(2*H)
    let R := 2*(1+M)*H
    let A := 2 + 2/δ + (4*Real.pi/3) + 2*(1+M)
    let Z := 2*A*H
    (((1+R)^(m+1) * (1+r^(-1/2 : ℝ)))^2 * Real.sqrt ((4*Real.pi/3)*(R+1)^3) * R /
        Real.sqrt (r^3) ≤ Z^(2*(m+2)+5)) ∧
      ((1+R)^(m+1) * (1+r^(-3/4 : ℝ)) * H^4 ≤ Z^(m+6)) := by
  dsimp only
  let r := δ/(2*H)
  let R := 2*(1+M)*H
  let A := 2 + 2/δ + (4*Real.pi/3) + 2*(1+M)
  let T := A*H
  let Z := 2*A*H
  have hZeq : Z = 2*T := by dsimp [Z, T]; ring
  change (((1+R)^(m+1) * (1+r^(-1/2 : ℝ)))^2 * Real.sqrt ((4*Real.pi/3)*(R+1)^3) * R /
        Real.sqrt (r^3) ≤ Z^(2*(m+2)+5)) ∧
      ((1+R)^(m+1) * (1+r^(-3/4 : ℝ)) * H^4 ≤ Z^(m+6))
  have hHp : 0 < H := one_pos.trans_le hH
  have hπ : 0 ≤ 4*Real.pi/3 := by positivity [Real.pi_pos]
  have h₂ : 0 ≤ 2/δ := by positivity
  have hM' : 0 ≤ 2*(1+M) := by positivity
  have hA : 1 ≤ A := by dsimp [A]; linarith
  have hT : 1 ≤ T := one_le_mul_of_one_le_of_one_le hA hH
  have hTZ : T ≤ Z := by rw [hZeq]; linarith
  have hZ : 1 ≤ Z := hT.trans hTZ
  have hR₁ : 1+R ≤ T := by
    calc
      _ ≤ (1+2*(1+M))*H := by dsimp [R]; nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [A]; linarith) hHp.le
  have hr : 0 < r := by dsimp [r]; positivity
  have hr₁ : r⁻¹ ≤ T := by
    have hrEq : r⁻¹ = (2/δ)*H := by dsimp [r]; field_simp
    rw [hrEq]
    exact mul_le_mul_of_nonneg_right (by dsimp [A]; linarith) hHp.le
  have hPow (p : ℝ) (hp : 0 ≤ p) (hp₁ : p ≤ 1) : 1 + r^(-p) ≤ Z := by
    have hn : r^(-p) ≤ T := by
      rw [Real.rpow_neg hr.le, ← Real.inv_rpow hr.le]
      exact (Real.rpow_le_rpow (inv_nonneg.mpr hr.le) hr₁ hp).trans
        (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT hp₁)
    rw [hZeq]
    linarith
  have hRT : R ≤ T := (le_add_of_nonneg_left zero_le_one).trans hR₁
  have hHT : H ≤ T := le_mul_of_one_le_left hHp.le hA
  have hSqrt : Real.sqrt ((4*Real.pi/3)*(R+1)^3) ≤ Z^2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have h₀ : 4*Real.pi/3 ≤ Z := (show 4*Real.pi/3 ≤ A by dsimp [A]; linarith).trans
      ((le_mul_of_one_le_right (zero_le_one.trans hA) hH).trans hTZ)
    have h₁ : R+1 ≤ Z := by rw [add_comm]; exact hR₁.trans hTZ
    refine (mul_le_mul h₀ (pow_le_pow_left₀ (by dsimp [R]; positivity) h₁ 3) (by positivity) (zero_le_one.trans hZ)).trans_eq ?_
    ring
  have hSqrtInv : (Real.sqrt (r^3))⁻¹ ≤ Z^2 := by
    rw [← Real.sqrt_inv, ← inv_pow]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    refine (pow_le_pow_left₀ (inv_nonneg.mpr hr.le) (hr₁.trans hTZ) 3).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ hZ (by decide)
  have h1 := (hR₁.trans hTZ)
  have hPair (p : ℝ) (hp : 0 ≤ p) (hp₁ : p ≤ 1) :
      (1+R)^(m+1) * (1+r^(-p)) ≤ Z^(m+2) := by
    refine (mul_le_mul (pow_le_pow_left₀ (by dsimp [R]; positivity) h1 _) (hPow p hp hp₁)
      (by positivity) (pow_nonneg (zero_le_one.trans hZ) _)).trans_eq ?_
    exact (pow_succ Z (m+1)).symm
  constructor
  · rw [div_eq_mul_inv]
    calc
      _ ≤ (Z^(m+2))^2 * Z^2 * Z * Z^2 := by
        have hZ₀ : 0 ≤ Z := zero_le_one.trans hZ
        have hR₀ : 0 ≤ R := by dsimp [R]; positivity
        have hHalf := hPair (1/2) (by norm_num) (by norm_num)
        rw [show (-(1/2) : ℝ) = -1/2 by ring] at hHalf
        have hBase : 0 ≤ (1+R)^(m+1) * (1+r^(-1/2 : ℝ)) := by positivity
        have hSq := pow_le_pow_left₀ hBase hHalf 2
        have h₁ := mul_le_mul hSq hSqrt (Real.sqrt_nonneg _) (pow_nonneg (pow_nonneg hZ₀ _) _)
        have h₂ := mul_le_mul h₁ (hRT.trans hTZ) hR₀ (by positivity : 0 ≤ (Z^(m+2))^2 * Z^2)
        exact mul_le_mul h₂ hSqrtInv (inv_nonneg.mpr (Real.sqrt_nonneg _)) (by positivity)
      _ = _ := by
        rw [← pow_mul, ← pow_add, ← pow_succ, ← pow_add]
        congr 1
        omega
  · calc
      _ ≤ Z^(m+2) * Z^4 := by
        have hThreeQuarters := hPair (3/4) (by norm_num) (by norm_num)
        rw [show (-(3/4) : ℝ) = -3/4 by ring] at hThreeQuarters
        exact mul_le_mul hThreeQuarters
          (pow_le_pow_left₀ hHp.le (hHT.trans hTZ) _) (pow_nonneg hHp.le _) (by positivity)
      _ = _ := by rw [← pow_add]

/-- For a fixed annular amplitude at bounded physical strength, the actual
    noncommuting vacuum twist has bounded comoving shifted-energy graphs
    at every fixed order. The radius is one and the graph prefactor is
    independent of the order. -/
theorem response_annular_vacuum_twist_graph (S : Sectors H) (a : Shear c)
    {f : Amp} (hf : Annular f) (m : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ B : WhiteBasis,
      (S.fock c.hbar).energy.graphBound m
        ((S.scaling L).symm (a.twist S B (shift (dilate L f)) S.vac)) (Real.exp 2) := by
  obtain ⟨δ, M, hδ, hδM, hSupp⟩ := hf.2.2
  have hM : 0 ≤ M := (hδ.trans hδM).le
  obtain ⟨Cq, hCq, hQ⟩ := rareReturn_annular_quadratic_graphControl a S hδ hM
  obtain ⟨Cd, hCd, hD⟩ := rareReturn_annular_drift a hδ hM
  obtain ⟨Cl, hCl, hAct⟩ := response_comoving_drift_graph (c := c) S
  let A := 2 + 2/δ + (4*Real.pi/3) + 2*(1+M)
  let E := (S.fock c.hbar).energy
  let τ := -1 / c.hbar
  let K := 2 * normAmp f
  have hK : 0 ≤ K := by dsimp [K, normAmp]; positivity
  have hQev : ∀ᶠ L : ℝ in atTop,
      (Cq m * K * |τ| * (2*A)^(2*(m+2)+5)) *
        (rareReturn_annularLog δ L^(2*(m+2)+5)/L) < 1 := by
    have h := (response_annular_log_pow_div hδ (2*(m+2)+5)).const_mul
      (Cq m * K * |τ| * (2*A)^(2*(m+2)+5))
    rw [mul_zero] at h
    exact h.eventually (gt_mem_nhds zero_lt_one)
  have hDev : ∀ᶠ L : ℝ in atTop,
      (Cl m * 3 * Cd * |τ| * K^2 * (2*A)^(m+6)) *
        (rareReturn_annularLog δ L^(m+6)/L) < 1 := by
    have h := (response_annular_log_pow_div hδ (m+6)).const_mul
      (Cl m * 3 * Cd * |τ| * K^2 * (2*A)^(m+6))
    rw [mul_zero] at h
    exact h.eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hQev, hDev] with L hL hQsmall hDsmall B
  let P := a.form (shift (dilate L f))
  let d := shift (dilate L f)
  let Q := P.quadraticPart.pullback (dilationFrame hL)
  let H := rareReturn_annularLog δ L
  let r := δ/(2*H)
  let R := 2*(1+M)*H
  let Z := 2*A*H
  have hH : 1 ≤ H := le_max_left _ _
  have hHp : 0 < H := one_pos.trans_le hH
  have hr : 0 < r := by dsimp [r]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let Kq (m : ℕ) := Cq m * ((1+R)^(m+1) * (1+r^(-1/2 : ℝ)))^2 *
    Real.sqrt ((4*Real.pi/3)*(R+1)^3) * R / (L * Real.sqrt (r^3)) * ‖d‖
  have hd := shift_support (dilate_valid hL hf.1) (by
    intro k hk
    have hz : f (L • k) = 0 := by
      apply hSupp
      rw [Set.mem_Icc, norm_smul, Real.norm_of_nonneg hL.le]
      intro hn
      exact hk ⟨(div_le_iff₀ hL).mpr (by simpa only [mul_comm] using hn.1),
        (le_div_iff₀ hL).mpr (by simpa only [mul_comm] using hn.2)⟩
    funext i
    simp [dilate, hz])
  have hdNorm : ‖d‖ ≤ K := by
    have h := shift_bound (dilate_valid hL hf.1)
    simpa only [K, d, normAmp, dilate_pair hL] using h
  have hQbound : Q.GraphControl S B E Kq := hQ hL d B hd
  have hdb := (hD hL d B hd τ 0).1
  have hdbSupp : ∀ᵐ k ∂volume, ¬(r/L ≤ ‖k‖ ∧ ‖k‖ ≤ R/L) → frameRep (P.drift τ) k = 0 := by
    have he : r/L = δ/(2*L*H) := by dsimp [r]; rw [div_div]; ring_nf
    simpa only [r, he, P, d, R, H] using hdb.1
  obtain ⟨u, hu, hnu⟩ := hQbound.action_bound (S.energyScale c.quantum).nonnegative
    m τ (response_vacuum_shifted_graph (c := c) S m)
  have hQuad : (S.scaling L) (Q.action S B τ S.vac) = P.quadraticPart.action S B τ S.vac := by
    have h := WickForm.action_dilation S B hL Q P.quadraticPart
      (fun _ _ => rfl) (fun _ => rfl) rfl τ S.vac
    rwa [S.scaling_vac hL] at h
  obtain ⟨z, hz, hnz⟩ := hAct B hL hr hR (P.drift τ) hdbSupp m hu
  rw [hQuad] at hz
  let phase := wave τ P.r
  have hActual : (S.scaling L).symm (a.twist S B (shift (dilate L f)) S.vac) =
      phase • (S.scaling L).symm (S.M (P.drift τ) (P.quadraticPart.action S B τ S.vac)) := by
    change (S.scaling L).symm (P.action S B τ S.vac) = _
    rw [P.action_split S B, map_smul]
  have hBudget := response_annular_budget_bounds hδ hM hH m
  have hQk : Kq m * |τ| ≤ 1 := by
    have hSc : 0 ≤ Cq m * ‖d‖ * |τ| := by positivity [hCq m]
    have hBase : 0 ≤ Z^(2*(m+2)+5) / L := by dsimp [Z,A]; positivity [Real.pi_pos]
    calc
      _ = (Cq m * ‖d‖ * |τ|) *
          ((((1+R)^(m+1) * (1+r^(-1/2 : ℝ)))^2 *
            Real.sqrt ((4*Real.pi/3)*(R+1)^3) * R / Real.sqrt (r^3)) / L) := by
        dsimp only [Kq]
        ring
      _ ≤ (Cq m * K * |τ|) * (Z^(2*(m+2)+5)/L) := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdNorm (hCq m).le) (abs_nonneg _))
          (div_le_div_of_nonneg_right hBudget.1 hL.le)
          (by positivity [Real.pi_pos]) (by positivity [hCq m])
      _ ≤ 1 := by
        have he : Z^(2*(m+2)+5) = (2*A)^(2*(m+2)+5) * H^(2*(m+2)+5) := mul_pow _ _ _
        rw [he]
        exact hQsmall.le.trans' (by dsimp only [H]; ring_nf; exact le_rfl)
  have hLin : Cl m * ((1+R)^(m+1) * (1+r^(-3/4 : ℝ))) * ‖P.drift τ‖ ≤ 1 := by
    have hDrift : ‖P.drift τ‖ ≤ 3 * (Cd*H^4/L) * |τ| * K^2 :=
      hdb.2.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hdNorm 2) (by positivity [hCd]))
    calc
      _ ≤ Cl m * ((1+R)^(m+1) * (1+r^(-3/4 : ℝ))) * (3 * (Cd*H^4/L) * |τ| * K^2) :=
        mul_le_mul_of_nonneg_left hDrift (by positivity [hCl m])
      _ = (Cl m * 3 * Cd * |τ| * K^2 / L) * ((1+R)^(m+1) * (1+r^(-3/4 : ℝ)) * H^4) := by ring
      _ ≤ (Cl m * 3 * Cd * |τ| * K^2 / L) * Z^(m+6) :=
        mul_le_mul_of_nonneg_left hBudget.2 (by positivity [hCl m, hCd])
      _ ≤ 1 := by
        have he : Z^(m+6) = (2*A)^(m+6) * H^(m+6) := mul_pow _ _ _
        rw [he]
        exact hDsmall.le.trans' (by dsimp only [H]; ring_nf; exact le_rfl)
  rw [S.vac_norm, mul_one] at hnu
  refine ⟨phase • z, ?_, ?_⟩
  · rw [hActual]
    exact graphMem.mpr ((E.power m).graph.smul_mem phase (graphMem.mp hz))
  · rw [norm_smul, waveNorm, one_mul]
    calc
      _ ≤ Real.exp 1 * Real.exp 1 :=
        hnz.trans (mul_le_mul (Real.exp_le_exp.mpr hLin)
          (hnu.trans (Real.exp_le_exp.mpr hQk)) (norm_nonneg _) (Real.exp_nonneg _))
      _ = _ := by rw [← Real.exp_add]; norm_num

private theorem response_annular_square_weight {f : Amp} (hf : Annular f) :
    Annular (weightAmp (fun k => ‖k‖ ^ (2 : ℕ)) f) :=
  annular_weight_away hf fun _ _ hk => (contDiffAt_norm ℝ hk).pow _

private theorem response_annular_label_weight {f : Amp} (hf : Annular f) (m : ℕ) :
    Amplitude (weightAmp (labelWeight m) f) :=
  (annular_weight_away hf fun q k hk => by
    change ContDiffAt ℝ q (labelWeight m) k
    have hn : ContDiffAt ℝ q (fun k : Space3 => ‖k‖) k := contDiffAt_norm ℝ hk
    have hr : 0 < ‖k‖ := norm_pos_iff.mpr hk
    exact (contDiffAt_const.add hn |>.pow m).mul
      (contDiffAt_const.add (hn.rpow_const_of_ne hr.ne'))).1

private theorem response_square_center_rescale {L : ℝ} (hL : 0 < L) (f : Amp) :
    responseCoherentSquareCenter (L⁻¹ • f) = responseCoherentSquareCenter (dilate L f) := by
  have h := response_coherent_square_center_dilate hL L⁻¹ f
  rw [mul_inv_cancel₀ hL.ne', one_smul] at h
  rw [h]
  unfold responseCoherentSquareCenter
  simp_rw [sq_real_smul]
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ => by ring)

/-- On the exact first vacuum kick of a fixed annular amplitude, each
    centered square moment decays as the inverse squared dilation to its
    order. The estimate is eventual in the positive real dilation and
    holds on any matching field realization. -/
theorem response_annular_vacuum_first_kick_square_moment {x : Realized c}
    (w : Field x) (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) {f : Amp} (hf : Annular f) (N : ℕ) :
    ∃ C > (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      ∃ z, Graph (responseSquareMoment S (responseCoherentSquareCenter (dilate L f)) N)
        (x.J.symm (w.W (dilate L f) (x.J S.vac))) z ∧
        ‖z‖ ≤ C * ((L^2)⁻¹)^N := by
  obtain ⟨K, hK, hMoment⟩ := response_first_kick_centered_square_moment w a S B hx N
  let F := weightAmp (labelWeight (2*N)) (responseSquareLinearLabel f)
  have hF : Amplitude F := response_annular_label_weight
    (annular_const_smul Complex.I (response_annular_square_weight hf)) (2*N)
  have hF₀ : 0 ≤ normAmp F := by rw [← ampLp_norm hF]; positivity
  refine ⟨Real.exp 2 * ((c.hbar^2)⁻¹ + K * normAmp F)^N, ?_, ?_⟩
  · have hpos : 0 < (c.hbar^2)⁻¹ := inv_pos.mpr (pow_pos c.quantum _)
    exact mul_pos (Real.exp_pos _) (pow_pos (add_pos_of_pos_of_nonneg hpos
      (mul_nonneg hK.le hF₀)) _)
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    response_annular_vacuum_twist_graph S a hf (2*N)] with L hL hTwist
  let fL : Amp := L⁻¹ • f
  have hfL : Annular fL := annular_const_smul ((L⁻¹ : ℝ) : ℂ) hf
  have hg : dilate L (L • fL) = dilate L f := by
    dsimp only [fL]
    rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
  have hLabel : weightAmp (labelWeight (2*N)) (responseSquareLinearLabel fL) = L⁻¹ • F := by
    dsimp only [fL, F]
    rw [responseSquareLinearLabel_smul]
    exact square_weight_smul _ ((L⁻¹ : ℝ) : ℂ) _
  have hWeighted : Amplitude (weightAmp (labelWeight (2*N)) (responseSquareLinearLabel fL)) := by
    rw [hLabel]
    exact amplitude_smul ((L⁻¹ : ℝ) : ℂ) hF
  have hNorm : normAmp (weightAmp (labelWeight (2*N)) (responseSquareLinearLabel fL)) =
      L⁻¹ * normAmp F := by
    rw [hLabel]
    change normAmp (((L⁻¹ : ℝ) : ℂ) • F) = _
    rw [← ampLp_norm (amplitude_smul _ hF), ampLp_smul _ hF, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), ampLp_norm hF]
  have hGraph : ∀ p ∈ Set.Icc (0 : ℝ) (2 * (N : ℝ)),
      (S.fock c.hbar).energy.graphBound p
        ((S.scaling L).symm (a.twist S B (shift (dilate L (L • fL))) S.vac))
        (Real.exp 2 * (1 : ℝ)^p) := by
    intro p hp
    rw [hg, Real.one_rpow, mul_one]
    obtain ⟨v, hv, hn⟩ := hTwist B
    have hle : p ≤ ((2 * N : ℕ) : ℝ) := by exact_mod_cast hp.2
    obtain ⟨u, hu, hnu⟩ := powerMono (S.energyScale c.quantum).nonnegative hle hv
    exact ⟨u, hu, hnu.trans hn⟩
  obtain ⟨z, hz, hn⟩ := hMoment hL (le_refl (1 : ℝ)) hfL.1
    (response_annular_square_weight hfL).1 (response_annular_label_weight hfL 3)
    hWeighted S.vac (Real.exp_nonneg 2) hGraph
  rw [hg, response_square_center_rescale hL f] at hz
  refine ⟨z, hz, hn.trans_eq ?_⟩
  rw [hNorm]
  simp only [one_pow, Real.one_rpow, mul_one]
  have hScale : (L^2)⁻¹ * (c.hbar^2)⁻¹ + L⁻¹ * K * (L⁻¹ * normAmp F) =
      ((c.hbar^2)⁻¹ + K * normAmp F) * (L^2)⁻¹ := by
    rw [← inv_pow]
    ring
  rw [hScale, mul_pow]
  ring

/-- The unplaced physical first vacuum kick has uniformly bounded
    ordinary shifted-energy graphs at each fixed nonnegative real order. -/
theorem response_annular_vacuum_first_kick_energy_graph {x : Realized c}
    (w : Field x) (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) {f : Amp} (hf : Annular f)
    {q : ℝ} (hq : 0 ≤ q) :
    ∃ C > (0 : ℝ), ∀ᶠ L : ℝ in atTop, (S.fock c.hbar).energy.graphBound q
      (x.J.symm (w.W (dilate L f) (x.J S.vac))) C := by
  obtain ⟨n, hn⟩ := exists_nat_ge q
  let m := n + 1
  have hqm : q ≤ (m : ℝ) := hn.trans (by exact_mod_cast Nat.le_succ n)
  let E := (S.fock c.hbar).energy
  have hE := (S.energyScale c.quantum).nonnegative
  have hWeighted := response_annular_label_weight hf (m+1)
  obtain ⟨X, hStone⟩ := stone_exists _ (ordinary_line S hf.1) (ordinary_continuous S hf.1)
  obtain ⟨_, _, hGraphs⟩ := response_ordinary_linear_graph (c := c) S m
  obtain ⟨T, _, Q, _, _, _, hT, _, hQ⟩ := hGraphs hf.1 hWeighted hStone
  refine ⟨Real.exp ‖Q‖ * Real.exp 2, mul_pos (Real.exp_pos _) (Real.exp_pos _), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    response_annular_vacuum_twist_graph S a hf m] with L hL hTwist
  have hL' : 0 < L := zero_lt_one.trans_le hL
  let r := (S.scaling L).symm (a.twist S B (shift (dilate L f)) S.vac)
  obtain ⟨v, hv, hvn⟩ := hTwist B
  obtain ⟨z, hz, hzn⟩ := Removal.propagate_inverse hE hStone (ordinary_line S hf.1)
    m (Nat.succ_pos n) T Q hT hQ 1 v
  have hComoving : Graph (E.power m) (S.displacement f r) z := by
    apply (Removal.graphInverse_iff hE m _ _).mpr
    rw [(Removal.graphInverse_iff hE m r v).mp hv]
    simpa only [one_smul] using hz
  obtain ⟨u, hu, hun⟩ := powerMono hE hqm hComoving
  obtain ⟨y, hy, hyn⟩ := sharpReturn_scaling_power c S hL' hq hu
  have hmax : max 1 L⁻¹ = 1 := max_eq_left ((inv_le_one₀ hL').mpr hL)
  rw [hmax, Real.one_rpow, one_mul] at hyn
  rw [response_square_dilate_displacement S hL' hf.1, LinearIsometryEquiv.apply_symm_apply] at hy
  rw [field_action x a S B hx w (dilate_valid hL' hf.1), x.J.symm_apply_apply, a.W_apply]
  refine ⟨y, hy, hyn.trans (hun.trans (hzn.trans ?_))⟩
  simpa only [abs_one, mul_one] using mul_le_mul_of_nonneg_left hvn (Real.exp_nonneg ‖Q‖)

/-- A fixed weighted probe has a uniformly bounded Stone column on
    the unplaced annular first vacuum kick. -/
theorem response_annular_vacuum_probe_column {x : Realized c}
    (w : Field x) (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) {f probe : Amp} (hf : Annular f)
    (hprobe : Amplitude probe) (h₁ : Amplitude (weightAmp (labelWeight 1) probe))
    (h₀ : Amplitude (weightAmp (labelWeight 0) probe)) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      ∃ b, Graph (w.Φ probe).operator (w.W (dilate L f) (x.J S.vac)) b ∧ ‖b‖ ≤ C := by
  obtain ⟨K, hK, hGraph⟩ :=
    response_annular_vacuum_first_kick_energy_graph w a S B hx hf (q := 1) zero_le_one
  obtain ⟨D, hD, hStone⟩ := response_physical_stone_price w a S B hx hprobe h₁ h₀
  refine ⟨D*K, mul_nonneg hD hK.le, ?_⟩
  filter_upwards [hGraph] with L hGraphL
  obtain ⟨z, hz, hzn⟩ := hGraphL
  obtain ⟨b, hb, hbn⟩ := hStone _ z hz
  exact ⟨b, hb, hbn.trans (mul_le_mul_of_nonneg_left hzn hD)⟩

/-- The fixed annular vacuum kick supplies the incoming square moment and
    the unplaced ordinary energy graph for the two-ended probe estimate.
    The placed energy graph and outgoing Stone moment are taken on the
    actual columns of the comparison. -/
theorem response_annular_vacuum_placed_probe {x : Realized c}
    (w : Field x) (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) {f probe : Amp} (hf : Annular f)
    (hprobe : Amplitude probe) (h₁ : Amplitude (weightAmp (labelWeight 1) probe))
    (h₀ : Amplitude (weightAmp (labelWeight 0) probe)) (N : ℕ) {q : ℝ} (hq : 1 ≤ q) :
    ∃ C₁ ≥ (0 : ℝ), ∃ C₂ > (0 : ℝ), ∃ C₃ > (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ (P : Unitary x.H x.H) {J η η' β M : ℝ},
        0 < η → 0 < η' → responseCoherentSquareCenter (dilate L f) + η ≤ J → β + η' ≤ J →
        1 ≤ M →
        (∀ v, P ((responseSquareObservable.spectral S).P (Set.Iio J) v) =
          (responseSquareObservable.spectral S).P (Set.Iio J) v) →
        let ψ := x.J.symm (w.W (dilate L f) (x.J S.vac))
        ∀ (N' : ℕ) {b z' y' : x.H.E},
          Graph ((S.fock c.hbar).energy.power q) (P ψ) y' →
          Graph (w.Φ probe).operator (x.J ψ) b →
          Graph (responseSquareMoment S β N') (x.J.symm b) z' →
          ∃ b', Graph (w.Φ probe).operator (x.J (P ψ)) b' ∧
            ‖x.J (P.symm (x.J.symm b')) - b‖ ≤
              C₁ * (M * (2 * (η^N)⁻¹ * (C₂ * ((L^2)⁻¹)^N)) +
                M^(1-q) * (‖y'‖ + C₃)) + 2 * (η'^N')⁻¹ * ‖z'‖ := by
  obtain ⟨C₁, hC₁, hProbe⟩ := response_weak_placement_physical_stone_two_ends
    w S a B hx hprobe h₁ h₀
  obtain ⟨C₂, hC₂, hMoment⟩ := response_annular_vacuum_first_kick_square_moment w a S B hx hf N
  obtain ⟨C₃, hC₃, hGraph⟩ := response_annular_vacuum_first_kick_energy_graph w a S B hx hf
    (zero_le_one.trans hq)
  refine ⟨C₁, hC₁, C₂, hC₂, C₃, hC₃, ?_⟩
  filter_upwards [hMoment, hGraph] with L hMomentL hGraphL
  intro P J η η' β M hη hη' hCenter hBeta hM hP
  dsimp only
  intro N' b z' y' hy' hb hz'
  obtain ⟨z, hz, hn⟩ := hMomentL
  obtain ⟨y, hy, hyn⟩ := hGraphL
  obtain ⟨b', hb', hbn⟩ := hProbe P hη hη' hCenter hBeta hq hM hP N N' hy hy' hb hz hz'
  refine ⟨b', hb', hbn.trans ?_⟩
  gcongr

end QG.Scalar.Fields
