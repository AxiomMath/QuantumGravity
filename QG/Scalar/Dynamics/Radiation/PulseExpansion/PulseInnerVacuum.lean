import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInnerWord
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftVacuum
import QG.Scalar.Fields.Returns.Closing.RareReturnComplementGraph

/-! The signed pulse on vacuum at arbitrarily small strength. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering QG.Spectral Fields
open private assigned_spectral_vacuum from QG.Scalar.Fields.Returns.Closing.RareReturnComplementGraph
open private fieldMap_preserves_vacuum from QG.Scalar.Fields.Returns.Closing.RareReturnKickPower
open private pulse_cut_exact from QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInnerWord
open private soft_wait_cut from QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInner

variable {c : Constants} {x : Realized c} {f : Factors x}

/-- The entire spectral error on vacuum is the clock error evaluated on
the literal kicked vacuum. The two final factors cancel by isometry. -/
theorem innerPulse_vacuum_distance (w : Field x) (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B) (ha : Assigned x f)
    (T : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z))
    (Z : Unitary x.H x.H) (hZ : Z S.vac = S.vac)
    {L : ℝ} (hL : 0 < L) (b : ℝ) :
    let a := amplitude c.hbar z
    let u := A.W S B ((L*b) • dilate L a) S.vac
    let U := x.J.trans x.energyMap
    let P := innerIdentification x Z U L
    let d := closingPulse c T z hz
    ‖closingSpectralRun w d L b x.F.o - P (innerPulse x A S B Z T a L b S.vac)‖ =
      ‖U.symm (x.F.free (L*T) (U u)) - Z.symm (x.F.free (L*T) (Z u))‖ := by
  intro a u U P d
  let V := x.F.scaling L
  let last := rareReturnOutgoingClosingLast A S B T a L b
  let W (Y : Unitary x.H x.H) := Y.symm (x.F.free (L*T) (Y u))
  have hF : x.F = S.fock c.hbar := by change x.θ.boundary.fock = _; rw [hx]; rfl
  have ho : x.o = S.vac := by rw [show x.o = x.F.o from x.Q.vacuum,hF]; rfl
  have hV : V S.vac = S.vac := by rw [← ho]; exact scaling_vacuum x hL
  have hJ : x.J.symm S.vac = S.vac := by
    rw [← ho]; exact x.J.symm_apply_eq.mpr (fieldMap_preserves_vacuum ha).symm
  have hCut : exitRun w d L b x.o = x.J (last (W U)) := by
    have h := pulse_cut_exact w A S B hx T z hz hL b S.vac
    dsimp only [rareReturnOutgoingClosingInput, rareReturnOutgoingClosingWait] at h
    rw [hV, hJ, ← hF] at h
    rwa [ho]
  have hModel : P (innerPulse x A S B Z T a L b S.vac) = V.symm (U (last (W Z))) := by
    simp only [P,innerPulse,innerIdentification,LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.symm_apply_apply,
      show x.F.scaling L S.vac = S.vac from hV,Z.symm_apply_eq.mpr hZ.symm]
    rfl
  rw [closingSpectralRun_vacuum w d (assigned_spectral_vacuum ha) hL,hCut,hModel]
  change ‖V.symm (U (last (W U))) - V.symm (U (last (W Z)))‖ = _
  rw [← map_sub,V.symm.norm_map,← map_sub,U.norm_map,← map_sub,last.norm_map]

private theorem soft_wait_vacuum (U Z : Unitary x.H x.H) (u v : x.H.E) (α : ℂ)
    (hU : U x.o = x.o) (hZ : Z x.o = x.o) (t : ℝ) {a d : ℝ}
    (ha : ‖u-α • x.o-v‖ ≤ a)
    (hd : ‖U.symm (x.F.free t (U v)) - Z.symm (x.F.free t (Z v))‖ ≤ d) :
    ‖U.symm (x.F.free t (U u)) - Z.symm (x.F.free t (Z u))‖ ≤ 2*a+d := by
  have h := soft_wait_cut U Z t (u-α • x.o) v ha hd
  simpa only [map_sub,map_smul,hU,hZ,free_vacuum,U.symm_apply_eq.mpr hU.symm,
    Z.symm_apply_eq.mpr hZ.symm,sub_sub_sub_cancel_right] using h

private theorem soft_wait_vacuum_rate (K : ℝ) (_hK : 0 ≤ K)
    {G : ℝ → ℝ} (hG : subpower atTop id G 0) (hG₀ : ∀ L, 0 ≤ G L) :
    ∀ᶠ L : ℝ in atTop, ∀ b : ℝ,
      2*(G L/L^1*|b|) + K*L^(-2+(1/8:ℝ))*(1:ℝ)^3*(G L*(L*|b|)) ≤
        L^(-(1/2:ℝ))*|b| := by
  filter_upwards [eventually_ge_atTop (1:ℝ),hG (1/8) (by norm_num),
    (tendsto_rpow_atTop (by norm_num : 0 < (1/4:ℝ))).eventually_ge_atTop (2+K)]
    with L hL hg hk
  intro b
  have hl := zero_lt_one.trans_le hL
  have h₀ := hG₀ L
  rw [id_eq,zero_add,abs_of_nonneg h₀] at hg
  have h₁ : 1/L ≤ L^(-1+(1/8:ℝ)) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have h₂ : L^(-2+(1/8:ℝ))*L = L^(-1+(1/8:ℝ)) := by
    conv_lhs => rhs; rw [← Real.rpow_one L]
    rw [← Real.rpow_add hl]; congr 1; norm_num
  calc
    _ = (2*(1/L) + K*(L^(-2+(1/8:ℝ))*L))*G L*|b| := by ring
    _ ≤ (2*L^(-1+(1/8:ℝ)) + K*L^(-1+(1/8:ℝ)))*G L*|b| := by rw [h₂]; gcongr
    _ = (2+K)*L^(-1+(1/8:ℝ))*G L*|b| := by ring
    _ ≤ L^(1/4:ℝ)*L^(-1+(1/8:ℝ))*L^(1/8:ℝ)*|b| := by gcongr
    _ = _ := by rw [← Real.rpow_add hl,← Real.rpow_add hl]; norm_num

set_option maxHeartbeats 1200000 in
/-- The constant is uniform as the strength tends to zero with L fixed.
This gives the derivative comparison as well as the vector estimate. -/
theorem innerPulse_small_vacuum (w : Field x) (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B) (ha : Assigned x f)
    (T : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z))
    (Z : Unitary x.H x.H) (hZ : Z S.vac = S.vac) (hClock : SoftClockBound x Z) :
    ∀ᶠ L : ℝ in atTop, ∀ b : ℝ, |L*b| ≤ 1 →
      let U := x.J.trans x.energyMap
      let a := amplitude c.hbar z
      let P := innerIdentification x Z U L
      let d := closingPulse c T z hz
      ‖closingSpectralRun w d L b x.F.o - P (innerPulse x A S B Z T a L b S.vac)‖ ≤
        L^(-(1/2:ℝ))*|b| := by
  have hF : x.F = S.fock c.hbar := by change x.θ.boundary.fock = _; rw [hx]; rfl
  have ho : x.o = S.vac := by rw [show x.o = x.F.o from x.Q.vacuum,hF]; rfl
  have hU : (x.J.trans x.energyMap) x.o = x.o := by
    rw [LinearIsometryEquiv.trans_apply,fieldMap_preserves_vacuum ha,
      assigned_spectral_vacuum ha,← x.Q.vacuum]
  obtain ⟨η,hη,m,K,hK,hPrice⟩ := hClock (1/8) (by norm_num)
  obtain ⟨G,hG,hG₀,hKick⟩ := softVacuum_firstKick A S hF B hz hη.1 m 1
  have hT := div_nonneg (abs_nonneg T) c.quantum.le
  filter_upwards [eventually_ge_atTop (1:ℝ),hPrice,hKick,
    soft_wait_vacuum_rate (K*(1+|T|/c.hbar)) (by positivity) hG hG₀]
    with L hL hPrice hKick hRate
  intro b hb U a P d
  have hl := zero_lt_one.trans_le hL
  obtain ⟨α,v,hCap,⟨y,hy,hyN⟩,hDist⟩ := hKick b hb
  have h := hPrice 1 le_rfl (Real.one_le_rpow hL (by norm_num)) hCap hy T
  rw [innerPulse_vacuum_distance w A S B hx ha T z hz Z hZ hl b]
  have hDist' : ‖A.W S B ((L*b) • dilate L a) S.vac - α • x.o - v‖ ≤ G L/L^1*|b| := by
    rw [ho]; exact hDist
  refine (soft_wait_vacuum U Z _ _ α hU (by rwa [ho]) _ hDist' h).trans ((le_trans ?_ (hRate b)))
  gcongr

end QG.Scalar.Dynamics.Radiation
