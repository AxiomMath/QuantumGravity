import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInnerVacuum

/-! Strength-relative spectral comparison along every bounded-count path. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering QG.Spectral Fields
open private fieldMap_preserves_vacuum from QG.Scalar.Fields.Returns.Closing.RareReturnKickPower
open private assigned_spectral_vacuum from QG.Scalar.Fields.Returns.Closing.RareReturnComplementGraph

variable {c : Constants} {x : Realized c} {f : Factors x} {L b : ℕ → ℝ}

/-- The identification also fixes the vacuum for every positive scale. -/
theorem innerIdentification_vacuum (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (ha : Assigned x f) (Z : Unitary x.H x.H) (hZ : Z S.vac = S.vac)
    {l : ℝ} (hl : 0 < l) :
    innerIdentification x Z (x.J.trans x.energyMap) l S.vac = S.vac := by
  have ho : x.o = S.vac := by rw [show x.o = x.F.o from x.Q.vacuum,hF]; rfl
  have hZ' : Z.symm x.o = x.o := by rw [ho]; exact Z.symm_apply_eq.mpr hZ.symm
  rw [← ho]
  change (x.F.scaling l).symm (x.energyMap (x.J (Z.symm (x.F.scaling l x.o)))) = x.o
  rw [scaling_vacuum x hl,hZ',fieldMap_preserves_vacuum ha,assigned_spectral_vacuum ha,
    ← x.Q.vacuum,LinearIsometryEquiv.symm_apply_eq,scaling_vacuum x hl]

private theorem soft_wait_large_strength {G : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (hG : subpower atTop L G 0) (T : ℝ) :
    ∀ᶠ n in atTop, ∀ u : ℝ, 1 ≤ |L n*u| →
      |G n| * (1+|T|/c.hbar) * (L n)^(-(2:ℝ)) ≤ (L n)^(-(1/2:ℝ))*|u| := by
  filter_upwards [hL.eventually_ge_atTop 1,hG (1/4) (by norm_num),
    ((tendsto_rpow_atTop (by norm_num : 0 < (1/4:ℝ))).comp hL).eventually_ge_atTop
      (1+|T|/c.hbar)] with n hn hg ht
  intro u hu
  have hl := zero_lt_one.trans_le hn
  rw [abs_mul,abs_of_pos hl] at hu
  rw [zero_add] at hg
  have hT := div_nonneg (abs_nonneg T) c.quantum.le
  change 1+|T|/c.hbar ≤ (L n)^(1/4:ℝ) at ht
  have hu' : (L n)^(-(1:ℝ)) ≤ |u| := by
    rw [Real.rpow_neg_one, ← one_div, div_le_iff₀ hl, mul_comm]; exact hu
  calc
    _ ≤ (L n)^(1/4:ℝ)*(L n)^(1/4:ℝ)*(L n)^(-(2:ℝ)) := by gcongr
    _ = (L n)^(-(1/2:ℝ))*(L n)^(-(1:ℝ)) := by
      rw [← Real.rpow_add hl,← Real.rpow_add hl,← Real.rpow_add hl]; norm_num
    _ ≤ _ := by gcongr

/-- The same error bound across the two ranges of Volume II, including paths which cross
the threshold infinitely often and exact zero strengths. -/
theorem innerPulse_vacuum (w : Field x) (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B) (ha : Assigned x f)
    (T : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z))
    (Z : Unitary x.H x.H) (hZ : Z S.vac = S.vac) (hClock : SoftClockBound x Z)
    (hL : Tendsto L atTop atTop) (hWait : PulseInnerWait x A S B Z (amplitude c.hbar z) L b) :
    ∀ᶠ n in atTop,
      let U := x.J.trans x.energyMap
      let a := amplitude c.hbar z
      let P := innerIdentification x Z U (L n)
      let d := closingPulse c T z hz
      ‖closingSpectralRun w d (L n) (b n) x.F.o -
        P (innerPulse x A S B Z T a (L n) (b n) S.vac)‖ ≤ (L n)^(-(1/2:ℝ))*|b n| := by
  obtain ⟨G,hG,hWait⟩ := hWait
  have hF : x.F = S.fock c.hbar := by change x.θ.boundary.fock = _; rw [hx]; rfl
  have ho : x.o = S.vac := by rw [show x.o = x.F.o from x.Q.vacuum,hF]; rfl
  have hJ : x.J.symm x.o = x.o := x.J.symm_apply_eq.mpr (fieldMap_preserves_vacuum ha).symm
  have hE : ∀ᵐ e ∂x.F.energy.law x.o, e = 0 := by
    rw [show x.o = x.F.o from x.Q.vacuum]
    exact (eigenLaw x.F.energy 0 x.F.o).mp (by simpa only [zero_smul] using vacuum_energy x.F)
  filter_upwards [hL.eventually_ge_atTop 1,hWait,soft_wait_large_strength (c := c) hL hG T,
    hL.eventually (innerPulse_small_vacuum w A S B hx ha T z hz Z hZ hClock)]
    with n hn hWait hPrice hSmall
  rcases le_total |L n*b n| 1 with h|h
  · exact hSmall _ h
  have hl := zero_lt_one.trans_le hn
  have hv : rareReturnOutgoingBand x.F.energy x.o ((2:ℝ)^0) ((L n)^(9/10:ℝ)) := by
    filter_upwards [hE] with e he
    rw [he,add_zero,pow_zero,mul_one]
    exact ⟨le_rfl,by norm_num,Real.one_le_rpow hn (by norm_num)⟩
  have hu := hWait 0 (by rw [pow_zero]; exact Real.one_le_rpow hn (by norm_num)) _ hv T
  simp only [rareReturnOutgoingClosingInput,rareReturnOutgoingClosingWait,scaling_vacuum x hl,hJ,
    vacuum_norm x,← hF,pow_zero,one_pow,mul_one] at hu
  rw [ho] at hu
  dsimp only
  rw [innerPulse_vacuum_distance w A S B hx ha T z hz Z hZ hl]
  exact hu.trans (hPrice _ h)

end QG.Scalar.Dynamics.Radiation
