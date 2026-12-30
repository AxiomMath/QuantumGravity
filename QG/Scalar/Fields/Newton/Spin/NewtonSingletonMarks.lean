import QG.Boson.Vacuum
import QG.Scalar.Fields.Newton.Profiles.NewtonOrdinaryProbe
import QG.Scalar.Fields.Returns.Closing.RareReturnKickPower
import QG.Scalar.Fields.Reconstruction.ReadingTransfer

/-! Marked RMS control on a one-kick Newton history. -/

noncomputable section

open Filter Set
open scoped Topology Interval

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private fieldMap_preserves_vacuum from QG.Scalar.Fields.Returns.Closing.RareReturnKickPower

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

/-- The wait bound covers all shortened singleton histories, and the
ordinary vacuum probe supplies the empty mark. -/
theorem newton_singleton_marks {F : Factors x} (hF : Assigned x F)
    (w : Field x) (e : Canonical.Background x) (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B) (z h : Label)
    (hc : commutingShift h = 0) (t : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hwait : ∀ᶠ L : ℝ in atTop, ∀ s ∈ uIcc 0 t,
      rms (w.Φ (responseProbe L (amplitude c.hbar h)))
        (x.wait (L * s) (launch w z L)) (ell c (amplitude c.hbar h) (e.flow (energyData c z) s)) ε) :
    ∀ᶠ L : ℝ in atTop, MarkedFieldRms w e L ε [(z, t)] (amplitude c.hbar h) := by
  have ho : x.o = S.vac := by
    change x.C.D.S.vacuum = S.vac
    rw [x.Q.vacuum, hx]
    rfl
  have hJ : x.J S.vac = x.o := ho ▸ fieldMap_preserves_vacuum hF
  have hVac : Graph ((S.fock c.hbar).energy.power 1) S.vac S.vac := by
    simpa only [zero_add] using
      (powerOne (S.fock c.hbar).energy S.vac 0).mpr (vacuum_energy (S.fock c.hbar))
  obtain ⟨C, _, hOrd⟩ := newton_ordinary_probe_graph w A S B hx h hc
  have hDecay : Tendsto (fun L : ℝ => C / L) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul C
  filter_upwards [eventually_gt_atTop (0 : ℝ), hDecay.eventually_lt_const hε, hwait]
    with L hL hSmall hWait
  rintro p (rfl | ⟨i, hi, s, hs, rfl⟩)
  · obtain ⟨a, ha, haN⟩ := hOrd hL hVac (g := (0 : Amp)) zero_amplitude (q := (1 : ℂ)) norm_one
    have hState : (1 : ℂ) • x.J (S.scaling L (S.displacement (L • (0 : Amp)) S.vac)) = x.o := by
      simp only [smul_zero, S.displacement_zero,
        S.scaling_vac hL, hJ, one_smul]
    have hCenter : 2 * (pairAmp (0 : Amp) (amplitude c.hbar h)).im = 0 := by simp [pairAmp]
    have hEll : ell c (amplitude c.hbar h) (Canonical.follow e []) = 0 := by
      simp [Canonical.follow, ell, pairAmp]
    simp only [hState, hCenter, zero_smul, sub_zero, S.vac_norm, mul_one] at ha haN
    rw [emptyRun, hEll]
    exact ⟨a, ha, by simpa only [zero_smul, sub_zero] using haN.trans_lt hSmall⟩
  · have hi₀ : i = 0 := by simpa using hi
    subst i
    have hs' : s * t ∈ uIcc 0 t :=
      (convex_uIcc (0 : ℝ) t).smul_mem_of_zero_mem left_mem_uIcc right_mem_uIcc hs
    simpa [prefixAt, run, launch, Canonical.follow] using hWait (s * t) hs'

end QG.Scalar.Fields
