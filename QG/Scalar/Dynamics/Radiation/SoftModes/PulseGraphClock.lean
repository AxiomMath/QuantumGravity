import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftReached
import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickMovingLettersBase
import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickMovingGuards

/-! The physical radial wait and the changes of representation at
every reached frame on the bounded-count band. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Canonical Scattering Fields QG.Spectral
open private lowerClock_freeUnitary from QG.Scalar.Scattering.LowerClock.LowerClockInsertionEnds
open private innerPulseComoving from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealProductPulse

variable {c : Constants} {x : Realized c} {f : Factors x}
    {pack : Packets x} {collision : CollisionData} {L : ℕ → ℝ}

/-- In laboratory coordinates every occurrence of a moving frame uses
one displacement followed by the original dilation. -/
def pulseLabFrame (x : Realized c) (S : Sectors x.H) (l : ℝ) (g : Amp) : Unitary x.H x.H :=
  (S.displacement g).trans (x.F.scaling l)

def PulseTransfer (x : Realized c) (S : Sectors x.H) (L : ℕ → ℝ)
    (a b : ℕ → Amp) (U : ℕ → Unitary x.H x.H) : Prop :=
  PulseTransport x L (fun n => ((pulseLabFrame x S (L n) (a n)).trans (U n)).trans
    (pulseLabFrame x S (L n) (b n)).symm)

theorem PulseTransfer.trans {S : Sectors x.H} {a b d : ℕ → Amp}
    {U V : ℕ → Unitary x.H x.H} (hL : Tendsto L atTop atTop)
    (hu : PulseTransfer x S L a b U) (hv : PulseTransfer x S L b d V) :
    PulseTransfer x S L a d (fun n => (U n).trans (V n)) := by
  unfold PulseTransfer at *
  convert PulseTransport.trans hL hu hv using 1
  funext n
  ext u
  simp only [LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.apply_symm_apply]

theorem pulse_transfer_fixed (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (U : Unitary x.H x.H) (hU : GraphControl x.F.energy U)
    (hFix : PulseJointFix x S U) (hL : Tendsto L atTop atTop)
    {M : ℕ → ℝ} {a : ℕ → Amp}
    (hPos : ∀ᶠ n in atTop, ∃ y, PulseCentre c (L n) M y ∧ a n = L n • toAmp c y) :
    PulseTransfer x S L a a (fun _ => U) := by
  intro m _ ξ hξ
  obtain ⟨k,hk,hStep⟩ := pulseCentre_fixed_joint_graph S hF U hU hFix M m 0
  have hScale (l : ℝ) : x.F.scaling l = S.scaling l := by rw [hF]; rfl
  refine ⟨k,hk,?_⟩
  filter_upwards [hL.eventually hStep,hPos,hL.eventually_ge_atTop 1,
    ((tendsto_rpow_atTop hξ).comp hL).eventually_ge_atTop 3] with n hn hp hl hGrow
  intro R hR hRange v B hB hv
  obtain ⟨y,hy,ha⟩ := hp
  have hBound := hRange.trans (Real.rpow_le_rpow_of_exponent_le hl
    (show (9/10:ℝ) ≤ 901/1000 by norm_num))
  obtain ⟨z,hz,hzN⟩ := (hn hy hR hBound hB hv).2
  simp only [LinearIsometryEquiv.trans_apply,pulseLabFrame,hScale,ha]
  have hB₀ := (norm_nonneg _).trans hB
  refine ⟨z,hz,hzN.trans ?_⟩
  change (3:ℝ)*B*R^m ≤ (L n)^ξ*B*R^m
  change 3 ≤ (L n)^ξ at hGrow
  gcongr

theorem PulseCentre.stage {W : RadialDelay.Windows} {M : ℕ → ℝ} {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ l : ℝ in atTop, ∀ {y}, PulseCentre c l M y →
      xNorm 1 y ^ 2 * (1+(W.stage (l^5) : ℝ)) ≤ ε := by
  filter_upwards [softGuard_stage_lower W hε,eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1+ -3/20)).eventually_ge_atTop (M 1)]
    with l hBound hl hM
  intro y hy
  have hl₀ := zero_lt_one.trans_le hl
  apply (le_div_iff₀ (by positivity : 0 < 1+(W.stage (l^5):ℝ))).mp
  refine le_trans ?_ hBound
  apply le_of_mul_le_mul_left _ hl₀
  rw [Real.rpow_add hl₀, Real.rpow_one] at hM
  exact (hy.small 1).trans hM

def pulseRadialWait (f : Factors x) (t : ℝ) : Unitary x.H x.H :=
  (f.radial.trans (lowerClock_freeUnitary x t)).trans f.radial.symm

theorem pulseRadialWait_apply (f : Factors x) (t : ℝ) (v : x.H.E) :
    pulseRadialWait f t v = f.radial.symm (x.F.free t (f.radial v)) := rfl

/-- The transported graph concerns the actual signed wait at every
small centre. It allows a different reached vector at each scale. -/
def PulseWaitTransport (f : Factors x) (S : Sectors x.H) : Prop :=
  ∀ {L : ℕ → ℝ}, Tendsto L atTop atTop → ∀ (T : ℝ) {M : ℕ → ℝ} {a b : ℕ → Amp},
    (∀ᶠ n in atTop, ∃ y, PulseCentre c (L n) M y ∧ a n = L n • toAmp c y) →
    (∀ n, b n = freeFlight T (a n)) →
    PulseTransfer x S L a b (fun n => pulseRadialWait f (L n*T))

theorem pulse_wait_transport (R₀ : RadialProduct.Data pack collision f)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hLower : ∀ n : ℕ, AppliedLowerGain R₀ S (1/2) 0 n)
    (hUpper : RareReturnUpperInsertionGain R₀ S)
    {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hRadial : ClosingListHomogeneous (x := x) f.radial d₀)
    (hRadialInv : ClosingListHomogeneous (x := x) f.radial.symm d₀)
    (hOrders : ∀ n : ℕ, QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial univ n n ∧
      QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial.symm univ n n) :
    PulseWaitTransport f S := by
  obtain ⟨ε,hε,hWait⟩ := softReached_moving_clock R₀ S hF hLower hUpper hd₀ hRadial hRadialInv hOrders
  intro L hL T M a b hPos hb m _ ξ hξ
  obtain ⟨k,hk,hkWait⟩ := hWait m hξ
  let D j := Real.sqrt (M j)
  have hD (j : ℕ) : 0 ≤ D j := Real.sqrt_nonneg _
  have hScale (l : ℝ) : x.F.scaling l = S.scaling l := by rw [hF]; rfl
  refine ⟨k,hk,?_⟩
  filter_upwards [hL.eventually (hkWait D hD |T|),hPos,hL.eventually_ge_atTop 1,
    hL.eventually (PulseCentre.stage (c := c) (W := R₀.d.windows) (M := M) hε)]
    with n hWait hp hn hStage
  intro R hR hRange v B hB hv
  obtain ⟨y,hy,ha⟩ := hp
  have hY (j : ℕ) : xNorm j y ≤ D j := Real.le_sqrt_of_sq_le
    ((le_mul_of_one_le_left (sq_nonneg _) hn).trans (hy.small j))
  simp only [LinearIsometryEquiv.trans_apply,pulseLabFrame,LinearIsometryEquiv.symm_trans,
    hScale,hb,ha,pulseRadialWait_apply]
  exact hWait hy.smooth hY hy.amplitude (hStage hy) hR hRange hB hv le_rfl

end QG.Scalar.Dynamics.Radiation
