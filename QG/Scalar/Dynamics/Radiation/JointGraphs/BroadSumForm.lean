import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadShellForm
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadJointFamily
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadShellBounds

/-! Sum the two classes of retained shells at a fixed date. The integrable
two-sided weight absorbs the number of dyads even if the meeting radius
increases arbitrarily slowly. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ} {C : WickVertexCubeFamily N} {w : SplittingWindows N c}

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "Ec" => (completedSectors.fock c.hbar).energy
set_option quotPrecheck false in
local notation "CoreJ" => movingEnergyCore Jc
set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ CoreJ

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {δ a : ℝ} {E : Spectrum completedHilbert}

theorem broad_joint_sum_form (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (hδ : 0 < δ) (ha : 0 < a) (hE : E = Jc ∨ E = Ec) (p : ℕ) (hp : 1 ≤ p) :
    ∃ K ≥ (0:ℝ), ∀ {l A : ℝ} {hl : 1 ≤ l} {y : Amp}, SmoothEnergy y →
      BroadShellBounds w l y p A → ∀ {hf : Amplitude (toAmp c y)} {j : ℕ} {b : Bool} {Y : EndJ},
      BroadJointSum C w δ a j b hl hf Y → BroadImaginary Jc E p Y (K*A^131) := by
  obtain ⟨K,hK,h⟩ := broad_shell_form C w hδ ha hE p hp
  refine ⟨16*K,by positivity,?_⟩
  intro l A hl y hy hA hf j b Y hY
  obtain ⟨I,hI,T,Q,hT,hQ,rfl⟩ := hY
  let M := (I.filter fun i => r (w.d+i) < l^(102/100:ℝ)).filter
    fun i => l^(98/100:ℝ) ≤ r (w.d+i)
  let N' := I.filter fun i => l^(102/100:ℝ) ≤ r (w.d+i)
  let price (i : ℕ) := K*A^131*Real.sqrt
    (min (l/idealColourCutRadius w i) (idealColourCutRadius w i/l))
  have hCut (i : ℕ) (hi : i ∈ I) : idealColourCutRadius w i ≤ l^32 := ((hI i).mp hi).2
  have h₁ := BroadImaginary.sum M (M := price) (T := T) fun i hi =>
    h hl hy hA (hf := hf) j i (hCut i (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1)
      (T i) (.inl (hT i hi))
  have h₂ := BroadImaginary.sum N' (M := price) (T := Q) fun i hi =>
    h hl hy hA (hf := hf) j i (hCut i (Finset.mem_filter.mp hi).1) (Q i) (.inr (hQ i hi))
  have hA₀ := zero_le_one.trans hA.one
  have hPrice (S : Finset ℕ) : ∑ i ∈ S, price i ≤ K*A^131*8 := by
    unfold price
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (broad_half_sum w (zero_lt_one.trans_le hl) S) (by positivity)
  exact (h₁.add h₂).mono ((add_le_add (hPrice M) (hPrice N')).trans_eq (by ring))

private theorem broad_sum_log {L F : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (hF : subpower atTop (fun n => Real.log (L n)) F 0) {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) :
    ∀ᶠ n in atTop, K * (F n)^131 ≤ ε * Real.log (L n) := by
  have hLog : Tendsto (fun n => Real.log (L n)) atTop atTop := Real.tendsto_log_atTop.comp hL
  filter_upwards [hF (1/262) (by norm_num),hLog.eventually_gt_atTop 0,
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp hLog).eventually_ge_atTop (K/ε)]
    with n hn hpos h
  rw [zero_add] at hn
  have hPower : (F n)^131 ≤ Real.log (L n)^(1/2:ℝ) := by
    refine (le_abs_self _).trans ?_
    rw [abs_pow]
    refine (pow_le_pow_left₀ (abs_nonneg _) hn 131).trans_eq ?_
    rw [← Real.rpow_mul_natCast hpos.le]
    norm_num
  have hK' : K ≤ ε * Real.log (L n)^(1/2:ℝ) := by
    rw [mul_comm,← div_le_iff₀ hε]
    exact h
  calc
    _ ≤ K * Real.log (L n)^(1/2:ℝ) := mul_le_mul_of_nonneg_left hPower hK
    _ ≤ (ε * Real.log (L n)^(1/2:ℝ)) * Real.log (L n)^(1/2:ℝ) :=
      mul_le_mul_of_nonneg_right hK' (Real.rpow_nonneg hpos.le _)
    _ = _ := by rw [mul_assoc,← Real.rpow_add hpos]; norm_num

end QG.Scalar.Dynamics.Radiation
