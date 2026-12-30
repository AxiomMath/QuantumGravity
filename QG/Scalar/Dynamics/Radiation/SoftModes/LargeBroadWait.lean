import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListBroad
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadClock
import QG.Scalar.Dynamics.Radiation.Counting.LargeBroadWaitTangent
import QG.Scalar.Dynamics.Radiation.SoftModes.PulseGraphClock

/-! Graph control and the broad comparison for a signed radial wait. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Canonical Scattering Fields QG.Spectral
open private graphBound_free_rare from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareExpansion
open private graphBound_mono_carry from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareCarry

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {f : Factors x}
    {pack : Packets x} {collision : CollisionData}

set_option maxHeartbeats 1000000 in
/-- At a centre satisfying the stage test, the signed wait transports
graphs on the full retained band and compares to free flight on the broad band. -/
theorem softBroadWait (R₀ : RadialProduct.Data pack collision f)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hControl : GraphControl x.F.energy f.radial)
    (hLower : ∀ loss : ℝ, 0 < loss → loss < 1 → ∀ m : ℕ, AppliedLowerGain R₀ S loss 0 m)
    (hUpper : RareReturnUpperInsertionGain R₀ S)
    {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hRadial : ClosingListHomogeneous (x := x) f.radial d₀)
    (hRadialInv : ClosingListHomogeneous (x := x) f.radial.symm d₀)
    (hOrders : ∀ n : ℕ, QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial univ n n ∧
      QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial.symm univ n n) :
    ∃ ε > (0 : ℝ), ∀ (M : ℕ → ℝ), (∀ i, 0 ≤ M i) →
      ∀ {L : ℕ → ℝ}, Tendsto L atTop atTop → ∀ T : ℝ, ∀ {a g : ℕ → Amp},
      (∀ᶠ n in atTop, ∃ y, SmoothEnergy y ∧ (∀ i, xNorm i y ≤ M i) ∧ Amplitude (toAmp c y) ∧
        xNorm 1 y ^ 2 * (1+(R₀.d.windows.stage (L n^5) : ℝ)) ≤ ε ∧
        a n = L n • toAmp c y) →
      (∀ᶠ n in atTop, g n = freeFlight T (a n)) →
      let U := fun n => ((pulseLabFrame x S (L n) (a n)).trans (pulseRadialWait f (L n*T))).trans
        (pulseLabFrame x S (L n) (g n)).symm
      PulseTransport x L U ∧ BroadComparison x L U (fun _ => translations x.F.charge c.hbar (-T,0)) := by
  have hOrder : QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial univ 1 1 := by
    simpa only [Nat.cast_one] using (hOrders 1).1
  obtain ⟨εGraph,hεGraph,hGraph⟩ := softReached_moving_clock R₀ S hF
    (hLower (1/2) (by norm_num) (by norm_num)) hUpper hd₀ hRadial hRadialInv hOrders
  obtain ⟨εFlight,hεFlight,hFlight⟩ := softBroadFlight R₀ S hF hControl hLower hUpper hOrder
  refine ⟨min εGraph εFlight,lt_min hεGraph hεFlight,?_⟩
  intro M hM L hL T a g hPos hg U
  have hScale (l : ℝ) : x.F.scaling l = S.scaling l := by rw [hF]; rfl
  have hClock {n : ℕ} {y : Amp} (ha : a n = L n • toAmp c y) (hg' : g n = freeFlight T (a n))
      (v : x.H.E) : U n v = softMovingClock f S (L n) T (L n • toAmp c y) v := by
    simp only [U,LinearIsometryEquiv.trans_apply,pulseLabFrame,LinearIsometryEquiv.symm_trans,
      hScale,hg',ha,pulseRadialWait_apply,softMovingClock]
  refine ⟨?_,⟨?_,?_⟩⟩
  · intro m _ ξ hξ
    obtain ⟨k,hk,hRun⟩ := hGraph m hξ
    refine ⟨k,hk,?_⟩
    filter_upwards [hL.eventually (hRun M hM |T|),hPos,hg] with n hRun hPos hg
    intro R hR hRange v D hv hTop
    obtain ⟨y,hy,hY,ha,hStage,hLabel⟩ := hPos
    rw [hClock hLabel hg v]
    exact hRun hy hY ha (hStage.trans (min_le_left _ _)) hR hRange hv hTop le_rfl
  · intro m _ ξ hξ
    refine ⟨m,le_rfl,?_⟩
    filter_upwards [hL.eventually_ge_atTop 1] with n hn
    intro R hR _ v D hv hTop
    have hD := (norm_nonneg _).trans hv
    rw [translations_time]
    apply graphBound_mono_carry _ (graphBound_free_rare T hTop)
    rw [mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg hD (by positivity)) (Real.one_le_rpow hn hξ.le)
  · intro ξ hξ
    obtain ⟨k,hk,hRun⟩ := hFlight M hM |T|
    refine ⟨k,hk,?_⟩
    filter_upwards [hL.eventually hRun,hPos,hg,hL.eventually_ge_atTop 1] with n hRun hPos hg hn
    intro R hR hRange v D hv hTop
    obtain ⟨y,hy,hY,ha,hStage,hLabel⟩ := hPos
    have hD := (norm_nonneg _).trans hv
    rw [hClock hLabel hg v,translations_time]
    refine (hRun hy hY ha (hStage.trans (min_le_right _ _)) hR hRange hv hTop T le_rfl).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hn (by linarith)) (by positivity)) hD

end QG.Scalar.Dynamics.Radiation
