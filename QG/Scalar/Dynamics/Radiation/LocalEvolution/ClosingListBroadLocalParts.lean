import QG.Scalar.Dynamics.Radiation.LocalEvolution.SharpBroadLocalTail
import QG.Scalar.Dynamics.Radiation.LocalEvolution.ClosingListBroadLocalGaps
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellImpulseProjection

/-! Simultaneous low and high energy cuts on a partial local orbit. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Laboratory (NewtonLocalGroup newtonLocalVacuum)
open private impulseActiveObservable impulseActiveWeight
  from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocalGraph
open private impulse_shell_projection_norm from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseShell

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

private theorem broad_local_active_event (c : Constants) {B : Set ℝ} (hB : MeasurableSet B)
    (a : ℝ) (u : completedHilbert.E) (m : ℕ) :
    let E := impulseActiveEnergy completedSectors c.hbar (hB.preimage continuous_norm.measurable)
    ∀ᵐ k ∂volume, completedSectors.wave m (E.P (Iic a) u) k =
      if (∑ i, if ‖k i‖ ∈ B then c.hbar*‖k i‖ else 0) ≤ a then completedSectors.wave m u k else 0 := by
  intro E
  let Benergy := impulseActiveObservable c.hbar (hB.preimage continuous_norm.measurable)
  have hWave := Benergy.spectral_event completedSectors (Iic a) measurableSet_Iic m u
  filter_upwards [hWave] with k hk
  change completedSectors.wave m (E.P (Iic a) u) k =
    (if (∑ i, impulseActiveWeight c.hbar {p : Space3 | ‖p‖ ∈ B} (k i)) ∈ Iic a
      then completedSectors.wave m u k else 0) at hk
  simpa only [impulseActiveWeight, indicator_apply, mem_ofPred_eq, mem_Iic] using hk

private theorem broad_local_active_fixed (c : Constants) {B : Set ℝ} (hB : MeasurableSet B)
    {a : ℝ} {u : completedHilbert.E}
    (h : ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m u k ≠ 0 →
      (∑ i, if ‖k i‖ ∈ B then c.hbar*‖k i‖ else 0) ≤ a) :
    (impulseActiveEnergy completedSectors c.hbar (hB.preimage continuous_norm.measurable)).P
      (Iic a) u = u := by
  apply completedSectors.ext
  intro m
  filter_upwards [broad_local_active_event c hB a u m, h m] with k hk hs
  by_cases hZero : completedSectors.wave m u k = 0
  · simpa only [hZero, ite_self] using hk
  · exact hk.trans (ite_eq_left (hs hZero))

private theorem broad_local_active_support (c : Constants) {B : Set ℝ} (hB : MeasurableSet B)
    (a : ℝ) (u : completedHilbert.E) (m : ℕ) :
    let E := impulseActiveEnergy completedSectors c.hbar (hB.preimage continuous_norm.measurable)
    ∀ᵐ k ∂volume, completedSectors.wave m (E.P (Iic a) u) k ≠ 0 →
      completedSectors.wave m u k ≠ 0 ∧ (∑ i, if ‖k i‖ ∈ B then c.hbar*‖k i‖ else 0) ≤ a := by
  intro E
  filter_upwards [broad_local_active_event c hB a u m] with k hk hn
  have he : (∑ i, if ‖k i‖ ∈ B then c.hbar*‖k i‖ else 0) ≤ a := by
    by_contra hNot
    exact hn (hk.trans (ite_eq_right hNot))
  exact ⟨fun hZero => hn ((hk.trans (ite_eq_left he)).trans hZero), he⟩

private theorem broad_local_leg_sum_mono (c : Constants) {m : ℕ} (k : Shell m)
    {P Q : Space3 → Prop} (hPQ : ∀ p, P p → Q p) :
    (∑ i, if P (k i) then c.hbar*‖k i‖ else 0) ≤
      ∑ i, if Q (k i) then c.hbar*‖k i‖ else 0 := by
  apply Finset.sum_le_sum
  intro i _
  by_cases hp : P (k i)
  · rw [ite_eq_left hp, ite_eq_left (hPQ _ hp)]
  · rw [ite_eq_right hp]
    split
    · exact mul_nonneg c.quantum.le (norm_nonneg _)
    · exact le_rfl

variable {c : Constants} {N j₀ : ℕ} {η : ℝ} {W : Windows} {C : WickVertexCubeFamily N}
    {Z : Choice c C 25 η j₀ W} {F : Bool → NewtonLocalGroup c}

/-- Low and high cutoffs at separate square gaps give a joint support approximation. -/
theorem BroadLocalLimits.parts (lim : BroadLocalLimits Z F) :
    ∀ᶠ K : ℕ in atTop, ∀ b : Bool, K % 2 = b.toNat →
      ∀ U V : ℕ, U % 2 = b.toNat → V % 2 = b.toNat →
      ∀ {θ τ H A H' A' g d g' : ℝ}, 0 ≤ θ →
        2*θ*(2*Z.window.C₁/(2:ℝ)^(K*K)) ≤ 1 →
        2*1*(2*Z.window.C₁/(2:ℝ)^(K*K)) ≤ 1 → |τ| ≤ c.hbar⁻¹ → 0 ≤ A' → 0 ≤ d →
        let T (j : ℕ) := c.hbar*(6/(2:ℝ)^(j*j))
        H ≤ T U → T U ≤ H' → g' ≤ T V → T V < g →
        ∀ {v}, newtonLocalVacuum K v = v →
          (∀ m, ∀ᵐ k ∂volume, completedSectors.wave m v k ≠ 0 →
            (∑ i, if H < c.hbar*‖k i‖ then c.hbar*‖k i‖ else 0) ≤ A ∧
            (∑ i, if c.hbar*‖k i‖ < g then c.hbar*‖k i‖ else 0) ≤ d) →
        let y := (F b).flow τ v
        ∃ z, ‖y-z‖ ≤ (Real.exp (θ*(A-(99999/100000)*A')) +
            Real.exp (1*(d-(99999/100000)*(2*d))))*‖v‖ ∧ ‖z‖ ≤ ‖y‖ ∧
          ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m z k ≠ 0 →
            completedSectors.wave m y k ≠ 0 ∧
            (∑ i, if H' < c.hbar*‖k i‖ then c.hbar*‖k i‖ else 0) ≤ A' ∧
            (∑ i, if c.hbar*‖k i‖ < g' then c.hbar*‖k i‖ else 0) ≤ 2*d := by
  filter_upwards [lim.active] with K hActive
  intro b hK U V hU hV θ τ H A H' A' g d g' hθ hStep hStep₁ hτ hA' hd T hHU hUH hGV hVG v hv hs y
  let rU := 6/(2:ℝ)^(U*U)
  let rV := 6/(2:ℝ)^(V*V)
  have highMeas : MeasurableSet (Ioi rU) := measurableSet_Ioi
  have lowMeas : MeasurableSet (Iic rV) := measurableSet_Iic
  let high := impulseActiveEnergy completedSectors c.hbar (highMeas.preimage continuous_norm.measurable)
  let low := impulseActiveEnergy completedSectors c.hbar (lowMeas.preimage continuous_norm.measurable)
  let P := high.P (Iic A')
  let Q := low.P (Iic (2*d))
  have hHighFix : high.P (Iic A) v = v := by
    apply broad_local_active_fixed c highMeas
    intro m
    filter_upwards [hs m] with k hk hn
    refine (broad_local_leg_sum_mono c k (P := fun p => ‖p‖ ∈ Ioi rU)
      (Q := fun p => H < c.hbar*‖p‖) ?_).trans (hk hn).1
    intro p hp
    exact hHU.trans_lt (mul_lt_mul_of_pos_left (mem_Ioi.mp hp) c.quantum)
  have hLowFix : low.P (Iic d) v = v := by
    apply broad_local_active_fixed c lowMeas
    intro m
    filter_upwards [hs m] with k hk hn
    refine (broad_local_leg_sum_mono c k (P := fun p => ‖p‖ ∈ Iic rV)
      (Q := fun p => c.hbar*‖p‖ < g) ?_).trans (hk hn).2
    intro p hp
    exact (mul_le_mul_of_nonneg_left (mem_Iic.mp hp) c.quantum.le).trans_lt hVG
  have hHighTail := hActive b hK highMeas
    (fun i hi => (broad_local_gap_sets Z.window Z.start b U hU i hi).1)
    hθ hStep hA' hτ hv hHighFix
  have hLowTail := hActive b hK lowMeas
    (fun i hi => (broad_local_gap_sets Z.window Z.start b V hV i hi).2)
    (θ := 1) (a := d) (d := 2*d) zero_le_one hStep₁ (mul_nonneg (by norm_num) hd) hτ hv hLowFix
  have hHigh : ‖y-P y‖ ≤ Real.exp (θ*(A-(99999/100000)*A'))*‖v‖ := by
    change ‖y-high.P (Iic A') y‖ ≤ _
    rw [shell_impulse_projection_error high measurableSet_Iic, compl_Iic]
    exact hHighTail
  have hLow : ‖y-Q y‖ ≤ Real.exp (1*(d-(99999/100000)*(2*d)))*‖v‖ := by
    change ‖y-low.P (Iic (2*d)) y‖ ≤ _
    rw [shell_impulse_projection_error low measurableSet_Iic, compl_Iic]
    exact hLowTail
  have hP (u : completedHilbert.E) : ‖P u‖ ≤ ‖u‖ :=
    impulse_shell_projection_norm high measurableSet_Iic u
  have hQ (u : completedHilbert.E) : ‖Q u‖ ≤ ‖u‖ :=
    impulse_shell_projection_norm low measurableSet_Iic u
  refine ⟨P (Q y), ?_, (hP _).trans (hQ _), ?_⟩
  · calc
      _ ≤ ‖y-P y‖ + ‖P y-P (Q y)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ‖y-P y‖ + ‖y-Q y‖ := add_le_add le_rfl (by rw [← map_sub]; exact hP _)
      _ ≤ _ := by rw [add_mul]; exact add_le_add hHigh hLow
  · intro m
    filter_upwards [broad_local_active_support c highMeas A' (Q y) m,
      broad_local_active_support c lowMeas (2*d) y m] with k hHigh hLow hn
    obtain ⟨hQy, hHighSum⟩ := hHigh hn
    obtain ⟨hY, hLowSum⟩ := hLow hQy
    refine ⟨hY, ?_, ?_⟩
    · refine (broad_local_leg_sum_mono c k (P := fun p => H' < c.hbar*‖p‖)
        (Q := fun p => ‖p‖ ∈ Ioi rU) ?_).trans hHighSum
      intro p hp
      exact (mul_lt_mul_iff_right₀ c.quantum).mp (hUH.trans_lt hp)
    · refine (broad_local_leg_sum_mono c k (P := fun p => c.hbar*‖p‖ < g')
        (Q := fun p => ‖p‖ ∈ Iic rV) ?_).trans hLowSum
      intro p hp
      exact ((mul_lt_mul_iff_right₀ c.quantum).mp ((hp.trans_le hGV : c.hbar*‖p‖ < c.hbar*rV))).le

end QG.Scalar.Dynamics.Radiation
