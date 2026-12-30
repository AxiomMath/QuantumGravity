import QG.Scalar.Laboratory.Newton.Localizers.NewtonLocalGroup
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftColourActiveTail

/-! Literal local-colour limits and a uniform upper active-energy tail
at partial local times. -/

noncomputable section

open Filter MeasureTheory Set NormedSpace
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredSplitting (Choice ramp profile profile_spec profile_edges)
open QG.Scalar.Laboratory (NewtonLocalGroup newtonLocalVacuum)
open private radialDyad_tendsto from QG.Scalar.Integration.Operations.DyadicClockMesh

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

/-- The literal finite prefixes converge to each installed local colour
at the original Stone time. -/
def BroadLocalLimits {c : Constants} {N j₀ : ℕ} {η : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} (Z : Choice c C 25 η j₀ W)
    (F : Bool → NewtonLocalGroup c) : Prop :=
    let w := Z.window
    let r (n : ℕ) := (2 : ℝ)^(w.d+n)
    let ℓ (n : ℕ) := wickVertexDyadicStageLength (w.J n)
    let D (j : ℕ) := (2*w.C₁+1)*((j : ℝ)+1)
    ∃ (U : Fin 2 → ℕ → ℕ → Op completedHilbert)
      (Y : Fin 2 → ℕ → ℝ → Unitary completedHilbert completedHilbert),
      (∀ i j n u v, ⟪u, U i j n v⟫_ℂ =
        wickVertexDyadic_windowForm C c (ramp c) (profile c) (r n) (ℓ n) (w.I n)
          completedSectors (w.cap n) (w.F n) (D j) u v) ∧
      (∀ i M (t : ℝ) (u : completedHilbert.E),
        let B (j : ℕ) := ∑ n ∈ wickVertexDyadic_colourBlockPrefix w.d i M,
          wickVertexDyadic_projectedShell completedSectors c.hbar (w.C₁/r n) (w.C₂/(r n)^2)
            (U i j n + (U i j n).adjoint)
        Tendsto (fun j => exp (((t : ℂ) * Complex.I) • B j) u) atTop (𝓝 (Y i M t u))) ∧
      ∀ (b : Bool) (u : completedHilbert.E),
        TendstoUniformly (fun M t => Y (if b then 1 else 0) M (-t/c.hbar) u)
          (fun t => (F b).flow (-t/c.hbar) u) atTop

/-- At sufficiently late square-block gaps, a whole-block active band
retains the exponential tail at every signed partial local time. -/
theorem BroadLocalLimits.active {c : Constants} {N j₀ : ℕ} {η : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} {Z : Choice c C 25 η j₀ W}
    {F : Bool → NewtonLocalGroup c} (lim : BroadLocalLimits Z F) :
    ∀ᶠ K : ℕ in atTop, ∀ (b : Bool), K % 2 = b.toNat →
      ∀ {B : Set ℝ} (hB : MeasurableSet B),
        (∀ i, Nat.sqrt (Z.window.d+i) % 2 = b.toNat →
          let A := wickVertexDyadic_annulus (r (Z.window.d+i))
            (wickVertexDyadicStageLength (Z.window.J i))
          A ⊆ {k | ‖k‖ ∈ B} ∨ Disjoint A {k | ‖k‖ ∈ B}) →
        let E := impulseActiveEnergy completedSectors c.hbar (hB.preimage continuous_norm.measurable)
        ∀ {θ a d τ : ℝ}, 0 ≤ θ → 2*θ*(2*Z.window.C₁/(2:ℝ)^(K*K)) ≤ 1 →
          0 ≤ d → |τ| ≤ c.hbar⁻¹ →
          ∀ {v : completedHilbert.E}, newtonLocalVacuum K v = v → E.P (Iic a) v = v →
            ‖E.P (Ioi d) ((F b).flow τ v)‖ ≤ Real.exp (θ*(a-(99999/100000)*d))*‖v‖ := by
  obtain ⟨U, Y, hU, hY, hLimit⟩ := lim
  let w := Z.window
  obtain ⟨Q, hQ, hTail⟩ := colour_active_tail (H := completedHilbert) C (ramp c)
    (profile_spec c).1 (profile_edges c).1 (profile_edges c).2 w
  have hℏ := c.quantum
  have hQ₁ : 0 < Q+1 := by positivity
  let B₀ := c.hbar / 100000 / (Q+1)
  have hB₀ : 0 < B₀ := by dsimp only [B₀]; positivity
  obtain ⟨jmin, _, hStage⟩ := wickVertexDyadic_graphStage_uniform 122 hB₀
  have hClock : Tendsto (fun n : ℕ => (W.stage (r n) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (W.unbounded.comp radialDyad_tendsto)
  obtain ⟨nmin, hnmin⟩ := eventually_atTop.mp (hClock.eventually_ge_atTop jmin)
  filter_upwards [eventually_ge_atTop nmin] with K hK
  intro b hParity B hB hSplit E θ a d τ hθ hStep hd hτ v hv hEnergy
  let i : Fin 2 := if b then 1 else 0
  have hi : i.val = b.toNat := by cases b <;> rfl
  let Bad := Ioi (6/(2:ℝ)^(K*K))
  let removed (n : ℕ) := Nat.sqrt (w.d+n) < K
  have hBad : MeasurableSet Bad := measurableSet_Ioi
  obtain ⟨hHard, hSoft⟩ := rareReturn_closing_colour_radial_gap w Z.start i K
    (hParity.trans hi.symm)
  have hPrice (n : ℕ) (hn : K ≤ Nat.sqrt (w.d+n)) :
      wickVertexDyadicStageLength (w.J n)^122 *
        Real.sqrt ((w.cap n : ℝ)+1)/(2:ℝ)^(w.d+n) ≤ B₀ := by
    have hRadius : K*K ≤ w.d+n := by
      simpa only [pow_two] using Nat.le_sqrt'.mp hn
    have hJ : jmin ≤ w.J n := by
      rw [show w.J n = W.stage (r (w.d+n)) from Z.scheduled.index n]
      exact hnmin _ (hK.trans ((Nat.le_mul_self K).trans hRadius))
    have hTwo : (2 : ℝ) ≤ r (w.d+n) := by
      have hStart : 25 ≤ w.d := Z.start
      simpa only [r, pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (show 1 ≤ w.d+n by omega)
    have hCap : (w.cap n : ℝ) ≤ 2*(r (w.d+n))^2*(w.J n)^(-1/8 : ℝ) := by
      rw [show w.cap n = 2*QG.Scalar.Integration.RegisteredSplitting.occupation (r (w.d+n)) (w.J n)
        from Z.scheduled.cap n, QG.Scalar.Integration.RegisteredSplitting.occupation, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
      have hJ₀ : 0 ≤ w.J n := (by norm_num : (0 : ℝ) ≤ 3).trans (w.stage n).1
      exact mul_le_mul_of_nonneg_left
        (Nat.floor_le (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hJ₀ _))) (by norm_num)
    exact hStage hTwo hJ (w.stage n).2 hCap
  have hBound := hTail completedSectors i K hB hBad removed (U i) (Y i)
    (fun t => (F b).flow (-t/c.hbar))
    (fun n hn => hSplit n (hn.trans hi))
    hHard (fun n hn h => hSoft n hn (le_of_not_gt h))
    (fun _ _ h _ => le_of_not_gt h) (hU i) (hY i) (hLimit b)
    hB₀.le (fun n _ hn => hPrice n hn) (b := d) hθ hStep (-τ*c.hbar) v hv hEnergy
  have hTime : -(-τ*c.hbar)/c.hbar = τ := by
    rw [neg_mul, neg_neg, mul_div_cancel_right₀ _ hℏ.ne']
  have hAbs : |(-τ*c.hbar)/c.hbar| = |τ| := by
    rw [mul_div_cancel_right₀ _ hℏ.ne', abs_neg]
  rw [hTime, hAbs] at hBound
  have hProduct : Q*B₀ ≤ c.hbar/100000 := by
    calc
      _ ≤ (Q+1)*B₀ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hB₀.le
      _ = c.hbar/100000 := by
        dsimp only [B₀]
        rw [mul_comm, div_mul_cancel₀ _ hQ₁.ne']
  have hSmall : |τ| * (Q*B₀) ≤ 1/100000 := by
    calc
      _ ≤ c.hbar⁻¹*(c.hbar/100000) :=
        mul_le_mul hτ hProduct (mul_nonneg hQ hB₀.le) (inv_nonneg.mpr hℏ.le)
      _ = _ := by field_simp [hℏ.ne']
  have hExp : (99999/100000 : ℝ) ≤ Real.exp (-(|τ| * (Q*B₀))) := by
    linarith only [hSmall, Real.add_one_le_exp (-(|τ| * (Q*B₀)))]
  refine hBound.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _))
  have hGain := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp hθ) hd
  rw [mul_sub]
  linarith only [hGain]

end QG.Scalar.Dynamics.Radiation
