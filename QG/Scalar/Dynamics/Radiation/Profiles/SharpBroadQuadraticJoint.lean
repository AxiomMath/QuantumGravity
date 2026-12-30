import QG.Scalar.Fields.Newton.Cubic.NewtonCubicCore

/-! Joint graph and form prices for one translated quadratic at any shell radius. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields QG.Spectral
open private reached_wait_capped_power
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable {N : ℕ} {c : Constants}

/-- At fixed dilation and radius the exact translated quadratic acts on the
joint core. The prices precede the centre and the input band. -/
theorem broad_quadratic_joint (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    {L : ℝ} (hL : 1 ≤ L) (i : ℕ) :
    ∃ K : ℕ → ℝ, (∀ m, 0 ≤ K m) ∧ ∀ {f : Amp} (hf : Amplitude f),
      Amplitude (weightAmp (softConcentrationWeight c 255) (dilate L (L • f))) →
      let J := completedSectors.jointEnergy c.hbar 1
      let cost := pulseShellCost w i (dilate L (L • f))
      ∃ Q : Module.End ℂ (movingEnergyCore J),
        (∀ v, (Q v).val = (completedSectors.scaling L).symm (newtonCubicQuadratic C w i hL hf
          (newtonCubicScaled c hL (newtonJointToFree completedSectors c v)))) ∧
        (∀ m, movingCoreBound Q m (m+3) (K m * cost)) ∧
        ∀ p : ℕ, 1 ≤ p → ∀ (v : movingEnergyCore J) {t : ℝ} {y u : completedHilbert.E},
          J.P (Iic t) v.val = v.val → Graph (J.power p) v.val y →
          Graph (J.power ((p:ℝ)+p)) v.val u →
          |(⟪u,(Q v).val⟫_ℂ).im| ≤ K p*cost*‖y‖^2 := by
  let S := completedSectors
  let r := idealColourCutRadius w i
  let d := L*(2*w.C₁/r+c.hbar*(6/r))+2
  have hL₀ := zero_lt_one.trans_le hL
  have hr := zero_lt_one.trans_le (idealColourCut_radius_one w i)
  have hC₁ : 0 ≤ w.C₁ := by linarith [w.energy, c.quantum]
  have hd : 1 ≤ d := by
    have hShift : 0 ≤ L*(2*w.C₁/r+c.hbar*(6/r)) := by positivity [c.quantum]
    dsimp only [d]
    linarith
  obtain ⟨K₀,hK₀,bands⟩ := newton_cubic_bands C w
  obtain ⟨A,hA,hLift⟩ := newton_cubic_comoving c 1 d hd
  choose M hM hImag using fun p : ℕ =>
    newton_cubic_imaginary_bound (p+1) (by omega) d hd
  let B := 3*K₀*(pulseShellWidth w+r/L)
  have hB : 0 ≤ B := by dsimp only [B]; positivity [pulseShellWidth_one w]
  let K (m : ℕ) := (A m + M (m-1))*B
  refine ⟨K, fun m => mul_nonneg (add_nonneg (hA m) (hM (m-1))) hB, ?_⟩
  intro f hf hW J cost
  let E := S.jointEnergy (L*c.hbar) 1
  let E₀ := (S.fock (L*c.hbar)).energy
  let D := (idealColourEnergyPower S c).domain
  let U := S.scaling L
  let T := newtonCubicQuadratic C w i hL hf
  have hX : Amplitude (dilate L (L • f)) := dilate_valid hL₀ (line_valid hf L)
  have hBand : PulseQuadraticBand S c T r (pulseShellWidth w) (K₀*cost) := by
    unfold T
    rw [newton_cubic_quadratic_eq C w i hL hf hW]
    exact (bands i).2.2.2 hX hW
  have hc : 0 ≤ cost := pulseShellCost_nonnegative _ _ _
  have hPrice : 0 ≤ B*cost := mul_nonneg hB hc
  have hE := S.joint_nonnegative (mul_pos hL₀ c.quantum) zero_le_one
  have hCap (t : ℝ) (ht : 0 ≤ t) (v : D) (hv : E.P (Iic t) v.val = v.val) :
      E.P (Iic (t+d)) (T v) = T v ∧ ‖T v‖ ≤ (B*cost)*(1+t)*‖v.val‖ := by
    constructor
    · simpa only [d, r, add_assoc] using newton_cubic_quadratic_joint C w i hL hf v hv
    · have hv₀ : E₀.P (Iic t) v.val = v.val := by
        simpa only [one_mul, div_one] using
          newton_cubic_joint_free_cap S (h := L*c.hbar) (L := 1) zero_lt_one
            (by simpa only [one_mul] using hv)
      obtain ⟨z,hz,hzN⟩ := reached_wait_capped_power E₀
        (S.energyScale (mul_pos hL₀ c.quantum)).nonnegative ht zero_le_one hv₀
      rw [Real.rpow_one] at hzN
      calc
        ‖T v‖ ≤ 3*(K₀*cost*(pulseShellWidth w+r/L))*‖z‖ := hBand.first hL₀ v hz
        _ = (B*cost)*‖z‖ := by dsimp only [B]; ring
        _ ≤ (B*cost)*((1+t)*‖v.val‖) := mul_le_mul_of_nonneg_left hzN hPrice
        _ = _ := by ring
  obtain ⟨Q,hQ,hBound⟩ := hLift hL T hPrice hBand.symmetric (fun t ht v hv => by
    simpa only [pow_one] using hCap t ht v hv)
  refine ⟨Q,hQ,?_,?_⟩
  · intro m v
    have hGraph := hBound m v
    rw [show m+1+2 = m+3 by omega] at hGraph
    refine hGraph.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [← mul_assoc (A m) B cost]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hM (m-1))) hB) hc
  · intro p hp v t y u hv hy hu
    let x := newtonCubicScaled c hL (newtonJointToFree S c v)
    have hx : E.P (Iic t) x.val = x.val := by
      change E.P (Iic t) (U v.val) = U v.val
      exact (newton_cubic_joint_cap_dilation S hL₀ t v.val).trans (congrArg U hv)
    have hy' : Graph (E.power (p:ℝ)) x.val (U y) :=
      (rareReturn_incident_joint_dilation S hL₀ p v.val y).mpr hy
    have hu' : Graph (E.power ((p:ℝ)+p)) x.val (U u) := by
      rw [← Nat.cast_add]
      exact (rareReturn_incident_joint_dilation S hL₀ (p+p) v.val u).mpr
        (by simpa only [Nat.cast_add] using hu)
    have hForm := hImag (p-1) (H := completedHilbert)
    rw [Nat.sub_add_cancel hp] at hForm
    have hResult := hForm E hE D T hBand.symmetric (B*cost) hPrice
      (fun _ ht _ hz => newton_cubic_scaled_joint_domain S c hL₀ ht hz)
      hCap t x hx (U y) (U u) hy' hu'
    rw [hQ v]
    change |(⟪u,U.symm (T x)⟫_ℂ).im| ≤ _
    have hPair : ⟪u,U.symm (T x)⟫_ℂ = ⟪U u,T x⟫_ℂ := by
      simpa only [LinearIsometryEquiv.apply_symm_apply] using (U.inner_map_map u (U.symm (T x))).symm
    rw [hPair]
    rw [U.norm_map] at hResult
    refine hResult.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hA p)) hB) hc

end QG.Scalar.Dynamics.Radiation
