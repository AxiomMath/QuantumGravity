import QG.Scalar.Dynamics.Radiation.Counting.RareReturnOutgoingColourWait
import QG.Scalar.Dynamics.Radiation.Counting.RareReturnOutgoingEntryGraph

/-! The installed colour source on the actual first-kick input. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Witness Fields Scattering QG.Spectral QG.Approximation
open Scattering.RadialRegistration

variable {c : Constants} {x : Realized c}

/-- Two signed commutators, with the outer map on the low part only.
All intermediate energy images are graphs of the free operator. -/
def SignedColourIntegral (x : Realized c) (Z Q R : Unitary x.H x.H)
    (d L t : ℝ) (u a : x.H.E) : Prop :=
  let E := x.F.energy
  let u₀ := E.P (Iic d) u
  let u₁ := E.P (Ioi d) u
  ∃ y₀ y₁ : x.H.E, Graph E.operator u₀ y₀ ∧ Graph E.operator u₁ y₁ ∧
    ∃ z₀ z₁ : ℝ → x.H.E, Continuous z₀ ∧ Continuous z₁ ∧
      (∀ σ, Graph E.operator (Z (x.F.free (t*σ) u₀)) (z₀ σ)) ∧
      (∀ σ, Graph E.operator (Z (x.F.free (t*σ) u₁)) (z₁ σ)) ∧
      let source (σ : ℝ) := (x.F.scaling L).symm (x.F.free (t-t*σ) (R
        (Q (z₀ σ - Z (x.F.free (t*σ) y₀)) + (z₁ σ - Z (x.F.free (t*σ) y₁)))))
      Continuous source ∧ a = ∫ σ in (0 : ℝ)..1, (-t/c.hbar) • (Complex.I • source σ)

/-- The comparison is on the full input. Only the argument of the
signed integral is cut off in the first-kick frame. -/
def PulseColourWait (x : Realized c) (S : Sectors x.H) (A : Shear c) (B : WhiteBasis)
    (Z Q radial : Unitary x.H x.H) (f : Amp) (L b : ℕ → ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ η ∈ Ioo (0 : ℝ) (1/2), ∃ d > (0:ℝ), ∃ C ≥ (0:ℝ),
    ∀ᶠ n in atTop, ∀ j : ℕ, (2:ℝ)^j ≤ (L n)^(1/100 : ℝ) → ∀ v,
      rareReturnOutgoingBand x.F.energy v ((2:ℝ)^j) ((L n)^(9/10 : ℝ)) → ∀ T : ℝ,
      let M := (2:ℝ)^j
      let input := rareReturnOutgoingClosingInput A S B f (L n) (b n) v
      let frame := rareReturnOutgoingFirstKickFrame (x := x) A S f (L n) (b n)
      let cut := frame (x.F.energy.P (Iic (M*(L n)^η)) (frame.symm input))
      let U := x.J.trans x.energyMap
      ∃ a, SignedColourIntegral x Z Q radial d (L n) (L n*T) cut a ∧
        ‖rareReturnOutgoingClosingWait S T (L n) input -
          (x.F.free (L n*T) input + U.symm (x.F.scaling (L n) a))‖ ≤
          C*(1+|T|/c.hbar)*(L n)^(-2+ε)*M^3*‖v‖

private theorem pulse_wait_error (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (T L : ℝ) (input cut a : x.H.E) {D M : ℝ}
    (hCut : let wait := rareReturnOutgoingClosingWait (x := x) S T L
      ‖(wait input - x.F.free (L*T) input) - (wait cut - x.F.free (L*T) cut)‖ ≤ D)
    (hSource : let U := x.J.trans x.energyMap
      x.F.energy.graphBound (↑(0:ℕ)) ((x.F.scaling L).symm
        (x.F.free (L*T) (U cut) - U (x.F.free (L*T) cut)) - a) M) :
    let U := x.J.trans x.energyMap
    ‖rareReturnOutgoingClosingWait S T L input -
      (x.F.free (L*T) input + U.symm (x.F.scaling L a))‖ ≤ D + M := by
  intro U
  let wait := rareReturnOutgoingClosingWait (x := x) S T L
  let gap (v : x.H.E) := wait v - x.F.free (L*T) v
  let V := x.F.scaling L
  let z := U.symm (V a)
  have hWait : U (wait cut) = x.F.free (L*T) (U cut) := by
    change U (U.symm ((S.fock c.hbar).free (L*T) (U cut))) = _
    rw [U.apply_symm_apply,hF]
  have hPrice : ‖gap cut - z‖ ≤ M := by
    obtain ⟨y,hy,hyN⟩ := hSource
    rw [Nat.cast_zero] at hy
    rw [← (powerZero _ _ _).mp hy] at hyN
    rw [← U.norm_map, ← V.symm.norm_map]
    simp only [gap,z,map_sub,hWait,U.apply_symm_apply,V.symm_apply_apply]
    rw [map_sub] at hyN
    exact hyN
  have h : wait input - (x.F.free (L*T) input + z) =
      (gap input-gap cut)+(gap cut-z) := by unfold gap; abel
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add hCut hPrice)

private theorem pulse_colour_price {T L ε C R w v : ℝ} (hL : 1 ≤ L)
    (hε : 0 < ε) (hC : 0 ≤ C) (hR : 1 ≤ R) (hw : 0 ≤ w) (hv : w ≤ v) :
    2*(Real.exp 1/L^2*v) + C*(|T|/c.hbar)*L^(-2+ε)*R^(0+3 : ℕ)*w ≤
      (2*Real.exp 1+C)*(1+|T|/c.hbar)*L^(-2+ε)*R^3*v := by
  have hLp := zero_lt_one.trans_le hL
  have hV := hw.trans hv
  have hT : 0 ≤ |T|/c.hbar := div_nonneg (abs_nonneg _) c.quantum.le
  have hScale : 1/L^2 ≤ L^(-2+ε) := by
    rw [one_div, ← Real.rpow_two, ← Real.rpow_neg hLp.le]
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hR' : 1 ≤ R^3 := one_le_pow₀ hR
  rw [add_mul, add_mul, add_mul, add_mul]
  refine add_le_add ?_ ?_
  · rw [div_eq_mul_one_div (Real.exp 1)]
    calc
      _ = 2*Real.exp 1*1*(1/L^2)*1*v := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right hT
  · change C * (|T| / c.hbar) * L ^ (-2 + ε) * R ^ 3 * w ≤ _
    gcongr
    exact le_add_of_nonneg_left zero_le_one

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The installed signed wait on the moving incoming band. The first
kick is literal and every pulse date uses the same cutoff and price. -/
theorem pulse_colour_wait_of_registration {collision : CollisionData}
    (selection : Selection c collision)
    {upper : Canonical.UpperClock.Data selection.design
      (physicalReserveData selection.core.fullSignedRealization selection.blocks
        (trialPhysicalLogCutoff c) selection.reserve)}
    (rb : PhysicalRadialBounds selection.low upper)
    (F : FactorFamily (elementaryBoundary c))
    (hRadial : F.radial = factor selection.core rb)
    (hOrders : QG.Scalar.Integration.RegisteredProductOrders F)
    {axes : WeightedAxes} {orders : ℕ → ℕ} (plan : CutPlan F.finalLaws axes orders)
    (o : OperatingData completedHilbert)
    {N : ℕ} (K : WickVertexCubeFamily N)
    (ramp : WickShellRamp) {ρ : ℝ → ℝ} (windows : SplittingWindows N c)
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (hStart : 25 ≤ windows.d)
    (hCap : ∀ n, windows.cap n ≤ 2*⌊((2 : ℝ)^(windows.d+n))^2*(windows.J n)^(-1/8 : ℝ)⌋₊)
    (Z : FactorMap (elementaryBoundary c))
    (Uo : Unitary completedHilbert completedHilbert)
    (hZ : windows.Rotation K ramp ρ completedSectors Z.map)
    (hReg : F.regular.map = Z.map.trans Uo)
    (hOuter : ∀ {a : ℝ}, 1 ≤ a → ∀ z : completedHilbert.E,
      (∀ n, ∀ᵐ p ∂volume, completedSectors.wave n z p ≠ 0 →
        (freeTotal c.hbar p).1 ≤ c.mass*a ∧ ∀ i, frequency c (p i) < (a^4)⁻¹) →
      Uo z = z)
    (A : Shear c) (B : WhiteBasis) {f : Amp} (hf : Annular f)
    {J₀ : ℝ} (hJ : 0 < J₀) (hFix : RareReturnPrefixSquareFixation F J₀)
    (L b : ℕ → ℝ) (hL : Tendsto L atTop atTop) (hb : BoundedCounts L b)
    {pack : Packets (QG.Scalar.Integration.finalCut F plan (operating selection.core o))}
    {start : ℝ}
    (hCal : Calibrated pack collision (QG.Scalar.Integration.registeredFactors F plan (operating selection.core o))
      selection.design.windows start) :
    let ops := operating selection.core o
    let x := QG.Scalar.Integration.finalCut F plan ops
    PulseColourWait x completedSectors A B Z.map Uo F.radial.map f L b := by
  intro ops x ε hε
  let factors := QG.Scalar.Integration.registeredFactors F plan ops
  have hAssigned : Assigned x factors :=
    (F.finalLaws.registeredAssignment plan ops factors rfl rfl).1.2.2
  have hBounds : Canonical.FactorBounds factors :=
    F.controlsAt (cutPowerCore c) ops plan.registeredApproximation
  have hMass : 0 < c.mass := planck_pos c
  obtain ⟨d₀,hd₀,hPrefix⟩ := rareReturn_outgoing_selected_prefix_low_energy F hJ hFix
  have hLow : ∀ v, boundedEnergy x (c.mass/2) v → Uo v = v :=
    rareReturn_outgoing_outer_fixes_low_energy (x := x) completedSectors rfl Uo hOuter
      (half_lt_self hMass)
  have hEntry := rareReturn_outgoing_registered_entry_dyad (x := x) (factors := factors)
    K ramp hρ hρ₀ hρ₁ windows hStart hCap completedSectors rfl Z.map Uo hZ hAssigned hBounds
    hReg hCal hd₀ (half_pos hMass) hPrefix hLow hL
  obtain ⟨η,hη,hη₁,d,hd,C,hC,hWait⟩ := rareReturn_outgoing_registered_colour_wait
    selection rb F hRadial hOrders plan o K ramp windows hρ hρ₀ hρ₁ hStart hCap Z Uo
    hZ hReg hOuter A hf (loss := 1/2) (by norm_num) (by norm_num) hJ hFix L b hL hb 0 hε
  have hTail := rareReturn_outgoing_first_kick_cut_error (x := x)
    A completedSectors rfl B hf L b hL hb hη hEntry 2
  refine ⟨η,⟨hη,hη₁⟩,d,hd,2*Real.exp 1 + C,by positivity,?_⟩
  filter_upwards [hTail,hWait,hL.eventually (eventually_ge_atTop 1)] with n hn hw hLn
  intro j hj v hv T M input frame cut U
  let y := x.F.energy.P (Iic (M*(L n)^η)) (frame.symm input)
  obtain ⟨hy,hvN,_,hTr⟩ := hn j hj v hv
  have hM : 1 ≤ M := one_le_pow₀ (by norm_num)
  obtain ⟨y₀,y₁,hy₀,hy₁,z₀,z₁,hz₀,hz₁,hz₀G,hz₁G,hCont,hGraph⟩ :=
    hw M hM hj y hy T
  refine ⟨_,⟨y₀,y₁,hy₀,hy₁,z₀,z₁,hz₀,hz₁,hz₀G,hz₁G,hCont,rfl⟩,?_⟩
  exact (pulse_wait_error (x := x) completedSectors rfl T (L n) input cut _
    (hTr T) hGraph).trans (pulse_colour_price hLn hε hC hM (norm_nonneg y) hvN)

end QG.Scalar.Dynamics.Radiation
