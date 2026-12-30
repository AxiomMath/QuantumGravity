import QG.Scalar.Dynamics.Radiation.Counting.RareReturnOutgoingRegisteredWait
import QG.Scalar.Dynamics.Radiation.Counting.RareReturnOutgoingLowRadialPrice

/-! The signed colour comparison for the bounded-count first wait. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Witness Canonical Scattering QG.Spectral QG.Approximation
open RadialRegistration
open private closing_clock_free_continuous from QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockGenerator
open private outgoing_graph_add from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingDyadic

variable {c : Constants} {collision : CollisionData}

private theorem outgoing_remove_signed_radial {x : Realized c}
    (E : Spectrum x.H) (p t : ℝ) (gap : x.H.E)
    {f g : ℝ → x.H.E} (hf : Continuous f) (hg : Continuous g)
    {C B : ℝ}
    (hFull : E.graphBound p
      (gap - ∫ σ in (0 : ℝ)..1, (-t/c.hbar) • (Complex.I • (f σ + g σ))) C)
    (hRad : E.graphBound p
      (∫ σ in (0 : ℝ)..1, (-t/c.hbar) • (Complex.I • g σ)) B) :
    E.graphBound p (gap - ∫ σ in (0 : ℝ)..1, (-t/c.hbar) • (Complex.I • f σ)) (C+B) := by
  let F (σ : ℝ) := (-t/c.hbar) • (Complex.I • f σ)
  let G (σ : ℝ) := (-t/c.hbar) • (Complex.I • g σ)
  have hF : IntervalIntegrable F volume 0 1 :=
    ((hf.const_smul Complex.I).const_smul (-t/c.hbar)).intervalIntegrable 0 1
  have hG : IntervalIntegrable G volume 0 1 :=
    ((hg.const_smul Complex.I).const_smul (-t/c.hbar)).intervalIntegrable 0 1
  have hAdd : (∫ σ in (0 : ℝ)..1, (-t/c.hbar) • (Complex.I • (f σ + g σ))) =
      (∫ σ in (0 : ℝ)..1, F σ) + ∫ σ in (0 : ℝ)..1, G σ := by
    simpa only [F, G, smul_add] using intervalIntegral.integral_add hF hG
  rw [hAdd] at hFull
  change E.graphBound p (gap - ∫ σ in (0 : ℝ)..1, F σ) _
  have h := outgoing_graph_add E hFull hRad
  convert h using 1
  change gap - (∫ σ in (0 : ℝ)..1, F σ) =
    (gap - ((∫ σ in (0 : ℝ)..1, F σ) + ∫ σ in (0 : ℝ)..1, G σ)) +
      ∫ σ in (0 : ℝ)..1, G σ
  abel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The installed signed wait on the capped first-kick column is
approximated by the two colour commutators. Discarding the radial
source costs the cubic incident price in the maximal comoving graph. -/
theorem rareReturn_outgoing_registered_colour_wait
    (selection : Selection c collision)
    {upper : UpperClock.Data selection.design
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
    (A : Shear c) {f : Amp} (hf : Annular f)
    {loss : ℝ} (hLoss : 0 < loss) (hLoss₁ : loss < 1)
    {J₀ : ℝ} (hJ : 0 < J₀) (hSquare : RareReturnPrefixSquareFixation F J₀)
    (L β : ℕ → ℝ) (hL : Tendsto L atTop atTop) (hβ : BoundedCounts L β)
    (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let ops := operating selection.core o
    let x := QG.Scalar.Integration.finalCut F plan ops
    let factors := QG.Scalar.Integration.registeredFactors F plan ops
    let E := x.F.energy
    let U := x.J.trans x.energyMap
    let Z₀ : Unitary x.H x.H := Z.map
    let Q₀ : Unitary x.H x.H := Uo
    ∃ η > (0 : ℝ), η < 1/2 ∧ ∃ d > (0 : ℝ),
      ∃ K ≥ (0 : ℝ), ∀ᶠ n : ℕ in atTop,
        ∀ R : ℝ, 1 ≤ R → R ≤ (L n)^(1/100 : ℝ) → ∀ w : x.H.E,
        E.P (Iic (R*(L n)^η)) w = w → ∀ T : ℝ,
        let u := rareReturnOutgoingFirstKickFrame (x := x) A completedSectors f (L n) (β n) w
        let u₀ := E.P (Iic d) u
        let u₁ := E.P (Ioi d) u
        let t := L n*T
        let D := (x.F.scaling (L n)).symm
        ∃ y₀ y₁ : x.H.E, Graph E.operator u₀ y₀ ∧ Graph E.operator u₁ y₁ ∧
          ∃ z₀ z₁ : ℝ → x.H.E, Continuous z₀ ∧ Continuous z₁ ∧
            (∀ σ, Graph E.operator (Z₀ (x.F.free (t*σ) u₀)) (z₀ σ)) ∧
            (∀ σ, Graph E.operator (Z₀ (x.F.free (t*σ) u₁)) (z₁ σ)) ∧
            let source (σ : ℝ) := D (x.F.free (t-t*σ) (factors.radial
              (Q₀ (z₀ σ - Z₀ (x.F.free (t*σ) y₀)) +
                (z₁ σ - Z₀ (x.F.free (t*σ) y₁)))))
            Continuous source ∧ E.graphBound m
              (D (x.F.free t (U u) - U (x.F.free t u)) -
                ∫ σ in (0 : ℝ)..1, (-t/c.hbar) • (Complex.I • source σ))
              (K*(|T|/c.hbar)*(L n)^(-2+ε)*R^(m+3)*‖w‖) := by
  intro ops x factors E U Z₀ Q₀
  let radial := rareReturnRegisteredRadial selection rb F hRadial plan o
  obtain ⟨η,hη,hη₁,hRad⟩ := rareReturn_outgoing_registered_low_radial_price
    selection rb F hRadial plan o K ramp windows hStart Z₀ Q₀ hZ A hf m hε
  obtain ⟨d,hd,b₀,hb₀,hEdge,hPrefix,hOuterLow,hFull⟩ :=
    rareReturn_outgoing_registered_wait selection rb F hRadial hOrders
      plan o K ramp windows hρ hρ₀ hρ₁ hStart hCap Z Uo hZ hReg hOuter
      A hf hη hη₁ hLoss hLoss₁ hJ hSquare L β hL hβ
  obtain ⟨K₁,hK₁,hFull⟩ := hFull m 2
  obtain ⟨K₂,hK₂,hRad⟩ := hRad (d := d) (dMax := d) (b₀ := b₀)
    le_rfl hEdge hPrefix hOuterLow
  refine ⟨η,hη,hη₁,d,hd,K₁+K₂,add_nonneg hK₁ hK₂,?_⟩
  filter_upwards [hFull,hL.eventually hRad,hL.eventually (eventually_ge_atTop (1 : ℝ))]
    with n hFull hRad hLn
  intro R hR hRup w hw T u u₀ u₁ t D
  obtain ⟨y₀,y₁,hy₀,hy₁,z₀,z₁,hz₀,hz₁,hz₀G,hz₁G,hFullCont,hFullG⟩ :=
    hFull R hR hRup w hw T
  refine ⟨y₀,y₁,hy₀,hy₁,z₀,z₁,hz₀,hz₁,hz₀G,hz₁G,?_⟩
  intro colour
  let v₀ (σ : ℝ) := E.P (Iic b₀) (Z₀ (x.F.free (t*σ) u₀))
  let G := coarseFreeEnergy x (c.mass*radial.M.B/32)
  let Y := radial.low.apply
  let k (σ : ℝ) := Y.symm (G (Y (v₀ σ))) - G (v₀ σ)
  let r (σ : ℝ) := D (x.F.free (t-t*σ) (factors.radial (k σ)))
  let src (σ : ℝ) := D (x.F.free (t-t*σ) (factors.radial
    (Q₀ (z₀ σ - Z₀ (x.F.free (t*σ) y₀)) + k σ +
      (z₁ σ - Z₀ (x.F.free (t*σ) y₁)))))
  have hr : Continuous r := by
    have hTime : Continuous (fun σ : ℝ => t*σ) := continuous_const.mul continuous_id
    have hv : Continuous v₀ := (E.P (Iic b₀)).continuous.comp
      (Z₀.continuous.comp ((closing_clock_free_continuous u₀).comp hTime))
    have hk : Continuous k := (Y.symm.continuous.comp
      (G.continuous.comp (Y.continuous.comp hv))).sub (G.continuous.comp hv)
    apply D.continuous.comp
    simp_rw [← translations_time x.F]
    apply Recognition.continuousAction
    · intro w
      simp_rw [translations_time x.F]
      exact (closing_clock_free_continuous w).comp (continuous_const.sub hTime)
    · exact factors.radial.continuous.comp hk
  have hSplit : src = fun σ => colour σ + r σ := by
    funext σ
    let carry : Op x.H := unitaryOp D * x.F.free (t-t*σ) * unitaryOp factors.radial
    let a := Q₀ (z₀ σ - Z₀ (x.F.free (t*σ) y₀))
    let b := z₁ σ - Z₀ (x.F.free (t*σ) y₁)
    change carry (a+k σ+b) = carry (a+b) + carry (k σ)
    rw [show a+k σ+b = a+b+k σ by abel, map_add]
  have hc : Continuous colour := by
    have hEq : colour = fun σ => src σ - r σ := by simp [hSplit]
    rw [hEq]
    exact hFullCont.sub hr
  refine ⟨hc,?_⟩
  let gap := D (x.F.free t (U u) - U (x.F.free t u))
  have hFull' : E.graphBound m
      (gap - ∫ σ in (0 : ℝ)..1, (-t/c.hbar) • (Complex.I • src σ))
      ((|T|/c.hbar)*(K₁/(L n)^2*‖w‖)) := hFullG
  rw [hSplit] at hFull'
  have hRad' : E.graphBound m
      (∫ σ in (0 : ℝ)..1, (-t/c.hbar) • (Complex.I • r σ))
      (K₂*(|T|/c.hbar)*(L n)^(-2+ε)*R^(m+3)*‖w‖) :=
    hRad R hR hRup (β n) T w hw
  obtain ⟨z,hz,hzN⟩ := outgoing_remove_signed_radial E m t gap hc hr hFull' hRad'
  refine ⟨z,hz,hzN.trans ?_⟩
  have hScale : 1/(L n)^2 ≤ (L n)^(-2+ε)*R^(m+3) := by
    have hLpos : 0 < L n := zero_lt_one.trans_le hLn
    calc
      1/(L n)^2 = (L n)^(-(2 : ℝ)) := by
        rw [Real.rpow_neg hLpos.le]
        norm_num
      _ ≤ (L n)^(-2+ε) := Real.rpow_le_rpow_of_exponent_le hLn (by linarith)
      _ ≤ (L n)^(-2+ε)*R^(m+3) :=
        le_mul_of_one_le_right (Real.rpow_nonneg hLpos.le _) (one_le_pow₀ hR)
  calc
    _ ≤ (|T|/c.hbar)*(K₁*((L n)^(-2+ε)*R^(m+3))*‖w‖) +
        K₂*(|T|/c.hbar)*(L n)^(-2+ε)*R^(m+3)*‖w‖ := by
      have hPos := c.quantum
      rw [div_eq_mul_one_div K₁]
      gcongr
    _ = _ := by ring

end QG.Scalar.Dynamics.Radiation
