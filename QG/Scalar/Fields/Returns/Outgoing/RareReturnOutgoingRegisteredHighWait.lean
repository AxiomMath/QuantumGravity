import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredInnerRadial
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockGenerator
import QG.Scalar.Fields.Returns.Closing.RareReturnComplementGraph

/-! Transport the high incident generator comparison through the signed wait. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Witness Canonical Scattering QG.Spectral QG.Approximation
open RadialRegistration
open private closing_clock_free_graph_orbit closing_clock_free_continuous
  closing_clock_carry_continuous from QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockGenerator

open private closing_energy_column closing_apply_graphControl
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonRegistered
open private positivePower_of_upper_support from QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice
open private response_projection_contract from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand

variable {c : Constants} {collision : CollisionData}

private theorem outgoing_generator_moment {x : Realized c} {U V : Unitary x.H x.H}
    (hU : GraphControl x.F.energy U) (hV : GraphControl x.F.energy V)
    (p : ℝ) (hp : 0 ≤ p) :
    ∃ k : ℕ, ∃ C ≥ (0 : ℝ), ∀ {v b a : x.H.E},
      Graph (x.F.energy.power k) v b → Graph x.F.energy.operator (U v) a →
      x.F.energy.graphBound p (V a) (C * ‖b‖) := by
  let E := x.F.energy
  have hE := (freeOrbit x.F c.quantum).positive
  obtain ⟨q, D, hq, hD, hVq⟩ := hV p hp
  obtain ⟨r, F, _, hF, hUr⟩ := hU (q+1) (by positivity)
  obtain ⟨k, hk⟩ := exists_nat_ge r
  refine ⟨k, D*(2*F), by positivity, ?_⟩
  intro v b a hb ha
  obtain ⟨br, hbr, hnbr⟩ := powerMono hE hk hb
  obtain ⟨z, hz, hnz⟩ := closing_apply_graphControl hUr hbr
  obtain ⟨a', ha', d, hd, hnd⟩ := closing_energy_column hE hq hz
  rw [graphUnique ha' ha] at hd
  obtain ⟨y, hy, hny⟩ := closing_apply_graphControl hVq hd
  refine ⟨y, hy, ?_⟩
  calc
    _ ≤ D * ‖d‖ := hny
    _ ≤ D * (2 * ‖z‖) := mul_le_mul_of_nonneg_left hnd hD.le
    _ ≤ D * (2 * (F * ‖b‖)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hnz.trans (mul_le_mul_of_nonneg_left hnbr hF.le))
        (show (0 : ℝ) ≤ 2 by norm_num)) hD.le
    _ = _ := by ring

private theorem outgoing_carried_small_graph {x : Realized c} (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {L : ℝ} (hL : 1 ≤ L) (m j : ℕ)
    {a : x.H.E} {A B W : ℝ}
    (hSmall : ‖a‖ ≤ A/L^(j+2*m+1)*W)
    (hHigh : x.F.energy.graphBound (↑(j+2*m+1 : ℕ) : ℝ) a (B*W))
    (s : ℝ) :
    x.F.energy.graphBound m ((x.F.scaling L).symm (x.F.free s a))
      ((A+B)/L^(j+1)*W) := by
  let E := x.F.energy
  let r : ℝ := L-1
  let q : ℕ := j+2*m+1
  have hE := (freeOrbit x.F c.quantum).positive
  have hr : 0 ≤ r := sub_nonneg.mpr hL
  have hrL : 1+r = L := by dsimp only [r]; ring
  have hL₀ := zero_lt_one.trans_le hL
  have hCut : E.graphBound m (E.P (Icc 0 r) a) (L^m*(A/L^q*W)) := by
    have hSupp : ∀ᵐ e ∂E.law (E.P (Icc 0 r) a), e ≤ r := by
      rw [projLaw E measurableSet_Icc]
      exact (ae_restrict_mem measurableSet_Icc).mono fun _ he => he.2
    obtain ⟨b, hb, hbn⟩ := positivePower_of_upper_support E hE
      (Nat.cast_nonneg m) hr hSupp
    rw [hrL, Real.rpow_natCast] at hbn
    exact ⟨b, hb, hbn.trans (mul_le_mul_of_nonneg_left
      ((response_projection_contract E measurableSet_Icc a).trans hSmall) (by positivity))⟩
  have hmq : (m : ℝ) ≤ q := by
    exact_mod_cast (show m ≤ j+2*m+1 by omega)
  obtain ⟨b, hb, hbn⟩ := rareReturn_power_of_low_and_high E hE hr hmq hCut hHigh
  rw [hrL] at hbn
  obtain ⟨hFree, hFreeN⟩ := response_free_energyGraph m s hb
  have hScaled : E.graphBound m ((x.F.scaling L).symm (x.F.free s a)) (L^m*‖b‖) := by
    dsimp only [E] at hFree ⊢
    rw [hF] at hFree hFreeN ⊢
    have h := sharpReturn_inverseScaling_power c S hL₀ (Nat.cast_nonneg m) hFree
    rw [max_eq_right hL, Real.rpow_natCast, hFreeN] at h
    exact h
  obtain ⟨v, hv, hvN⟩ := hScaled
  refine ⟨v, hv, hvN.trans ((mul_le_mul_of_nonneg_left hbn (by positivity)).trans_eq ?_)⟩
  have hGap : (m : ℝ) - q = -((j+m+1 : ℕ) : ℝ) := by dsimp only [q]; push_cast; ring
  rw [hGap, Real.rpow_neg hL₀.le, Real.rpow_natCast]
  dsimp only [q]
  simp only [pow_succ, pow_add, pow_mul]
  field_simp; ring


private theorem outgoing_high_free_commutes {x : Realized c} (d t : ℝ) (v : x.H.E) :
    x.F.energy.P (Ioi d) (x.F.free t v) = x.F.free t (x.F.energy.P (Ioi d) v) := by
  let E := x.F.energy
  change E.P (Ioi d) (E.bounded (forward c.hbar t) v) =
    E.bounded (forward c.hbar t) (E.P (Ioi d) v)
  rw [← boundedInd E measurableSet_Ioi, boundedMul E (indBB measurableSet_Ioi) (forwardBB c.hbar t),
    mul_comm (ind (Ioi d)), boundedMul E (forwardBB c.hbar t) (indBB measurableSet_Ioi)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2600000 in
set_option backward.isDefEq.respectTransparency false in
/-- On the high part of the first-kick column, the exact inner-colour
commutator, carried by the original radial factor, supplies the signed
Duhamel source. The generator comparison error remains of every inverse-scale order after carrying along the
actual remaining free flight and undoing the dilation. -/
theorem rareReturn_outgoing_registered_high_wait
    (selection : Selection c collision)
    {upper : UpperClock.Data selection.design
      (physicalReserveData selection.core.fullSignedRealization selection.blocks
        (trialPhysicalLogCutoff c) selection.reserve)}
    (rb : PhysicalRadialBounds selection.low upper)
    {k : ℕ} {C τ : ℝ}
    {D : QG.Scalar.Binding.BindingReserveInputs.Data (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration k C τ}
    {I : QG.Scalar.Integration.RegisteredOccupiedInputs D} (O : QG.Scalar.Integration.RegisteredOpeningColumns I)
    (H : O.Bounds) (P : QG.Scalar.Integration.PrincipalFactors c)
    (hRadial : (O.family H P).radial = factor selection.core rb)
    (hOrders : QG.Scalar.Integration.RegisteredProductOrders (O.family H P))
    (hHard : ∀ j w, QG.Scalar.Binding.OccupiedHard.HardFraction (elementaryInputs c).witness (1/20) (I.Q j w))
    {axes : WeightedAxes} {m : ℕ → ℕ} (plan : CutPlan (O.family H P).finalLaws axes m)
    (o : OperatingData completedHilbert)
    {N : ℕ} (K : WickVertexCubeFamily N)
    (ramp : WickShellRamp) {ρ : ℝ → ℝ} (windows : SplittingWindows N c)
    (hStart : 25 ≤ windows.d) (Z : FactorMap (elementaryBoundary c))
    (Uo : Unitary completedHilbert completedHilbert)
    (hZ : windows.Rotation K ramp ρ completedSectors Z.map)
    (hReg : (O.family H P).regular.map = Z.map.trans Uo)
    (hOuter : ∀ {a : ℝ}, 1 ≤ a → ∀ z : completedHilbert.E,
      (∀ n, ∀ᵐ p ∂volume, completedSectors.wave n z p ≠ 0 →
        (freeTotal c.hbar p).1 ≤ c.mass*a ∧ ∀ i, frequency c (p i) < (a^4)⁻¹) →
      Uo z = z)
    (A : Shear c) {f : Amp} (hf : Annular f) {d η loss J₀ : ℝ}
    (hd : 0 < d) (hη : 0 < η) (hη₁ : η < 1/2) (hLoss : 0 < loss) (hLoss₁ : loss < 1)
    (hJ : 0 < J₀) (hPlace : RareReturnRegisteredPlacementEnclosure P completedSectors J₀)
    (L β : ℕ → ℝ) (hL : Tendsto L atTop atTop) (hβ : BoundedCounts L β) (m₀ : ℕ) :
    let F := O.family H P
    let ops := operating selection.core o
    let x := QG.Scalar.Integration.finalCut F plan ops
    let factors := QG.Scalar.Integration.registeredFactors F plan ops
    let E := x.F.energy
    let U := x.J.trans x.energyMap
    let Z₀ : Unitary x.H x.H := Z.map
    ∀ j : ℕ, ∃ K₀ ≥ (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ R : ℝ, 1 ≤ R → R ≤ (L n)^(1/100 : ℝ) → ∀ w : x.H.E,
      E.P (Iic (R*(L n)^η)) w = w → ∀ T : ℝ,
      let u := rareReturnOutgoingFirstKickFrame (x := x) A completedSectors f (L n) (β n) w
      let v := E.P (Ioi d) u
      let t := L n*T
      let D := (x.F.scaling (L n)).symm
      ∃ y : x.H.E, Graph E.operator v y ∧ ∃ z : ℝ → x.H.E,
        Continuous z ∧ (∀ σ, Graph E.operator (Z.map (x.F.free (t*σ) v)) (z σ)) ∧
        let source (σ : ℝ) := D (x.F.free (t-t*σ)
          (factors.radial (z σ - Z₀ (x.F.free (t*σ) y))))
        Continuous source ∧
        E.graphBound m₀ (D (x.F.free t (U v) - U (x.F.free t v)) -
          ∫ σ in (0 : ℝ)..1, (-t/c.hbar) • (Complex.I • source σ))
          ((|T|/c.hbar)*(K₀/(L n)^j*‖w‖)) := by
  intro F ops x factors E U Z₀ j
  obtain ⟨B₀,hB₀⟩ := hβ
  let BC := max B₀ 0
  have hBC : 0 ≤ BC := le_max_right _ _
  have hCount (n : ℕ) : L n*(β n)^2 ≤ BC := (hB₀ n).trans (le_max_left _ _)
  let q : ℕ := j+2*m₀+1
  have hFactors : FactorBounds factors := F.controlsAt (cutPowerCore c) ops plan.registeredApproximation
  have hAssigned : Assigned x factors := (F.finalLaws.registeredAssignment plan ops factors rfl rfl).1.2.2
  have hU := hAssigned.2.2.2.1
  obtain ⟨kU, K₁, hK₁, hMomentU⟩ := outgoing_generator_moment (x := x) hU
    (U := U) (identityControl E) q (Nat.cast_nonneg q)
  obtain ⟨kZ, K₂, hK₂, hMomentZ⟩ := outgoing_generator_moment (x := x)
    Z.forward (hFactors factors.radial (by simp)).1 q (Nat.cast_nonneg q)
  obtain ⟨K₀,hK₀,hInner⟩ := rareReturn_outgoing_registered_inner_radial selection rb O H P
    hRadial hOrders hHard plan o K ramp windows hStart Z Uo hZ hReg hOuter
    A hf hd hη hη₁ hLoss hLoss₁ hJ hPlace L β hL ⟨B₀,hB₀⟩ (Nat.cast_nonneg q) q
  obtain ⟨k,hOrbit⟩ := closing_clock_free_graph_orbit (x := x) Z.map Z.forward
  let k₀ := max k (max kU kZ)
  have hk : (k : ℝ) ≤ k₀ := by exact_mod_cast (le_max_left k (max kU kZ))
  have hkU : (kU : ℝ) ≤ k₀ := by
    exact_mod_cast ((le_max_left kU kZ).trans (le_max_right k (max kU kZ)))
  have hkZ : (kZ : ℝ) ≤ k₀ := by
    exact_mod_cast ((le_max_right kU kZ).trans (le_max_right k (max kU kZ)))
  obtain ⟨K₃,hK₃,hMom⟩ := rareReturn_outgoing_capped_frame_moments (x := x) A
    completedSectors rfl hf hBC hη₁ k₀
  let K := (K₁+K₂)*K₃
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨2*K₀+(K+K₀),by positivity,?_⟩
  filter_upwards [hInner, hL.eventually (eventually_ge_atTop (1 : ℝ))] with n hInner hOne
  intro R hR hRup w hw T u v t D
  have hL₀ := zero_lt_one.trans_le hOne
  obtain ⟨y₀,hy₀,hGraph⟩ := hInner R hR hRup w hw
  obtain ⟨z₀,hz₀,hz₀N⟩ := hMom hOne hR hRup (hCount n) hw
  have hE := (freeOrbit x.F c.quantum).positive
  obtain ⟨zk,hzk,_⟩ := powerMono hE hk hz₀
  have hDomain : Graph (E.power k) v (E.P (Ioi d) zk) :=
    projectionGraph measurableSet_Ioi (powerMeas _) hzk
  obtain ⟨z,hz,hzGraph⟩ := hOrbit t hDomain
  let y := E.P (Ioi d) y₀
  have hy : Graph E.operator v y := projectionGraph measurableSet_Ioi freqMeas hy₀
  refine ⟨y,hy,z,hz,hzGraph,?_⟩
  intro source
  let trial (σ : ℝ) := x.energyMap.symm (factors.radial (z σ - Z₀ (x.F.free (t*σ) y)))
  have hTrial : Continuous trial := by
    have hFree := (closing_clock_free_continuous y).comp
      (show Continuous (fun σ : ℝ => t*σ) by fun_prop)
    exact x.energyMap.symm.continuous.comp
      (factors.radial.continuous.comp (hz.sub (Z₀.continuous.comp hFree)))
  have hSource : Continuous source := by
    simpa only [source,trial,LinearIsometryEquiv.apply_symm_apply] using
      closing_clock_carry_continuous (L n) t hTrial
  let M := (2*K₀+(K+K₀))/(L n)^(j+1)*‖w‖
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hGap (σ : ℝ) (_ : σ ∈ Icc (0 : ℝ) 1) : ∃ e : x.H.E,
      Graph x.D.energy.operator (x.J (x.F.free (t*σ) v))
        (x.J (x.F.free (t*σ) y) + trial σ + e) ∧
      E.graphBound m₀ ((1 : Op x.H) (D (x.F.free (t-t*σ) (x.energyMap e)))) M := by
    obtain ⟨z',e,hz',he,heN,hImage⟩ := hGraph (t*σ)
    have hV : E.P (Ioi d) (x.F.free (t*σ) u) = x.F.free (t*σ) v :=
      outgoing_high_free_commutes d (t*σ) u
    change Graph E.operator (Z.map (E.P (Ioi d) (x.F.free (t*σ) u))) z' at hz'
    change Graph E.operator (U (E.P (Ioi d) (x.F.free (t*σ) u))) (factors.radial z' + e) at he
    have hY := outgoing_high_free_commutes d (t*σ) y₀
    rw [hV] at hz' he
    rw [graphUnique hz' (hzGraph σ)] at he
    let r := U (x.F.free (t*σ) y) - factors.radial (Z₀ (x.F.free (t*σ) y))
    change E.graphBound q (U (E.P (Ioi d) (x.F.free (t*σ) y₀)) -
      factors.radial (Z₀ (E.P (Ioi d) (x.F.free (t*σ) y₀)))) _ at hImage
    rw [hY] at hImage
    obtain ⟨bR,hbR,hbRN⟩ := hImage
    have hbR' : Graph (E.power q) r bR := hbR
    refine ⟨x.energyMap.symm (e-r), ?_, ?_⟩
    · apply (transportGraph (sharpReturn_energy_transport x) freqMeas _ _).mpr
      have heq : x.energyMap (x.J (x.F.free (t*σ) y) + trial σ + x.energyMap.symm (e-r)) =
          factors.radial (z σ) + e := by
        simp only [trial, r, U, LinearIsometryEquiv.trans_apply, map_add, map_sub,
          LinearIsometryEquiv.apply_symm_apply]
        abel
      rw [heq]
      exact he
    · have hvk := projectionGraph (s := Ioi d) measurableSet_Ioi (powerMeas k₀)
        (response_free_energyGraph k₀ (t*σ) hz₀).1
      rw [hV] at hvk
      have hvkN : ‖E.P (Ioi d) (x.F.free (t*σ) z₀)‖ ≤ K₃*‖w‖ :=
        (response_projection_contract E measurableSet_Ioi _).trans
          ((QG.Scalar.Scattering.free_norm _ _).le.trans hz₀N)
      obtain ⟨aU, haU, haUN⟩ := powerMono hE hkU hvk
      obtain ⟨aZ, haZ, haZN⟩ := powerMono hE hkZ hvk
      obtain ⟨bU, hbU, hbUN⟩ := hMomentU haU he
      change Graph (E.power q) (factors.radial (z σ) + e) bU at hbU
      obtain ⟨bZ, hbZ, hbZN⟩ := hMomentZ haZ (hzGraph σ)
      have hHighE : E.graphBound q e (K*‖w‖) := by
        refine ⟨bU-bZ, ?_, ?_⟩
        · have heq : factors.radial (z σ) + e - factors.radial (z σ) = e := by abel
          have hSub := graphSub hbU hbZ
          change Graph (E.power q) (factors.radial (z σ) + e - factors.radial (z σ)) (bU-bZ) at hSub
          rwa [heq] at hSub
        · calc
            _ ≤ ‖bU‖ + ‖bZ‖ := norm_sub_le _ _
            _ ≤ K₁*(K₃*‖w‖) + K₂*(K₃*‖w‖) := add_le_add
              (hbUN.trans (mul_le_mul_of_nonneg_left (haUN.trans hvkN) hK₁))
              (hbZN.trans (mul_le_mul_of_nonneg_left (haZN.trans hvkN) hK₂))
            _ = _ := by dsimp only [K]; ring
      have hImageBound : K₀/(L n)^q*‖w‖ ≤ K₀*‖w‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact div_le_self hK₀ (one_le_pow₀ hOne)
      have hHigh : E.graphBound q (e-r) ((K+K₀)*‖w‖) := by
        obtain ⟨b, hb, hbN⟩ := hHighE
        refine ⟨b-bR,graphSub hb hbR',(norm_sub_le _ _).trans ?_⟩
        rw [add_mul]
        exact add_le_add hbN (hbRN.trans hImageBound)
      obtain ⟨r₀,hr₀,hr₀N⟩ := powerMono hE (Nat.cast_nonneg q) hbR'
      rw [powerZero] at hr₀
      have hSmall : ‖e-r‖ ≤ (2*K₀)/(L n)^q*‖w‖ := calc
        _ ≤ ‖e‖+‖r‖ := norm_sub_le _ _
        _ ≤ K₀/(L n)^q*‖w‖ + K₀/(L n)^q*‖w‖ :=
          add_le_add heN (hr₀.symm ▸ hr₀N.trans hbRN)
        _ = _ := by ring
      change E.graphBound m₀ (D (x.F.free (t-t*σ) (x.energyMap (x.energyMap.symm (e-r))))) M
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact outgoing_carried_small_graph completedSectors rfl hOne m₀ j hSmall hHigh _
  have hCarrySource : (fun σ => D (x.F.free (t-t*σ) (x.energyMap (trial σ)))) = source := by
    funext σ
    simp only [source,trial,LinearIsometryEquiv.apply_symm_apply]
  obtain ⟨a,ha,haN⟩ := rareReturn_closing_wait_installed_graph E (L n) t m₀ hy 1 hM trial
    (hCarrySource.symm ▸ hSource) hGap
  change Graph (E.power m₀)
    (D (x.F.free t (U v) - U (x.F.free t v)) -
      ∫ σ in (0 : ℝ)..1, (-t/c.hbar) • (Complex.I • D (x.F.free (t-t*σ)
        (x.energyMap (trial σ))))) a at ha
  simp_rw [show ∀ σ, D (x.F.free (t-t*σ) (x.energyMap (trial σ))) = source σ from
    congrFun hCarrySource] at ha
  refine ⟨hSource, ?_⟩
  refine ⟨a, ha, haN.trans_eq ?_⟩
  dsimp only [t,M]
  rw [abs_mul, abs_of_pos hL₀, pow_succ]
  field_simp

end QG.Scalar.Fields
