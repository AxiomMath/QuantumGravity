import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingSignedGenerator
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockLowerSignedIntegral

/-! The signed lower-incident primitive on the actual first kick. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical QG.Spectral

open private closing_splitting_graphs from QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockFullOuter
open private closing_clock_free_graph_orbit closing_clock_carry_continuous closing_clock_free_continuous
  from QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockGenerator
open private closing_energy_column from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonRegistered
open private opening_cut_free_commutes from QG.Scalar.Fields.Returns.Closing.RareReturnClosingOpeningWait
open private positivePower_of_upper_support from QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice
open private response_projection_complement from QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport

variable {c : Constants} {x : Realized c} {factors : Factors x}
variable {pack : Packets x} {collision : CollisionData}

private theorem outgoing_low_radial_graph
    (radial : RadialProduct.Data pack collision factors) (hA : Assigned x factors)
    (Z O : Unitary x.H x.H) (hReg : factors.regular = Z.trans O)
    (hO : GraphControl x.F.energy O) (hRadial : GraphControl x.F.energy factors.radial)
    {d b₀ p : ℝ} (hp : 0 ≤ p)
    (hEdge : 0 < c.mass*radial.M.B) (hb₀ : b₀ < c.mass*radial.M.B)
    (hPrefix : ∀ v, boundedEnergy x d v →
      factors.placement (factors.binding (factors.clockRotation.symm
        (factors.occupied (factors.emission v)))) = v)
    (hOuter : ∀ v, boundedEnergy x b₀ v → O v = v) :
    ∃ q ≥ (0 : ℝ), ∃ C > (0 : ℝ), ∀ {v y a z : x.H.E},
      let E := x.F.energy
      let V := O.trans factors.radial
      let u₀ := E.P (Iic d) v
      let v₀ := E.P (Iic b₀) (Z u₀)
      let T := coarseFreeEnergy x (c.mass*radial.M.B/32)
      let k := radial.low.apply.symm (T (radial.low.apply v₀)) - T v₀
      Graph E.operator (Z u₀) a →
      Graph (E.power q) (E.P (Ioi b₀) (Z u₀)) z →
      ∃ e, Graph x.D.energy.operator (x.J u₀)
        (x.J (E.P (Iic d) y) + x.energyMap.symm
          (V (a-Z (E.P (Iic d) y)) + factors.radial k) + x.energyMap.symm e) ∧
        E.graphBound p e (C*‖z‖) := by
  let E := x.F.energy
  let U := x.J.trans x.energyMap
  let V := O.trans factors.radial
  let P := ((((factors.emission.trans factors.occupied).trans factors.clockRotation.symm).trans
    factors.binding).trans factors.placement)
  have hU (w : x.H.E) : U w = V (Z (P w)) := by
    change x.energyMap (x.J w) = _
    rw [rareReturn_assigned_energy_order hA, hReg]
    rfl
  obtain ⟨q,hq,C,hC,hCol⟩ := rareReturn_closing_radial_column V
    (QG.Canonical.graphControl_trans hO hRadial) hp
  refine ⟨q,hq,C,hC,?_⟩
  intro v y a z E' V' u₀ v₀ T k ha hz
  have hCut {b : ℝ} (w : x.H.E) : boundedEnergy x b (E.P (Iic b) w) :=
    DFunLike.congr_fun (wickVertexDyadic_windowAbsorb E (le_refl (a := b))).1 w
  have hSum {b : ℝ} (w : x.H.E) : E.P (Iic b) w + E.P (Ioi b) w = w := by
    simpa only [E, compl_Iic] using
      response_projection_complement (x := x) (Iic b) measurableSet_Iic w
  have hFix (w : x.H.E) : U (E.P (Iic d) w) = V (Z (E.P (Iic d) w)) := by
    rw [hU, show P (E.P (Iic d) w) = E.P (Iic d) w from hPrefix _ (hCut w)]
  have hV (w : x.H.E) : V (E.P (Iic b₀) w) = factors.radial (E.P (Iic b₀) w) :=
    congrArg factors.radial (hOuter _ (hCut w))
  have hvLow : E.P (Iio (c.mass*radial.M.B)) v₀ = v₀ := by
    change (E.P (Iio (c.mass*radial.M.B)) * E.P (Iic b₀)) (Z u₀) = _
    rw [← E.inter _ _ measurableSet_Iio measurableSet_Iic,
      inter_eq_right.mpr (fun _ ht => mem_Iio.mpr ((mem_Iic.mp ht).trans_lt hb₀))]
  have hVTransport (W : Unitary x.H x.H) :
      Transported (Witness.carriedPVM W.symm E).spectral E W := by
    simpa only [LinearIsometryEquiv.symm_symm] using transportSymm (Witness.carried W.symm E)
  obtain ⟨hFree,hRad,_⟩ := rareReturn_closing_radial_lower_column radial hEdge hvLow
  have hFirst := (transportGraph (hVTransport factors.radial) freqMeas _ _).mp hRad
  have hValue : T v₀ = E.P (Iic b₀) a :=
    graphUnique hFree (projectionGraph measurableSet_Iic freqMeas ha)
  obtain ⟨b,k',hb,hFit,hErr⟩ := hCol hz
  rw [graphUnique hb (projectionGraph measurableSet_Ioi freqMeas ha)] at hFit
  have hSecond := (transportGraph (hVTransport V) freqMeas _ _).mp hFit
  refine ⟨V k', ?_, hErr⟩
  apply (transportGraph (sharpReturn_energy_transport x) freqMeas _ _).mpr
  have hInput : factors.radial v₀ + V (E.P (Ioi b₀) (Z u₀)) = U u₀ := by
    calc
      _ = V (E.P (Iic b₀) (Z u₀) + E.P (Ioi b₀) (Z u₀)) := by rw [map_add, hV]
      _ = V (Z u₀) := by rw [hSum]
      _ = U u₀ := (hFix v).symm
  have hGraph : Graph E.operator (factors.radial v₀ + V (E.P (Ioi b₀) (Z u₀)))
      (factors.radial (T v₀+k) + V (E.P (Ioi b₀) a + k')) :=
    graphMem.mpr (E.operator.graph.add_mem (graphMem.mp hFirst) (graphMem.mp hSecond))
  have hEq : factors.radial (T v₀+k) + V (E.P (Ioi b₀) a + k') =
      x.energyMap (x.J (E.P (Iic d) y) + x.energyMap.symm
        (V (a-Z (E.P (Iic d) y)) + factors.radial k) + x.energyMap.symm (V k')) := by
    simp only [map_add, LinearIsometryEquiv.apply_symm_apply] at ⊢
    rw [show x.energyMap (x.J (E.P (Iic d) y)) =
        V (Z (E.P (Iic d) y)) from hFix y, hValue]
    have hSum' : factors.radial (E.P (Iic b₀) a) + V (E.P (Ioi b₀) a) = V a := by
      rw [← hV, ← map_add, hSum]
    simp only [map_sub]
    rw [show factors.radial (E.P (Iic b₀) a) + factors.radial k +
      (V (E.P (Ioi b₀) a) + V k') =
        (factors.radial (E.P (Iic b₀) a) + V (E.P (Ioi b₀) a)) + factors.radial k + V k'
      by abel, hSum']
    abel
  rw [hInput, hEq] at hGraph
  exact hGraph

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
/-- On the fixed low part of the actual first kick, the dressed regular
commutator and the strict lower radial defect supply the signed source.
The complementary output contributes an error of every inverse-scale
order after the remaining flight and inverse dilation. -/
theorem rareReturn_outgoing_low_wait {N : ℕ}
    (C : WickVertexCubeFamily N) (ramp : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (windows : SplittingWindows N c) (hw : 25 ≤ windows.d)
    (hcap : ∀ n, windows.cap n ≤ 2*⌊((2 : ℝ)^(windows.d+n))^2*(windows.J n)^(-1/8 : ℝ)⌋₊)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (Z O : Unitary x.H x.H)
    (hZ : windows.Rotation C ramp ρ S Z) (hReg : factors.regular = Z.trans O)
    (hA : Assigned x factors) (hO : GraphControl x.F.energy O)
    (hRadial : GraphControl x.F.energy factors.radial)
    (radial : RadialProduct.Data pack collision factors)
    {b₀ dMax : ℝ} (hb₀ : 0 < b₀) (hMax : 0 < dMax) (hEdge : b₀ < c.mass*radial.M.B)
    (hPrefix : ∀ v, boundedEnergy x dMax v →
      factors.placement (factors.binding (factors.clockRotation.symm
        (factors.occupied (factors.emission v)))) = v)
    (hOuter : ∀ v, boundedEnergy x b₀ v → O v = v)
    (A : Shear c) {f : Amp} (hf : Annular f)
    {η : ℝ} (hη : 0 < η) (hη₁ : η < 1/2) :
    ∃ d > (0 : ℝ), d < b₀ ∧ d ≤ dMax ∧ ∀ m j : ℕ,
      ∃ K ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ R : ℝ, 1 ≤ R → R ≤ L^(1/100 : ℝ) →
        ∀ b T : ℝ, ∀ w : x.H.E, x.F.energy.P (Iic (R*L^η)) w = w →
          let E := x.F.energy
          let U := x.J.trans x.energyMap
          let D := (x.F.scaling L).symm
          let t := L*T
          let u := rareReturnOutgoingFirstKickFrame A S f L b w
          let v := E.P (Iic d) u
          let G := coarseFreeEnergy x (c.mass*radial.M.B/32)
          let Y := radial.low.apply
          ∃ y, Graph E.operator v y ∧ ∃ z : ℝ → x.H.E,
            Continuous z ∧ (∀ σ, Graph E.operator (Z (x.F.free (t*σ) v)) (z σ)) ∧
            let v₀ (σ : ℝ) := E.P (Iic b₀) (Z (x.F.free (t*σ) v))
            let k (σ : ℝ) := Y.symm (G (Y (v₀ σ))) - G (v₀ σ)
            let source (σ : ℝ) := D (x.F.free (t-t*σ)
              (factors.radial (O (z σ - Z (x.F.free (t*σ) y)) + k σ)))
            Continuous source ∧ E.graphBound m
              (D (x.F.free t (U v) - U (x.F.free t v)) -
                ∫ σ in (0 : ℝ)..1, (-t/c.hbar) • (Complex.I • source σ))
              ((|T|/c.hbar)*(K/L^j*‖w‖)) := by
  let E := x.F.energy
  let P := ((((factors.emission.trans factors.occupied).trans factors.clockRotation.symm).trans
    factors.binding).trans factors.placement)
  obtain ⟨d,hd,hdb,hdMax,hLeak⟩ :=
    rareReturn_outgoing_dressed_low_incident_leakage C ramp hρ hρ₀ hρ₁ windows hw hcap
      S hF Z P O hZ hO hb₀ hMax hPrefix hOuter A hf hη hη₁
  obtain ⟨hZGraph,_⟩ := closing_splitting_graphs C ramp hρ hρ₀ hρ₁ windows hw hcap S hF Z hZ
  obtain ⟨r,hOrbit⟩ := closing_clock_free_graph_orbit Z hZGraph
  refine ⟨d,hd,hdb,hdMax,?_⟩
  intro m j
  obtain ⟨q,hq,B,hB,hCol⟩ := outgoing_low_radial_graph radial hA Z O hReg hO hRadial
    (d := d) (Nat.cast_nonneg m) (hb₀.trans hEdge) hEdge
    (fun w hw => hPrefix w (boundedEnergy_mono hdMax hw)) hOuter
  obtain ⟨K,hK,hLeak⟩ := hLeak hq (j+m+1)
  refine ⟨B*K,mul_nonneg hB.le hK.le,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),hLeak] with L hL hLeak
  intro R hR hRup b T w hw E' U D t u v G Y
  have hL₀ := zero_lt_one.trans_le hL
  have hPos := (freeOrbit x.F c.quantum).positive
  have hSupport : ∀ᵐ e ∂E.law v, e ≤ d := by
    change ∀ᵐ e ∂E.law (E.P (Iic d) u), e ∈ Iic d
    rw [projLaw E measurableSet_Iic]
    exact ae_restrict_mem measurableSet_Iic
  obtain ⟨b₀',hb₀',_⟩ := positivePower_of_upper_support E hPos (Nat.cast_nonneg r) hd.le hSupport
  obtain ⟨z,hz,hzGraph⟩ := hOrbit t hb₀'
  obtain ⟨z₀,hz₀,_⟩ := positivePower_of_upper_support E hPos zero_le_one hd.le hSupport
  obtain ⟨y,hy,_⟩ := closing_energy_column hPos (p := 0) le_rfl (by simpa only [zero_add] using hz₀)
  refine ⟨y,hy,z,hz,hzGraph,?_⟩
  intro v₀ k source
  let trial (σ : ℝ) := x.energyMap.symm
    (factors.radial (O (z σ - Z (x.F.free (t*σ) y)) + k σ))
  have hTrial : Continuous trial := by
    have hTime : Continuous (fun σ : ℝ => t*σ) := continuous_const.mul continuous_id
    have hv₀ : Continuous v₀ := (E.P (Iic b₀)).continuous.comp
      (Z.continuous.comp ((closing_clock_free_continuous v).comp hTime))
    have hk : Continuous k := (Y.symm.continuous.comp
      (G.continuous.comp (Y.continuous.comp hv₀))).sub (G.continuous.comp hv₀)
    exact x.energyMap.symm.continuous.comp (factors.radial.continuous.comp
      ((O.continuous.comp (hz.sub (Z.continuous.comp
        ((closing_clock_free_continuous y).comp hTime)))).add hk))
  have hSource : Continuous source := by
    simpa only [source,trial,LinearIsometryEquiv.apply_symm_apply] using
      closing_clock_carry_continuous L t hTrial
  refine ⟨hSource,?_⟩
  let price := B*K/L^(j+1)*‖w‖
  have hPrice : 0 ≤ price := by dsimp only [price]; positivity
  have hLocal (σ : ℝ) (_ : σ ∈ Icc (0 : ℝ) 1) : ∃ e,
      Graph x.D.energy.operator (x.J (x.F.free (t*σ) v))
        (x.J (x.F.free (t*σ) y) + trial σ + e) ∧
      E.graphBound m ((1 : Op x.H) (D (x.F.free (t-t*σ) (x.energyMap e)))) price := by
    have hCut : E.P (Iic d) (x.F.free (t*σ) u) = x.F.free (t*σ) v :=
      opening_cut_free_commutes d (t*σ) u
    have hyCut : E.P (Iic d) (x.F.free (t*σ) y) = x.F.free (t*σ) y := by
      have hv : E.P (Iic d) v = v :=
        DFunLike.congr_fun (wickVertexDyadic_windowAbsorb E le_rfl).1 u
      have hyP := projectionGraph (measurableSet_Iic (a := d)) freqMeas hy
      change Graph E.operator (E.P (Iic d) v) (E.P (Iic d) y) at hyP
      rw [hv] at hyP
      have hyFix : E.P (Iic d) y = y := graphUnique hyP hy
      rw [opening_cut_free_commutes,hyFix]
    have hZGraph' : Graph E.operator (Z (E.P (Iic d) (x.F.free (t*σ) u))) (z σ) := by
      rw [hCut]
      exact hzGraph σ
    obtain ⟨a,ha,haN⟩ := (hLeak R hR hRup b (t*σ) w hw).1
    obtain ⟨e,he,b',hb',hb'N⟩ := hCol (y := x.F.free (t*σ) y) hZGraph' ha
    rw [hCut,hyCut] at he
    refine ⟨x.energyMap.symm e, ?_,?_⟩
    · change Graph x.D.energy.operator (x.J (x.F.free (t*σ) v))
        (x.J (x.F.free (t*σ) y) + x.energyMap.symm
          (factors.radial (O (z σ-Z (x.F.free (t*σ) y)) + k σ)) + x.energyMap.symm e)
      rwa [map_add]
    · have ⟨hbFree,hbFreeN⟩ := response_free_energyGraph m (t-t*σ) hb'
      rw [hF] at hbFree hbFreeN
      obtain ⟨g,hg,hgN⟩ := sharpReturn_inverseScaling_power c S hL₀ (Nat.cast_nonneg m) hbFree
      rw [max_eq_right hL,Real.rpow_natCast,hbFreeN] at hgN
      have hg' : Graph (E.power m) (D (x.F.free (t-t*σ) e)) g := by
        dsimp only [E,D]
        rw [hF]
        exact hg
      rw [one_apply_eq_self, LinearIsometryEquiv.apply_symm_apply]
      refine ⟨g,hg',hgN.trans ?_⟩
      calc
        _ ≤ L^m*(B*(K/L^(j+m+1)*‖w‖)) :=
          mul_le_mul_of_nonneg_left
            (hb'N.trans (mul_le_mul_of_nonneg_left haN hB.le)) (by positivity)
        _ = price := by
          dsimp only [price]
          rw [show j+m+1 = j+1+m by omega, pow_add]
          field_simp
  obtain ⟨g,hg,hgN⟩ := rareReturn_closing_wait_installed_graph E L t m hy 1 hPrice trial
    (by simpa only [trial,LinearIsometryEquiv.apply_symm_apply] using hSource) hLocal
  refine ⟨g, ?_, hgN.trans_eq ?_⟩
  · simpa only [one_apply_eq_self,trial,source,LinearIsometryEquiv.apply_symm_apply]
      using hg
  · dsimp only [t,price]
    rw [abs_mul, abs_of_pos hL₀, pow_succ]
    field_simp

end QG.Scalar.Fields
