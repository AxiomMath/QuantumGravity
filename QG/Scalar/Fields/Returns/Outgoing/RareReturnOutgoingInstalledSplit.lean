import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingSoftColourGraphs

/-! Exact lower, complementary and regular columns of the installed clock. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical QG.Spectral

open private response_projection_complement
  from QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport
open private positivePower_of_upper_support
  from QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice
open private closing_apply_graphControl closing_energy_column
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonRegistered

variable {c : Constants} {x : Realized c} {factors : Factors x}

private theorem outgoing_complement_column (V : Unitary x.H x.H)
    (hV : GraphControl x.F.energy V) :
    ∃ m : ℕ, ∃ K > (0 : ℝ), ∀ {v y z : x.H.E}, Graph x.F.energy.operator v y →
      Graph (x.F.energy.power m) v z →
      ∃ e, Graph x.F.energy.operator (V v) (V y + e) ∧ ‖e‖ ≤ K*‖z‖ := by
  let E := x.F.energy
  obtain ⟨q, _, K, hK, hCol⟩ := rareReturn_closing_radial_column V hV (p := 0) le_rfl
  obtain ⟨m, hm⟩ := exists_nat_ge q
  refine ⟨m, K, hK, fun {v y z} hy hz => ?_⟩
  obtain ⟨w, hw, hwN⟩ := powerMono (freeOrbit x.F c.quantum).positive hm hz
  obtain ⟨y', e, hy', he, e', he', heN⟩ := hCol hw
  rw [graphUnique hy' hy] at he
  rw [← (powerZero E _ _).mp he', V.norm_map] at heN
  have hTransport : Transported (Witness.carriedPVM V.symm E).spectral E V := by
    simpa only [LinearIsometryEquiv.symm_symm] using
      transportSymm (Witness.carried V.symm E)
  have h := (transportGraph hTransport freqMeas _ _).mp he
  rw [map_add] at h
  exact ⟨V e, h, by rw [V.norm_map]; exact heN.trans (mul_le_mul_of_nonneg_left hwN hK.le)⟩

/-- The signed generator defect is the sum of the strict lower radial
column, the split-rotation commutator on the low incident part, and the
two complementary columns. The identity intervals erase the prefix
on the low incident cap and the outer factor on the low output cap. -/
theorem rareReturn_outgoing_installed_graph_split {pack : Packets x} {collision : CollisionData}
    (radial : RadialProduct.Data pack collision factors) (hA : Assigned x factors)
    (Z O : Unitary x.H x.H) (hReg : factors.regular = Z.trans O)
    (hZ : GraphControl x.F.energy Z) (hO : GraphControl x.F.energy O)
    (hRadial : GraphControl x.F.energy factors.radial)
    {d b₀ : ℝ} (hd : 0 ≤ d) (hEdge : 0 < c.mass*radial.M.B) (hb₀ : b₀ < c.mass*radial.M.B)
    (hPrefix : ∀ v, boundedEnergy x d v →
      factors.placement (factors.binding (factors.clockRotation.symm
        (factors.occupied (factors.emission v)))) = v)
    (hOuter : ∀ v, boundedEnergy x b₀ v → O v = v) :
    ∃ n : ℕ, ∃ B > (0 : ℝ),
      ∀ {u y eI wO k : x.H.E},
        let E := x.F.energy
        let U := x.J.trans x.energyMap
        let u₀ := E.P (Iic d) u
        let u₁ := E.P (Ioi d) u
        let z₀ := Z u₀
        let v := E.P (Iic b₀) (O z₀)
        let z₁ := E.P (Ioi b₀) z₀
        let T := coarseFreeEnergy x (c.mass*radial.M.B/32)
        let Hₚ : Spectrum x.H := (Witness.carriedPVM factors.radial.symm E).spectral
        Graph E.operator u y →
        Graph E.operator (U u₁) (U (E.P (Ioi d) y) + eI) →
        Graph (E.power n) z₁ wO →
        Graph Hₚ.operator v (T v + k) →
        ∃ yZ e, Graph E.operator z₀ yZ ∧
          let trial := x.energyMap.symm (factors.radial (O (yZ-Z (E.P (Iic d) y))))
          Graph x.D.energy.operator (x.J u) (x.J y + trial + e) ∧
          ‖e‖ ≤ ‖k‖ + ‖eI‖ + B*‖wO‖ := by
  let E := x.F.energy
  let U := x.J.trans x.energyMap
  let V := O.trans factors.radial
  let P := ((((factors.emission.trans factors.occupied).trans factors.clockRotation.symm).trans
    factors.binding).trans factors.placement)
  have hU (v : x.H.E) : U v = factors.radial (O (Z (P v))) := by
    change x.energyMap (x.J v) = _
    rw [rareReturn_assigned_energy_order hA, hReg]
    rfl
  obtain ⟨n, B, hBn, hO'⟩ := outgoing_complement_column V
    (QG.Canonical.graphControl_trans hO hRadial)
  refine ⟨n, B, hBn, ?_⟩
  intro u y eI wO k E' U' u₀ u₁ z₀ v z₁ T Hₚ _ heI hwO hk
  let y₀ := E.P (Iic d) y
  let y₁ := E.P (Ioi d) y
  have hCut {b : ℝ} (w : x.H.E) : boundedEnergy x b (E.P (Iic b) w) :=
    DFunLike.congr_fun (wickVertexDyadic_windowAbsorb E (le_refl (a := b))).1 w
  have hSum {b : ℝ} (w : x.H.E) : E.P (Iic b) w + E.P (Ioi b) w = w := by
    simpa only [E, compl_Iic] using
      response_projection_complement (x := x) (Iic b) measurableSet_Iic w
  have hFix (w : x.H.E) : P (E.P (Iic d) w) = E.P (Iic d) w :=
    hPrefix _ (hCut w)
  have hOutFix (w : x.H.E) : O (E.P (Iic b₀) w) = E.P (Iic b₀) w :=
    hOuter _ (hCut w)
  have hv : v = E.P (Iic b₀) z₀ := by
    let J := E.P (Iic b₀)
    change J (O z₀) = J z₀
    have hJ : J.adjoint = J := (E.symm _ measurableSet_Iic).adjoint_eq
    apply ext_inner_left ℂ
    intro a
    rw [← J.adjoint_inner_left, hJ, ← J.adjoint_inner_left, hJ]
    have h := O.inner_map_map (J a) z₀
    rw [hOutFix a] at h
    exact h
  have hvLow : E.P (Iio (c.mass*radial.M.B)) v = v := by
    rw [hv]
    change (E.P (Iio (c.mass*radial.M.B)) * E.P (Iic b₀)) z₀ = _
    rw [← E.inter _ _ measurableSet_Iio measurableSet_Iic,
      inter_eq_right.mpr (fun _ ht => mem_Iio.mpr ((mem_Iic.mp ht).trans_lt hb₀))]
  have hE := (freeOrbit x.F c.quantum).positive
  obtain ⟨q, C, hq, _, hMap⟩ := hZ 1 zero_le_one
  obtain ⟨w, hw, _⟩ := positivePower_of_upper_support E hE hq hd (v := u₀) (by
    change ∀ᵐ e ∂E.law (E.P (Iic d) u), e ∈ Iic d
    rw [projLaw E measurableSet_Iic]
    exact ae_restrict_mem measurableSet_Iic)
  obtain ⟨z, hz, _⟩ := closing_apply_graphControl hMap hw
  obtain ⟨yZ, hyZ, _⟩ := closing_energy_column hE (p := 0) le_rfl (by simpa only [zero_add] using hz)
  have hyV : T v = E.P (Iic b₀) yZ := by
    have hGraph := (rareReturn_closing_radial_lower_column radial hEdge hvLow).1
    apply graphUnique hGraph
    rw [hv]
    exact projectionGraph measurableSet_Iic freqMeas hyZ
  obtain ⟨eO, heO, heON⟩ := hO' (projectionGraph measurableSet_Ioi freqMeas hyZ) hwO
  have hRTransport : Transported Hₚ E factors.radial := by
    simpa only [Hₚ, LinearIsometryEquiv.symm_symm] using
      transportSymm (Witness.carried factors.radial.symm E)
  have hLow := (transportGraph hRTransport freqMeas _ _).mp hk
  let rZ := V (yZ - Z y₀)
  let e := x.energyMap.symm (factors.radial k + eI + eO)
  refine ⟨yZ, e, hyZ, ?_, ?_⟩
  · apply (transportGraph (sharpReturn_energy_transport x) freqMeas _ _).mpr
    have hInput : U u = factors.radial v + V z₁ + U u₁ := by
      rw [← hSum u, map_add]
      rw [show U u₀ = V z₀ by rw [hU, show P u₀ = u₀ from hFix u]; rfl]
      congr 1
      calc
        V z₀ = V (E.P (Iic b₀) z₀ + z₁) := by rw [hSum]
        _ = _ := by rw [map_add, hv]; simp only [V, LinearIsometryEquiv.trans_apply, hOutFix]
    have hySum : U y₀ + U y₁ = U y := by rw [← map_add, hSum]
    have hyReg : factors.radial (T v) + V (E.P (Ioi b₀) yZ) = V yZ := by
      rw [hyV, ← show V (E.P (Iic b₀) yZ) = factors.radial (E.P (Iic b₀) yZ) from
        congrArg factors.radial (hOutFix yZ), ← map_add, hSum]
    have hyEnter : U y₀ = V (Z y₀) := by rw [hU, show P y₀ = y₀ from hFix y]; rfl
    have hValue :
        factors.radial (T v+k) + (V (E.P (Ioi b₀) yZ)+eO) + (U y₁+eI) =
          U y + rZ + (factors.radial k + eI + eO) := by
      rw [map_add, show rZ = V (yZ - Z y₀) from rfl, map_sub, ← hyEnter, ← hySum, ← hyReg]
      abel
    have hGraph : Graph E.operator (factors.radial v + V z₁ + U u₁)
        (factors.radial (T v+k) + (V (E.P (Ioi b₀) yZ)+eO) + (U y₁+eI)) :=
      graphMem.mpr (E.operator.graph.add_mem
        (E.operator.graph.add_mem (graphMem.mp hLow) (graphMem.mp heO)) (graphMem.mp heI))
    rw [← hInput, hValue] at hGraph
    change Graph E.operator (U u)
      (x.energyMap (x.J y + x.energyMap.symm rZ + e))
    rw [map_add, map_add, LinearIsometryEquiv.apply_symm_apply,
      show x.energyMap e = _ from x.energyMap.apply_symm_apply _]
    exact hGraph
  · change ‖x.energyMap.symm (factors.radial k + eI + eO)‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    exact (norm_add_le _ _).trans
      (add_le_add (by simpa only [factors.radial.norm_map] using norm_add_le (factors.radial k) eI) heON)

end QG.Scalar.Fields
