import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredPrefixTail
import QG.Scalar.BlackHoles.Microscopic.Clocks.PlacementGraphs

/-! The square enclosure needed from the principal placement supplier,
and its consequence on the original reached graph. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Witness Canonical QG.Spectral QG.Approximation
open private reached_prefix_mass_pos from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport

variable {c : Constants}

/-- The full selected placement difference takes values in the closed
high-square subspace from Volume I's enclosing-projection test. -/
def RareReturnRegisteredPlacementEnclosure (P : QG.Scalar.Integration.PrincipalFactors c)
    (S : Sectors completedHilbert) (J₀ : ℝ) : Prop :=
  ∀ v : completedHilbert.E,
    let U : Unitary completedHilbert completedHilbert := P.placement.map
    responseSquareCut S J₀ (U v - v) = U v - v

/-- A decomposition of the actual placement difference suffices when
every output term is in the same closed high-square subspace. -/
theorem rareReturn_registered_placement_enclosure_of_bands
    (P : QG.Scalar.Integration.PrincipalFactors c) (S : Sectors completedHilbert) {ι : Type}
    (D : QG.Scalar.Microscopic.PlacementBands (elementaryInputs c).witness.F.energy
      (show Unitary completedHilbert completedHilbert from P.placement.map) ι)
    {J₀ : ℝ} (hD : ∀ i v, responseSquareCut S J₀ (D.term i v) = D.term i v) :
    RareReturnRegisteredPlacementEnclosure P S J₀ := by
  intro v U
  exact ((D.strongSum v).mapL (responseSquareCut S J₀)).unique
    ((D.strongSum v).congr_fun (fun i => hD i v))

/-- The physical enclosing-projection condition fixes the strict
low-square projection in both directions of the same selected map. -/
theorem rareReturn_registered_placement_fixes_low_square
    (P : QG.Scalar.Integration.PrincipalFactors c) (S : Sectors completedHilbert) {J₀ : ℝ}
    (h : RareReturnRegisteredPlacementEnclosure P S J₀) (v : completedHilbert.E) :
    let U : Unitary completedHilbert completedHilbert := P.placement.map
    let low := (responseSquareObservable.spectral S).P (Iio J₀) v
    U low = low ∧ U.symm low = low := by
  intro U low
  let A := responseSquareObservable.spectral S
  let high := responseSquareCut S J₀
  have hOrth : high low = 0 := by
    change (A.P (Ici J₀) * A.P (Iio J₀)) v = 0
    have hd : Disjoint (Ici J₀) (Iio J₀) :=
      disjoint_left.mpr fun _ ha hb => (not_lt_of_ge (mem_Ici.mp ha)) (mem_Iio.mp hb)
    rw [← A.inter _ _ measurableSet_Ici measurableSet_Iio, hd.inter_eq]
    exact (lawZero A MeasurableSet.empty v).mp measure_empty
  have hAdj : high.adjoint = high := (A.symm _ measurableSet_Ici).adjoint_eq
  have hBack : U.symm low = low := by
    apply ext_inner_left ℂ
    intro u
    have hi : ⟪U u - u, low⟫_ℂ = 0 := calc
      _ = ⟪high (U u - u), low⟫_ℂ := congrArg (fun t => ⟪t, low⟫_ℂ) (h u).symm
      _ = ⟪U u - u, high low⟫_ℂ := by rw [← ContinuousLinearMap.adjoint_inner_right, hAdj]
      _ = 0 := by rw [hOrth, inner_zero_right]
    rw [inner_sub_left, sub_eq_zero] at hi
    calc
      _ = ⟪U u, low⟫_ℂ := by rw [← U.inner_map_map, U.apply_symm_apply]
      _ = _ := hi
  exact ⟨(congrArg U hBack).symm.trans (U.apply_symm_apply low), hBack⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
/-- On the bounded strict slice of the actual free graph, the first five
selected maps preserve its two vectors and the original energy image.
Only the full principal-placement enclosure is added to the first-four
support tests. -/
theorem rareReturn_outgoing_selected_first_five_bounded_graph {n : ℕ} {C τ : ℝ}
    {D : QG.Scalar.Binding.BindingReserveInputs.Data (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration n C τ}
    {O : QG.Scalar.Integration.RegisteredOccupiedInputs D} (L : QG.Scalar.Integration.RegisteredOpeningColumns O)
    (H : L.Bounds) (P : QG.Scalar.Integration.PrincipalFactors c)
    (hHard : ∀ j w, QG.Scalar.Binding.OccupiedHard.HardFraction (elementaryInputs c).witness (1/20) (O.Q j w))
    (S : Sectors completedHilbert) (hF : (elementaryInputs c).witness.F = S.fock c.hbar)
    {J₀ h d a : ℝ} (hPlace : RareReturnRegisteredPlacementEnclosure P S J₀)
    (hh : 0 ≤ h) (hSmall : h ≤ c.mass/40) (hGap : h ≤ d/20)
    (hProduct : h*a ≤ c.mass^2 * QG.Scalar.Binding.radiusCalibration.κ^(-8/3 : ℝ)/8)
    (hSquare : h*a/c.hbar^2 < J₀) {v y : completedHilbert.E}
    (hv : RareReturnLegCap (elementaryInputs c).witness h v)
    (hGraph : Graph (elementaryInputs c).witness.F.energy.operator v y) :
    let E := (elementaryInputs c).witness.F.energy
    let q : Op completedHilbert := E.P (Iic a ∩ Ioi d)
    let F := L.family H P
    let U : Unitary completedHilbert completedHilbert :=
      ((((F.emission.map.trans F.occupied.map).trans F.clockRotation.map.symm).trans
        F.binding.map).trans F.placement.map)
    U (q v) = q v ∧ U (q y) = q y ∧ Graph E.operator (U (q v)) (U (q y)) := by
  intro E q F U
  let I := Iic a ∩ Ioi d
  have hI : MeasurableSet I := measurableSet_Iic.inter measurableSet_Ioi
  have hLow (w : completedHilbert.E) : E.P (Ioi d) (q w) = q w := by
    change (E.P (Ioi d) * E.P I) w = E.P I w
    rw [← E.inter _ _ measurableSet_Ioi hI, inter_eq_right.mpr (show I ⊆ Ioi d from inter_subset_right)]
  have hTop (w : completedHilbert.E) : E.P (Iic a) (q w) = q w := by
    change (E.P (Iic a) * E.P I) w = E.P I w
    rw [← E.inter _ _ measurableSet_Iic hI, inter_eq_right.mpr (show I ⊆ Iic a from inter_subset_left)]
  have hFix (w : completedHilbert.E) (hw : RareReturnLegCap (elementaryInputs c).witness h w) :
      U (q w) = q w := by
    have hs := hw.projection hI
    have hFour : F.binding.map (F.clockRotation.map.symm
        (F.occupied.map (F.emission.map (q w)))) = q w :=
      rareReturn_outgoing_selected_first_four_fixed L H P hHard hh hs
        hSmall hGap (hLow w) (hTop w) hProduct
    let V : Unitary completedHilbert completedHilbert := F.placement.map
    calc
      U (q w) = V (q w) := congrArg (fun t : completedHilbert.E => V t) hFour
      _ = q w := rareReturn_outgoing_placement_fixes_square_cap S hF
        P.placement.map hh hs (hTop w) hSquare
        (fun t => (rareReturn_registered_placement_fixes_low_square P S hPlace t).1)
  have hV := hFix v hv
  have hY := hFix y (hv.image S hF hGraph)
  refine ⟨hV, hY, ?_⟩
  rw [hV,hY]
  exact projectionGraph hI freqMeas hGraph

/-- The growing laboratory cut lies strictly below any positive
physical square threshold once the bounded-count leg cap holds. -/
theorem rareReturn_outgoing_bounded_placement_threshold
    (c : Constants) {J₀ : ℝ} (hJ : 0 < J₀) :
    ∀ᶠ L : ℝ in atTop, ∀ h ≤ L^(-1/4 : ℝ),
      h*(c.mass*L^(1/32 : ℝ))/c.hbar^2 < J₀ := by
  have hm := reached_prefix_mass_pos (c := c)
  have hDecay : Tendsto (fun L : ℝ => c.mass * L^(-(7/32 : ℝ))) atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < 7/32 by norm_num)).const_mul c.mass
  have hSmall := hDecay.eventually (gt_mem_nhds (show 0 < J₀*c.hbar^2 by positivity [c.quantum]))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hSmall] with L hL hSmall
  intro h hh
  apply (div_lt_iff₀ (by positivity [c.quantum])).mpr
  calc
    _ ≤ L^(-1/4 : ℝ)*(c.mass*L^(1/32 : ℝ)) :=
      mul_le_mul_of_nonneg_right hh (by positivity)
    _ = c.mass*L^(-(7/32 : ℝ)) := by
      rw [mul_left_comm, ← Real.rpow_add (zero_lt_one.trans_le hL)]
      norm_num
    _ < _ := hSmall

end QG.Scalar.Fields
