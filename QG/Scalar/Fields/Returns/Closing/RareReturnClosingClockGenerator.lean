import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockInstalled
import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedInstalledOrbit

/-! The installed generator on the original signed closing orbit. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Spectral Recognition
open private closing_apply_graphControl from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonRegistered
open private closing_nonlinear_vac_graph from QG.Scalar.Fields.Returns.Closing.RareReturnClosingNonlinearQuadratic
open private bandSymbol_bound power_graph_of_projection from QG.Scalar.Scattering.Delay.DelayGraphLimits
open private boundedAdd from QG.Spectral.Continuous
open private opening_band_edge_eventually from QG.Scalar.Fields.Returns.Closing.RareReturnClosingOpeningWait
open private closing_nonlinear_lab_inputs from QG.Scalar.Fields.Returns.Closing.RareReturnClosingNonlinearQuadratic

variable {c : Constants} {x : Realized c}

private theorem closing_clock_free_continuous (v : x.H.E) :
    Continuous fun a : ℝ => x.F.free a v := by
  change Continuous fun a : ℝ => x.F.energy.bounded (forward c.hbar a) v
  exact continuousBoundedOrbit x.F.energy v (by unfold Function.uncurry forward; fun_prop)
    zero_le_one (fun a f => by simp [forward, Complex.norm_exp])

private theorem closing_clock_carry_continuous (L t : ℝ) {trial : ℝ → x.H.E}
    (hTrial : Continuous trial) :
    Continuous fun σ => (x.F.scaling L).symm (x.F.free (t-t*σ) (x.energyMap (trial σ))) := by
  apply (x.F.scaling L).symm.continuous.comp
  simp_rw [← translations_time x.F]
  apply Recognition.continuousAction
  · intro v
    simp_rw [translations_time x.F]
    exact (closing_clock_free_continuous v).comp
      (show Continuous (fun a : ℝ => t-t*a) by fun_prop)
  · exact x.energyMap.continuous.comp hTrial

/-- A fixed graph-controlled factor has a continuous applied energy
column along the free orbit of a sufficiently high input graph. -/
private theorem closing_clock_free_graph_orbit (U : Unitary x.H x.H)
    (hU : GraphControl x.F.energy U) :
    ∃ k : ℕ, ∀ (t : ℝ) {v z : x.H.E}, Graph (x.F.energy.power k) v z →
      ∃ y : ℝ → x.H.E, Continuous y ∧
        ∀ σ : ℝ, Graph x.F.energy.operator (U (x.F.free (t*σ) v)) (y σ) := by
  let E := x.F.energy
  have hE : E.nonnegative := (freeOrbit x.F c.quantum).positive
  obtain ⟨q, C, _, _, hU⟩ := hU 2 (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_ge q
  refine ⟨k, fun t v z hz => ?_⟩
  obtain ⟨w, hw, _⟩ := powerMono hE hk hz
  let V (σ : ℝ) := x.F.free (t*σ)
  let u (σ : ℝ) := U (V σ v)
  have hu : Continuous u :=
    U.continuous.comp ((closing_clock_free_continuous v).comp (show Continuous (fun σ : ℝ => t*σ) by fun_prop))
  have h₂ (σ : ℝ) : E.graphBound 2 (u σ) (C*‖w‖) := by
    have h := closing_apply_graphControl hU (boundedPreserves (powerMeas q)
      (forwardBB c.hbar (t*σ)) hw)
    change E.graphBound 2 (u σ) (C*‖V σ w‖) at h
    rw [show ‖V σ w‖ = ‖w‖ by dsimp only [V]; rw [← translations_time x.F,
      LinearIsometryEquiv.norm_map]] at h
    exact h
  have h₁ (σ : ℝ) : E.graphBound 1 (u σ) (C*‖w‖) := by
    obtain ⟨y, hy, hyN⟩ := h₂ σ
    obtain ⟨p, hp, hpN⟩ := powerMono hE (by norm_num : (1 : ℝ) ≤ 2) hy
    exact ⟨p, hp, hpN.trans hyN⟩
  obtain ⟨y, hy, hGraph⟩ := rareReturn_ordered_powerOrbit hE (p := 1) zero_le_one
    (s := univ) hu.continuousOn (fun σ _ => h₁ σ)
    (fun σ _ => by simpa only [mul_one] using h₂ σ)
  refine ⟨fun σ => y σ - u σ, (continuousOn_univ.mp hy).sub hu, fun σ => ?_⟩
  apply (powerOne E _ _).mp
  rw [sub_add_cancel]
  exact (hGraph σ (mem_univ σ)).1

/-- Assignment gives a continuous physical generator value on the free
orbit of a sufficiently high free graph column. The required order is
fixed by the installed maps. -/
theorem rareReturn_closing_clock_generator_orbit {f : Factors x} (hf : Assigned x f) :
    ∃ k : ℕ, ∀ (t L : ℝ) {v z : x.H.E}, Graph (x.F.energy.power k) v z →
      ∃ a : ℝ → x.H.E,
        (∀ σ : ℝ, Graph x.D.energy.operator (x.J (x.F.free (t*σ) v)) (a σ)) ∧
        Continuous a ∧
        Continuous (fun σ => (x.F.scaling L).symm (x.F.free (t-t*σ) (x.energyMap (a σ)))) := by
  obtain ⟨k, h⟩ := closing_clock_free_graph_orbit (x.J.trans x.energyMap) hf.2.2.2.1
  refine ⟨k, fun t L v z hz => ?_⟩
  obtain ⟨y, hy, hGraph⟩ := h t hz
  let a (σ : ℝ) := x.energyMap.symm (y σ)
  have hCont : Continuous a := x.energyMap.symm.continuous.comp hy
  refine ⟨a, fun σ => ?_, hCont, closing_clock_carry_continuous L t hCont⟩
  apply (transportGraph (sharpReturn_energy_transport x) freqMeas _ _).mpr
  change Graph x.F.energy.operator ((x.J.trans x.energyMap) (x.F.free (t*σ) v))
    (x.energyMap (x.energyMap.symm (y σ)))
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact hGraph σ

/-- The exact first-kick Taylor remainder has each prescribed free
graph order eventually. The order is chosen before the scale, and the
vacuum and exact opening column are subtracted on the original carrier. -/
theorem rareReturn_closing_clock_remainder_power {f : Factors x} (hf : Assigned x f)
    (w : Field x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar) (hx : x.θ.boundary = A.boundary S B)
    (z : Label) (hz : Annular (amplitude c.hbar z)) (hscalar : ScalarOnly (amplitude c.hbar z))
    (T : ℝ) (L b : ℕ → ℝ) (hsmall : SmallSignal L b)
    (hcount : Tendsto (countScale L b) atTop (𝓝 0)) (k : ℕ) :
    ∀ᶠ n in atTop,
      let g := L n • dilate (L n) (amplitude c.hbar z)
      let W₁ (β : ℝ) := A.W S B ((β : ℂ) • g)
      let opening := deriv (fun β : ℝ => W₁ β S.vac) 0
      let r := W₁ (b n) S.vac - S.vac - (b n : ℂ) • opening
      ∃ y, Graph (x.F.energy.power k) r y := by
  obtain ⟨δ, M, hδ, hδM, hBand⟩ := hz.2.2
  have hM := (hδ.trans hδM).le
  let N := normAmp (amplitude c.hbar z)
  obtain ⟨_, _, hFirst⟩ := rareReturn_closing_incident_kick_power A S hF k hδ hM
    (show 0 ≤ N from Real.sqrt_nonneg _)
  filter_upwards [hsmall.1.eventually (eventually_gt_atTop (0 : ℝ)), hsmall.1.eventually hFirst,
    hcount.eventually (ge_mem_nhds zero_lt_one), hsmall.1.eventually
      (opening_band_edge_eventually (c := c) hδ hM (d := 1) zero_lt_one)]
    with n hL hFirstₙ hb hEdge
  intro g W₁ opening r
  obtain ⟨hg, _, hgs, _, _, _⟩ := closing_nonlinear_lab_inputs hz.1 hBand T hL
  obtain ⟨hOpening, _, _⟩ :=
    rareReturn_closing_clock_compensated_identity hf w A S B hx z hz hscalar T hL
  have hCap := rareReturn_closing_opening_energy_cap hf w A S B hx
    hδ hM hL hg hgs hOpening hEdge
  let E := x.F.energy
  have hE : E.nonnegative := (freeOrbit x.F c.quantum).positive
  have hPos : E.P (Ici (0 : ℝ)) = 1 := by
    have hInd : ind (Ici (0 : ℝ)) + ind (Iio 0) = (1 : ℝ → ℂ) := by
      ext a
      by_cases ha : 0 ≤ a <;> simp [ind, ha, not_lt.mpr, lt_of_not_ge]
    ext v
    have hs : E.P (Ici 0) v + E.P (Iio 0) v = v := by
      rw [← boundedInd E measurableSet_Ici, ← boundedInd E measurableSet_Iio,
        ← boundedAdd E (indBB measurableSet_Ici) (indBB measurableSet_Iio), hInd, boundedOne]
    rwa [hE, zero_apply, add_zero] at hs
  have hOpening₀ : E.P (Icc (0 : ℝ) 1) opening = opening := by
    rw [Ici_inter_Iic.symm, E.inter _ _ measurableSet_Ici measurableSet_Iic, hPos, one_mul]
    exact hCap
  obtain ⟨W, _, hW⟩ := power_graph_of_projection E measurableSet_Icc (p := k)
    (Real.rpow_nonneg (by norm_num : 0 ≤ 1+(1 : ℝ)) (max (k : ℝ) 0))
    (fun _ he => bandSymbol_bound he)
  have hOG := hW opening
  rw [hOpening₀] at hOG
  obtain ⟨y, hy, _⟩ := hFirstₙ B hz.1 (fun a ha => hBand a ha) (le_refl N) (b n) hb
  have hv : Graph (E.power k) S.vac S.vac := by
    dsimp only [E]
    rw [hF]
    exact closing_nonlinear_vac_graph S c.hbar k
  have hh := graphMem.mpr ((E.power k).graph.smul_mem (b n : ℂ) (graphMem.mp hOG))
  exact ⟨y - S.vac - (b n : ℂ) • W opening, graphSub (graphSub hy hv) hh⟩

/-- The raised fitted clock uses the physical spectral factor after the
regular rotation and its outer factor. The trial source is a column in
the post-rotation frame, carried through both of those later factors. -/
theorem rareReturn_closing_clock_fitted_graph {f : Factors x} (hf : Assigned x f)
    (Z O : Unitary x.H x.H) (hRegular : f.regular = Z.trans O)
    {u y yP yZ yO k ξ : x.H.E} :
    let P (v : x.H.E) := f.placement
      (f.binding (f.clockRotation.symm (f.occupied (f.emission v))))
    let E := x.F.energy.operator
    let R := f.radial
    let trial := x.energyMap.symm (R (O ξ))
    let remainder := k + (yO-O yZ) + O (yZ-Z yP-ξ) + O (Z (yP-P y))
    Graph E (R (O (Z (P u)))) (R (yO+k)) →
    Graph x.D.energy.operator (x.J u)
      (x.J y + trial + x.energyMap.symm (R remainder)) := by
  intro P E R trial remainder h
  have hProduct (v : x.H.E) : x.energyMap (x.J v) = R (O (Z (P v))) := by
    rw [rareReturn_assigned_energy_order hf, hRegular]
    rfl
  apply (transportGraph (sharpReturn_energy_transport x) freqMeas _ _).mpr
  rw [hProduct u, map_add, map_add, hProduct y]
  change Graph E (R (O (Z (P u))))
    (R (O (Z (P y))) + x.energyMap (x.energyMap.symm (R (O ξ))) +
      x.energyMap (x.energyMap.symm (R remainder)))
  simp only [LinearIsometryEquiv.apply_symm_apply]
  convert h using 1
  dsimp only [remainder]
  simp only [map_add, map_sub]
  abel

/-- The fitted particle generator is the radial conjugate of the free
energy. At each reached date, the installed generator is its conjugate
through the outer factor, the split rotation and the full prefix. -/
theorem rareReturn_closing_clock_fitted_graph_iff {f : Factors x} (hf : Assigned x f)
    (Z O : Unitary x.H x.H) (hRegular : f.regular = Z.trans O) (u j : x.H.E) :
    let P (v : x.H.E) := f.placement
      (f.binding (f.clockRotation.symm (f.occupied (f.emission v))))
    let Hₚ : Spectrum x.H := (Witness.carriedPVM f.radial.symm x.F.energy).spectral
    Graph x.D.energy.operator (x.J u) (x.J j) ↔
      Graph Hₚ.operator (O (Z (P u))) (O (Z (P j))) := by
  intro P Hₚ
  have hProduct (v : x.H.E) : x.energyMap (x.J v) = f.radial (O (Z (P v))) := by
    rw [rareReturn_assigned_energy_order hf, hRegular]
    rfl
  have hTransport : Transported Hₚ x.F.energy f.radial := by
    simpa only [Hₚ, LinearIsometryEquiv.symm_symm] using
      transportSymm (Witness.carried f.radial.symm x.F.energy)
  trans Graph x.F.energy.operator (x.energyMap (x.J u)) (x.energyMap (x.J j))
  · exact transportGraph (sharpReturn_energy_transport x) freqMeas _ _
  · rw [hProduct u, hProduct j]
    exact (transportGraph hTransport freqMeas _ _).symm

private theorem closing_clock_bound_add {p K₁ K₂ : ℝ} {v₁ v₂ : x.H.E}
    (h₁ : x.F.energy.graphBound p v₁ K₁) (h₂ : x.F.energy.graphBound p v₂ K₂) :
    x.F.energy.graphBound p (v₁+v₂) (K₁+K₂) := by
  obtain ⟨z₁, hz₁, hz₁N⟩ := h₁
  obtain ⟨z₂, hz₂, hz₂N⟩ := h₂
  exact ⟨z₁+z₂, graphMem.mpr ((x.F.energy.power p).graph.add_mem
    (graphMem.mp hz₁) (graphMem.mp hz₂)),
    (norm_add_le _ _).trans (add_le_add hz₁N hz₂N)⟩

/-- Pointwise input to the installed-source estimate, with all four
errors measured after the same signed flight, inverse registration,
closing displacement and inverse dilation. -/
theorem rareReturn_closing_clock_fitted_local_price {f : Factors x} (hf : Assigned x f)
    (Z O : Unitary x.H x.H) (hRegular : f.regular = Z.trans O)
    (S : Sectors x.H) (q : Amp) (b L a p : ℝ)
    {u y yP yZ yO k ξ : x.H.E} {Krad Kout Krot Kpre : ℝ} :
    let P (v : x.H.E) := f.placement
      (f.binding (f.clockRotation.symm (f.occupied (f.emission v))))
    let Hₚ : Spectrum x.H := (Witness.carriedPVM f.radial.symm x.F.energy).spectral
    let U := x.J.trans x.energyMap
    let D := (x.F.scaling L).symm
    let Q := unitaryOp (((U.trans D).symm.trans (S.displacement (-((b : ℂ) • q)))).trans D)
    let move (z : x.H.E) := Q (D (x.F.free a (f.radial z)))
    let trial := x.energyMap.symm (f.radial (O ξ))
    Graph Hₚ.operator (O (Z (P u))) (yO+k) →
    x.F.energy.graphBound p (move k) Krad →
    x.F.energy.graphBound p (move (yO-O yZ)) Kout →
    x.F.energy.graphBound p (move (O (yZ-Z yP-ξ))) Krot →
    x.F.energy.graphBound p (move (O (Z (yP-P y)))) Kpre →
    ∃ e, Graph x.D.energy.operator (x.J u) (x.J y + trial + e) ∧
      x.F.energy.graphBound p (Q (D (x.F.free a (x.energyMap e))))
        (Krad + Kout + Krot + Kpre) := by
  intro P Hₚ U D Q move trial h hRad hOut hRot hPre
  have hTransport : Transported Hₚ x.F.energy f.radial := by
    simpa only [Hₚ, LinearIsometryEquiv.symm_symm] using
      transportSymm (Witness.carried f.radial.symm x.F.energy)
  have hE := (transportGraph hTransport freqMeas _ _).mp h
  let kₒ := yO-O yZ
  let k𝓏 := O (yZ-Z yP-ξ)
  let kₚ := O (Z (yP-P y))
  let e := x.energyMap.symm (f.radial (k+kₒ+k𝓏+kₚ))
  refine ⟨e, rareReturn_closing_clock_fitted_graph hf Z O hRegular hE, ?_⟩
  have hSum := closing_clock_bound_add (closing_clock_bound_add
    (closing_clock_bound_add hRad hOut) hRot) hPre
  change x.F.energy.graphBound p (move k + move kₒ + move k𝓏 + move kₚ)
    (Krad + Kout + Krot + Kpre) at hSum
  have hMove : move (k+kₒ+k𝓏+kₚ) = move k + move kₒ + move k𝓏 + move kₚ := by
    simp only [move, map_add]
  simpa only [e, LinearIsometryEquiv.apply_symm_apply, ← hMove] using hSum

/-- A continuous fitted source in the post-rotation frame is continuous
after the physical carrying map, at the original signed free dates. -/
theorem rareReturn_closing_clock_fitted_source_continuous {f : Factors x}
    (O : Unitary x.H x.H) (L t : ℝ) {ξ : ℝ → x.H.E} (hξ : Continuous ξ) :
    let trial (σ : ℝ) := x.energyMap.symm (f.radial (O (ξ σ)))
    Continuous (fun σ => (x.F.scaling L).symm (x.F.free (t-t*σ) (x.energyMap (trial σ)))) :=
  closing_clock_carry_continuous L t
    (x.energyMap.symm.continuous.comp (f.radial.continuous.comp (O.continuous.comp hξ)))

/-- When the two fitted factors have graph control, the exact splitting
commutator on the reached orbit is a continuous source. The source is
transported by the installed outer and radial factors before the
remaining signed flight. -/
theorem rareReturn_closing_clock_fitted_commutator_source {f : Factors x}
    (Z O : Unitary x.H x.H) (hZ : GraphControl x.F.energy Z) :
    let P := ((((f.emission.trans f.occupied).trans f.clockRotation.symm).trans
      f.binding).trans f.placement)
    GraphControl x.F.energy P →
    ∃ k : ℕ, ∀ (t L : ℝ) {v z : x.H.E}, Graph (x.F.energy.power k) v z →
      ∃ yP yZ : ℝ → x.H.E,
        (∀ σ : ℝ, Graph x.F.energy.operator (P (x.F.free (t*σ) v)) (yP σ)) ∧
        (∀ σ : ℝ, Graph x.F.energy.operator (Z (P (x.F.free (t*σ) v))) (yZ σ)) ∧
        Continuous (fun σ => (x.F.scaling L).symm
          (x.F.free (t-t*σ) (f.radial (O (yZ σ - Z (yP σ)))))) := by
  intro P hP
  obtain ⟨kP, hPGraph⟩ := closing_clock_free_graph_orbit P hP
  obtain ⟨kZ, hZGraph⟩ := closing_clock_free_graph_orbit (P.trans Z)
    (Canonical.graphControl_trans hP hZ)
  refine ⟨max kP kZ, fun t L v z hz => ?_⟩
  have hE := (freeOrbit x.F c.quantum).positive
  have hkp : (kP : ℝ) ≤ (max kP kZ : ℕ) := by exact_mod_cast le_max_left kP kZ
  have hkz : (kZ : ℝ) ≤ (max kP kZ : ℕ) := by exact_mod_cast le_max_right kP kZ
  obtain ⟨_, hyP, _⟩ := powerMono hE hkp hz
  obtain ⟨_, hyZ, _⟩ := powerMono hE hkz hz
  obtain ⟨yP, hContP, hGP⟩ := hPGraph t hyP
  obtain ⟨yZ, hContZ, hGZ⟩ := hZGraph t hyZ
  refine ⟨yP, yZ, hGP, hGZ, ?_⟩
  have hξ : Continuous (fun σ => yZ σ - Z (yP σ)) := hContZ.sub (Z.continuous.comp hContP)
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    rareReturn_closing_clock_fitted_source_continuous (f := f) O L t hξ

end QG.Scalar.Fields
