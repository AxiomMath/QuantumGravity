import QG.Scalar.Fields.Occupation.ScalarConversionFock
import QG.Scalar.Fields.Occupation.ConversionCarrier
import QG.Scalar.Fields.Occupation.ConstructorSupport

/-! Bounded polarized slabs and boundaries for the concrete staged scalar
Fock generator, with an explicit tensor supplier. -/

noncomputable section

open Filter MeasureTheory Set NormedSpace QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open scoped Classical Topology ComplexConjugate

namespace QG.Scalar.Fields.ScalarConversion

open private occupied_soft_projection_zero occupied_soft_body_cap occupied_soft_square_le
  occupied_soft_multiplier occupied_soft_spectral_sum_fixes from QG.Scalar.Fields.Occupation.OccupiedSoft QG.Scalar.Fields.Occupation.OccupiedSoftSlabs
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph

set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c}

/-- The manuscript's real narrow and wide energy multipliers and the
self-adjoint nearby position factor at each original window setting. -/
structure OuterWindows (H : Hilbert) where
  B : ℕ → ℝ
  B_nonneg : ∀ j, 0 ≤ B j
  near : ℕ → Op H
  near_selfAdjoint : ∀ j, IsSelfAdjoint (near j)
  χ : ℕ → ℝ → ℂ
  χwide : ℕ → ℝ → ℂ
  bounded : ∀ j, IsBoundedBorel (χ j) ∧ IsBoundedBorel (χwide j)
  χ_real : ∀ j e, star (χ j e) = χ j e
  χwide_real : ∀ j e, star (χwide j e) = χwide j e
  lower_edge : ∀ j e, e < c.mass * (B j / 4) → χ j e = 0 ∧ χwide j e = 0

private def price (W : Canonical.RadialDelay.Windows) (D : OuterWindows (c := c) x.H) (j : ℕ) : ℝ :=
  (W.stage (D.B j) : ℝ)^(-(3 / 4) : ℝ)

/-- The scalar stage Hamiltonian plus the tensor input, with the literal
whole-list carrier on both sides of the nearby factors. -/
def windowSandwich (S : Sectors x.H) (W : Canonical.RadialDelay.Windows)
    (D : OuterWindows (c := c) x.H) {a : ℝ} (ha : 0 < a) (tensor : ℕ → Op x.H) (j : ℕ) :
    Op x.H :=
  let P := outerConversionProjection S c (D.B j) (price W D j)
  let G := stageFockHamiltonian c (S.fock c.hbar) ha (D.B j) + tensor j
  P * D.near j * G * D.near j * P

theorem windowSandwich_selfAdjoint (S : Sectors x.H) (W : Canonical.RadialDelay.Windows)
    (D : OuterWindows (c := c) x.H) {a : ℝ} (ha : 0 < a) (tensor : ℕ → Op x.H)
    (hTensor : ∀ j, IsSelfAdjoint (tensor j)) (j : ℕ) :
    IsSelfAdjoint (windowSandwich S W D ha tensor j) := by
  have hP := (outerConversionProjection_project S (D.B j) (price W D j)).1.star_eq
  simp only [IsSelfAdjoint, windowSandwich, star_mul, star_add, hP,
    (D.near_selfAdjoint j).star_eq, (stageFockHamiltonian_selfAdjoint c _ ha (D.B j)).star_eq,
    (hTensor j).star_eq, mul_assoc]

/-- One polarized term of the original conversion sum. -/
def windowHamiltonian (S : Sectors x.H) (W : Canonical.RadialDelay.Windows)
    (D : OuterWindows (c := c) x.H) {a : ℝ} (ha : 0 < a) (tensor : ℕ → Op x.H) (j : ℕ) :
    Op x.H :=
  let E := x.F.energy
  let N := E.bounded (fun e => D.χ j e * D.χ j e)
  let M := E.bounded (D.χwide j)
  let R := windowSandwich S W D ha tensor j
  (1 / 2 : ℂ) • (N * R * M + M * R * N)

theorem windowHamiltonian_selfAdjoint (S : Sectors x.H) (W : Canonical.RadialDelay.Windows)
    (D : OuterWindows (c := c) x.H) {a : ℝ} (ha : 0 < a) (tensor : ℕ → Op x.H)
    (hTensor : ∀ j, IsSelfAdjoint (tensor j)) (j : ℕ) :
    IsSelfAdjoint (windowHamiltonian S W D ha tensor j) := by
  have hχ : IsBoundedBorel (fun e => D.χ j e * D.χ j e) :=
    bbMul (D.bounded j).1 (D.bounded j).1
  have hN : IsSelfAdjoint (x.F.energy.bounded (fun e => D.χ j e * D.χ j e)) := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, boundedAdj _ hχ]
    congr 1
    funext e
    change star (D.χ j e * D.χ j e) = _
    simp only [star_mul, D.χ_real]
  have hM : IsSelfAdjoint (x.F.energy.bounded (D.χwide j)) := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, boundedAdj _ (D.bounded j).2]
    congr 1
    exact funext (D.χwide_real j)
  simp only [IsSelfAdjoint, windowHamiltonian, star_smul, star_add, star_mul,
    hN.star_eq, hM.star_eq, (windowSandwich_selfAdjoint S W D ha tensor hTensor j).star_eq,
    Complex.star_def, map_div₀, map_one, map_ofNat, mul_assoc]
  rw [add_comm]

/-- An energy cap below the original wide lower edge kills the whole window term. -/
theorem windowHamiltonian_below (S : Sectors x.H) (W : Canonical.RadialDelay.Windows)
    (D : OuterWindows (c := c) x.H) {a : ℝ} (ha : 0 < a) (tensor : ℕ → Op x.H)
    (j : ℕ) {d : ℝ} {v : x.H.E} (hd : d < c.mass * (D.B j / 4))
    (hv : x.F.energy.P (Iic d) v = v) :
    windowHamiltonian S W D ha tensor j v = 0 := by
  let R := windowSandwich S W D ha tensor j
  let E := x.F.energy
  obtain ⟨hχ, hχwide⟩ := D.bounded j
  have hZero := rareReturn_outer_conversion_kernel E hχ hχwide R hd
    (fun e he => (D.lower_edge j e he).1) (fun e he => (D.lower_edge j e he).2) hv
  change (1 / 2 : ℂ) • (E.bounded (fun e => D.χ j e * D.χ j e)
    (R (E.bounded (D.χwide j) v)) +
    E.bounded (D.χwide j) (R (E.bounded (fun e => D.χ j e * D.χ j e) v))) = 0
  rw [hZero, smul_zero]

/-- The start can be increased in the original choice of windows. This
turns the eventual stage-price inequality into the uniform kernel
required for bounded ultrasoft columns of every size. -/
theorem exists_outerStart (W : Canonical.RadialDelay.Windows) :
    ∃ A ≥ (1 : ℝ), ∀ r ≥ A, ∀ B : ℝ, 0 ≤ B → B ≤ 4*r → 1 ≤ W.stage B →
      r * (r^4)⁻¹ ≤ (W.stage B : ℝ)^(-(3 / 4) : ℝ) := by
  obtain ⟨A, hA⟩ := eventually_atTop.1 (rareReturn_conversion_stage_price W)
  exact ⟨max A 1, le_max_right _ _, fun r hr => (hA r ((le_max_left _ _).trans hr)).2⟩

theorem windowHamiltonian_soft (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (W : Canonical.RadialDelay.Windows) (D : OuterWindows (c := c) x.H) {a : ℝ} (ha : 0 < a)
    (tensor : ℕ → Op x.H) {A : ℝ}
    (hPrice : ∀ r ≥ A, ∀ B : ℝ, 0 ≤ B → B ≤ 4*r → 1 ≤ W.stage B →
      r * (r^4)⁻¹ ≤ (W.stage B : ℝ)^(-(3 / 4) : ℝ))
    (hStart : ∀ j, 4 * A < D.B j) (hStage : ∀ j, 1 ≤ W.stage (D.B j))
    {r : ℝ} {v : x.H.E} (hv : OccupiedSoftColumn c S r v) (j : ℕ) :
    windowHamiltonian S W D ha tensor j v = 0 := by
  let R := windowSandwich S W D ha tensor j
  let E := x.F.energy
  let N := E.bounded (fun e => D.χ j e * D.χ j e)
  let M := E.bounded (D.χwide j)
  change (1 / 2 : ℂ) • (N (R (M v)) + M (R (N v))) = 0
  obtain ⟨hχ, hχwide⟩ := D.bounded j
  by_cases hB : D.B j ≤ 4*r
  · have hr : A ≤ r := by linarith [hStart j]
    have hP {f : ℝ → ℂ} (hf : IsBoundedBorel f) : R (E.bounded f v) = 0 := by
      let P := outerConversionProjection S c (D.B j) (price W D j)
      have hZero := occupied_soft_projection_zero S hF (outerConversionProjection_project S _ _)
        (occupied_soft_multiplier S hF hf hv)
        (fun n (k : Shell n) => price W D j < outerSmallSquare c (D.B j) k)
        (fun n => (outerConversionProjection_read S (D.B j) (price W D j) (E.bounded f v) n).mono
          fun _ h hn => (h hn).2.2.2.1)
        (fun _ _ he hLeg hTest => hTest.not_ge
          ((occupied_soft_square_le (occupied_soft_body_cap he) hLeg).trans
            (hPrice r hr (D.B j) (D.B_nonneg j) hB (hStage j))))
      change P (E.bounded f v) = 0 at hZero
      change P (D.near j ((stageFockHamiltonian c (S.fock c.hbar) ha (D.B j) + tensor j)
        (D.near j (P (E.bounded f v))))) = 0
      simp only [hZero, map_zero]
    change (1 / 2 : ℂ) • (N (R (E.bounded (D.χwide j) v)) +
      M (R (E.bounded (fun e => D.χ j e * D.χ j e) v))) = 0
    have hNBounded : IsBoundedBorel (fun e => D.χ j e * D.χ j e) := bbMul hχ hχ
    rw [hP hχwide, hP hNBounded, map_zero, map_zero, zero_add, smul_zero]
  · have hBelow : c.mass*r < c.mass*(D.B j/4) :=
      mul_lt_mul_of_pos_left (by linarith) (Real.sqrt_pos.2 (div_pos c.quantum c.gravity))
    exact windowHamiltonian_below S W D ha tensor j hBelow (hv.boundedEnergy S hF)

/-- Finite bounded sum on one original slab or its full boundary. -/
def windowsHamiltonian (S : Sectors x.H) (W : Canonical.RadialDelay.Windows)
    (D : OuterWindows (c := c) x.H) {a : ℝ} (ha : 0 < a) (tensor : ℕ → Op x.H)
    (rows : Finset ℕ) : Op x.H := ∑ j ∈ rows, windowHamiltonian S W D ha tensor j

/-- On each bounded input energy range, sufficiently late windows have
zero applied column. The finite sum therefore reads the entire row sum
before any left compression. -/
theorem windowsHamiltonian_hasSum (S : Sectors x.H) (W : Canonical.RadialDelay.Windows)
    (D : OuterWindows (c := c) x.H) {a : ℝ} (ha : 0 < a) (tensor : ℕ → Op x.H)
    (hB : Tendsto D.B atTop atTop) (d : ℝ) :
    ∃ rows : Finset ℕ, ∀ v : x.H.E, x.F.energy.P (Iic d) v = v →
      HasSum (fun j => windowHamiltonian S W D ha tensor j v)
        (windowsHamiltonian S W D ha tensor rows v) := by
  have hMass : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
  obtain ⟨n, hn⟩ := eventually_atTop.1 (tendsto_atTop.1 hB (4 * (d+1) / c.mass))
  refine ⟨Finset.range n, fun v hv => ?_⟩
  simp only [windowsHamiltonian, _root_.sum_apply]
  apply hasSum_sum_of_ne_finset_zero
  intro j hj
  have hLate := (div_le_iff₀ hMass).mp (hn j (Nat.le_of_not_gt (fun h => hj (Finset.mem_range.mpr h))))
  exact windowHamiltonian_below S W D ha tensor j (by linarith) hv

private theorem windowsHamiltonian_selfAdjoint (S : Sectors x.H) (W : Canonical.RadialDelay.Windows)
    (D : OuterWindows (c := c) x.H) {a : ℝ} (ha : 0 < a) (tensor : ℕ → Op x.H)
    (hTensor : ∀ j, IsSelfAdjoint (tensor j)) (rows : Finset ℕ) :
    IsSelfAdjoint (windowsHamiltonian S W D ha tensor rows) := by
  simp only [IsSelfAdjoint, windowsHamiltonian, star_sum,
    (windowHamiltonian_selfAdjoint S W D ha tensor hTensor _).star_eq]

private theorem windowsHamiltonian_soft (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (W : Canonical.RadialDelay.Windows) (D : OuterWindows (c := c) x.H) {a : ℝ} (ha : 0 < a)
    (tensor : ℕ → Op x.H) {A : ℝ}
    (hPrice : ∀ r ≥ A, ∀ B : ℝ, 0 ≤ B → B ≤ 4*r → 1 ≤ W.stage B →
      r * (r^4)⁻¹ ≤ (W.stage B : ℝ)^(-(3 / 4) : ℝ))
    (hStart : ∀ j, 4 * A < D.B j) (hStage : ∀ j, 1 ≤ W.stage (D.B j))
    {r : ℝ} {v : x.H.E} (hv : OccupiedSoftColumn c S r v) (rows : Finset ℕ) :
    windowsHamiltonian S W D ha tensor rows v = 0 := by
  simp only [windowsHamiltonian, _root_.sum_apply]
  exact Finset.sum_eq_zero fun j _ => windowHamiltonian_soft S hF W D ha tensor
    hPrice hStart hStage hv j

/-- The signed boundary difference on the original boundary projection. -/
def windowBoundaryDifference (E : Spectrum x.H) (b t : ℝ) (K : ℕ → Op x.H)
    (j : ℕ) (v : x.H.E) : x.H.E :=
  let P := E.P (rareReturn_outerDyadicBoundaryWindow b j)
  let A := P * K j * P
  let Ad := conversionBoundaryDiagonal (x := x) E b j (K j)
  exp ((-t) • (Complex.I • Ad)) (exp (t • (Complex.I • A)) (P v)) - P v

/-- A single corrected conversion group value, with its original finite
slab generator and signed boundary readbacks, fixes every ultrasoft
column. The physical conversion uses the time `-1 / c.hbar` in this
positive-sign convention for Stone groups. -/
theorem windowsConversion_construct (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (W : Canonical.RadialDelay.Windows) (D : OuterWindows (c := c) x.H) {a : ℝ} (ha : 0 < a)
    (tensor : ℕ → Op x.H) (hTensor : ∀ j, IsSelfAdjoint (tensor j)) {A b : ℝ} (hb : 0 < b)
    (hPrice : ∀ r ≥ A, ∀ B : ℝ, 0 ≤ B → B ≤ 4*r → 1 ≤ W.stage B →
      r * (r^4)⁻¹ ≤ (W.stage B : ℝ)^(-(3 / 4) : ℝ))
    (hStart : ∀ j, 4 * A < D.B j) (hStage : ∀ j, 1 ≤ W.stage (D.B j))
    (slabRows boundaryRows : ℕ → Finset ℕ) (t : ℝ) :
    let E := x.F.energy
    let I := rareReturn_outerDyadicSlab b
    let K j := windowsHamiltonian S W D ha tensor (slabRows j)
    let L j := windowsHamiltonian S W D ha tensor (boundaryRows j)
    ∃ (G : Spectrum x.H) (U : ℝ → Unitary x.H x.H) (C : Unitary x.H x.H),
      Stone G U ∧
      (∀ j v, E.P (I j) v = v →
        Graph G.operator v ((E.P (I j) * K j * E.P (I j)) v)) ∧
      (∀ v, HasSum (fun j => windowBoundaryDifference (x := x) E b t L j v) (C v - v)) ∧
      ∀ {r : ℝ} {v : x.H.E}, OccupiedSoftColumn c S r v →
        (C.trans (U t)) v = v ∧ (C.trans (U t)).symm v = v := by
  intro E I K L
  obtain ⟨hI, hDisjoint, hCover, _⟩ := rareReturn_outerDyadicSlab_laws hb
  have hK (j : ℕ) : IsSelfAdjoint (K j) :=
    windowsHamiltonian_selfAdjoint S W D ha tensor hTensor (slabRows j)
  have hL (j : ℕ) : IsSelfAdjoint (L j) :=
    windowsHamiltonian_selfAdjoint S W D ha tensor hTensor (boundaryRows j)
  have hBoundary (r : ℝ) (j : ℕ) (v : x.H.E) (hv : OccupiedSoftColumn c S r v) :
      E.P (rareReturn_outerDyadicBoundaryWindow b j) (L j v) = 0 := by
    have hZero : L j v = 0 := windowsHamiltonian_soft S hF W D ha tensor
      hPrice hStart hStage hv (boundaryRows j)
    rw [hZero, map_zero]
  obtain ⟨G, U, hStone, _, _, hRead⟩ :=
    rareReturn_outer_slab_stone E I hI hDisjoint hCover K hK
  obtain ⟨C, hC, _⟩ := rareReturn_conversion_soft_boundary_construct S hF (a := 1) hb L hL
    (fun j v hv _ => hBoundary 1 j v hv) t
  refine ⟨G, U, C, hStone, hRead, hC, ?_⟩
  intro r v hv
  have hUFix := occupied_soft_spectral_sum_fixes (U t) I hI hDisjoint v fun j => by
    let w := E.P (I j) v
    have hw : OccupiedSoftColumn c S r w := hv.energyProjection S hF (hI j)
    have hProj : E.P (I j) w = w :=
      outer_projection_of_subset E (hI j) (hI j) Subset.rfl v
    have hZero : K j w = 0 := windowsHamiltonian_soft S hF W D ha tensor
      hPrice hStart hStage hw (slabRows j)
    have hCol : (E.P (I j) * K j * E.P (I j)) w = 0 := by
      change E.P (I j) (K j (E.P (I j) w)) = 0
      rw [hProj, hZero, map_zero]
    have hGraph : Graph G.operator w 0 := hCol ▸ hRead j w hProj
    exact (rareReturn_outer_stone_fixes_kernel hStone hGraph t).1
  change (⋃ j, I j) = univ at hCover
  rw [hCover, x.F.energy.unit, one_apply_eq_self] at hUFix
  obtain ⟨C', hC', hC'Fix⟩ := rareReturn_conversion_soft_boundary_construct S hF (a := r) hb L hL
    (fun j w hw _ => hBoundary r j w hw) t
  have hDifference : C v - v = C' v - v := (hC v).unique (hC' v)
  have hSame : C v = C' v := sub_left_injective hDifference
  have hCFix : C v = v := hSame.trans (hC'Fix v hv).1
  have hFix : (C.trans (U t)) v = v := (congrArg (U t) hCFix).trans hUFix
  exact ⟨hFix, (C.trans (U t)).symm_apply_eq.mpr hFix.symm⟩

/-- Supply the registered ultrasoft fixed law from the physical occupied
sandwiches, the fixed conversion factor and the two colour factors in
the installed order. -/
theorem registeredOuter_fixes (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {P : Op x.H} (hP : Body.project P)
    (hCarrier : ∀ u n, ∀ᵐ k ∂volume, S.wave n (P u) k ≠ 0 →
      5 ≤ n ∧ (n : ℝ) ≤ (Body.energy c k)^3)
    (U₀ Ug Sa Ss R Uo : Unitary x.H x.H)
    (hSa : ∀ u, Sa u - u = P (Sa (P u) - P u))
    (hSs : ∀ u, Ss u - u = P (Ss (P u) - P u))
    (h₀ : ∀ {r : ℝ} {v : x.H.E}, 1 ≤ r → OccupiedSoftColumn c S r v → U₀ v = v)
    (hg : ∀ {r : ℝ} {v : x.H.E}, 1 ≤ r → OccupiedSoftColumn c S r v → Ug v = v)
    (hR : ∀ {r : ℝ} {v : x.H.E}, 1 ≤ r → OccupiedSoftColumn c S r v → R v = v)
    (hOrder : Uo = ((U₀.symm.trans Ug).trans (Sa.trans Ss).symm).trans R.symm) :
    ∀ {r : ℝ}, 1 ≤ r → ∀ v : x.H.E, OccupiedSoftColumn c S r v →
      Uo v = v ∧ Uo.symm v = v := by
  intro r hr v hv
  have hPair := (rareReturn_three_outer_remainders_soft_fixes S hF hr hP hCarrier Sa Ss R
    hSa hSs hv (hR hr hv)).1
  have hFix : Uo v = v := by
    rw [hOrder]
    change ((Sa.trans Ss).symm.trans R.symm) (Ug (U₀.symm v)) = v
    rw [U₀.symm_apply_eq.mpr (h₀ hr hv).symm, hg hr hv, hPair]
  exact ⟨hFix, Uo.symm_apply_eq.mpr hFix.symm⟩

end QG.Scalar.Fields.ScalarConversion
