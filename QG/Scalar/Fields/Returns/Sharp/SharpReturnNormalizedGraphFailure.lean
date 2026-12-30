import QG.Scalar.Fields.Returns.Sharp.SharpReturnClosingGraphFailure
import QG.Scalar.Fields.Returns.Sharp.SharpReturnFirstLowPrice
import QG.Scalar.Fields.Returns.Sharp.SharpReturnPrincipalOrders
import QG.Scalar.Fields.Returns.Sharp.SharpReturnSoftLabel
import QG.Scalar.Fields.Returns.Sharp.SharpClosingContinuity

/-! With the near-order placement and fixed-scale physical graph
comparisons, the normalized no-hard rows furnish one duration and one
incident vector for all the dilations of either strength. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Boson Recognition QG.Spectral QG.Canonical.BindingRanges

variable {c : Constants} {x : Realized c} {f : Factors x}
  {w : Field x} {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
  {T : QG.Canonical.BH.IdleLaw.Table B}
  {D : QG.Canonical.BH.IdleLaw.Placement M T} {L : QG.Canonical.BH.IdleLaw.Chart D}

/-- The physical outgoing test at fixed dilation uses the free graph
only after undilating the actual physical bra. -/
def SharpOutgoingComparison (x : Realized c) : Prop :=
  ∀ n p, 0 ≤ p → ∀ ε > (0 : ℝ), ∃ C ≥ (0 : ℝ),
    ∀ u z, Graph (x.F.energy.power (p+ε)) u z →
      x.D.energy.graphBound p (x.F.scaling (sharpScale n) u) (C*‖z‖)

/-- The normalized incident compressed bins have their physical incoming
graph price at a fixed dilation. It suffices to establish this on the
specific section waveforms with the no-hard support below. -/
def SharpIncidentComparison (M : Body.Assignment f p) : Prop :=
  ∀ (v : ℕ → x.H.E) (d : ℝ), 0 < d →
    (∀ᶠ i : ℕ in atTop, let a : ℝ := (i:ℝ)^4
      ‖v i‖ = 1 ∧ M.fixed (v i) = v i ∧
        M.compressed.P (Icc (a-a^(-2 : ℝ)) (a+a^(-2 : ℝ))) (v i) = v i) →
    (∀ᶠ i : ℕ in atTop, let a : ℝ := (i:ℝ)^4
      ∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n (v i) k σ ≠ 0 →
        n = i^8+i^8+3 ∧ (∀ j, frequency c (k j) ≤ 2*a^(-1/4 : ℝ)) ∧
          d*a^(5/3 : ℝ) ≤ (freeTotal c.hbar k).1) →
    ∀ n p, 0 ≤ p → ∀ ε > (0 : ℝ), ∃ C : ℝ,
      ∀ᶠ i : ℕ in atTop, x.F.energy.graphBound p
        ((x.F.scaling (sharpScale n)).symm (x.J (v i))) (C*((i:ℝ)^4)^(p+ε))

/-- Assemble the actual spectral projection and second-kick pairing at
each compact interval. The countable intersection chooses one positive
duration and one incident vector for every dilation. -/
theorem sharpReturn_normalized_fixedDuration (hAssigned : Assigned x f) (A : Binding M)
    (E : QG.Canonical.BH.IdleLaw.Link D L) (S : Sectors x.H) (shear : Shear c) (basis : WhiteBasis)
    (hx : x.θ.boundary = shear.boundary S basis)
    {fraction : ℝ} (hfrac : 0 < fraction) (hLate : LateClockSourceSupport B.clock fraction)
    (hPrincipal : SmallGraphLoss x.F.energy
      ((f.radial.symm.trans f.regular.symm).trans f.placement.symm))
    (hIncident : SharpIncidentComparison M)
    (hTrue : x.D.energy.nonnegative) (large : Bool)
    (hOutgoing : large = false → SharpOutgoingComparison x)
    {order j : ℝ} (hOrder : 0 ≤ order) (hMargin : order < 5*j/3)
    {s : Set ℝ} (hs : IsOpen s) (hne : s.Nonempty) (hpos : s ⊆ Ioi 0) :
    ∃ z : Label, ∃ hAnn : Annular (amplitude c.hbar z), ∃ (t : s) (v : x.H.E),
      0 < (t : ℝ) ∧ v ∈ (x.F.energy.power order).domain ∧
        ∀ n, sharpPhysicalExit w z hAnn large n t v ∉ ((sharpOutputEnergy x large).power j).domain := by
  obtain ⟨ε,hε,hjε,h1ε,hSlack,hFirstSlack,_,C₁,hC₁,hFirstCompare⟩ :=
    sharpReturn_principalInverse_with_slack hOrder hMargin hPrincipal
  let r := j-ε
  let q := r+ε/2
  have hr : 0 ≤ r := hjε
  have hq : 0 ≤ q := add_nonneg hr (half_pos hε).le
  have hj : 0 ≤ j := by dsimp [r] at hr; linarith
  obtain ⟨C₂,hC₂,hCompare⟩ := hPrincipal r hr (ε/2) (half_pos hε)
  simp only [LinearIsometryEquiv.trans_apply] at hCompare
  obtain ⟨e,he,d,hd,v,hRows,hBounds,hClosed⟩ := sharpReturn_normalized_closing_inversePrice
    hAssigned A E shear S basis hx hfrac hLate hq hr hC₂ hCompare
  have hLength : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  obtain ⟨label,hZero,hAnn,hNonzero,hTensor,hSoft⟩ := sharpReturn_exists_softTensorLabel c
    (e := min e (1/c.length)) (lt_min he (by positivity))
  let z : Label := ((label,0),0)
  let F₀ := x.F.energy
  let F₁ := sharpOutputEnergy x large
  have hF₀ : F₀.nonnegative := (freeOrbit x.F c.quantum).positive
  have hF₁ : F₁.nonnegative := by
    cases large
    · exact hF₀
    · exact hTrue
  refine ⟨z,hAnn,?_⟩
  apply returnSharp_fixedDuration F₀ hF₀ hOrder (fun _ : ℕ => F₁) (fun _ => j)
    hs hne hpos (fun n t => sharpPhysicalExit w z hAnn large n t)
    (fun n v => (sharpPhysicalExit_continuous w z hAnn large n v).comp continuous_subtype_val)
  intro n N
  apply sharpReturn_dense_graphTests_of_intervals F₀ F₁ hs
    (sharpPhysicalExit w z hAnn large n) order j N
  intro l u hlu hSub
  have hI : Icc l u ⊆ Ioi (0:ℝ) := hSub.trans hpos
  have hScale : 1 ≤ sharpScale n := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hScalePos := zero_lt_one.trans_le hScale
  have hStrength : sharpStrength large n ≠ 0 := (Real.rpow_pos_of_pos hScalePos _).ne'
  obtain ⟨a₀,_,hV,K,μ,hμ,hTests,hExterior,hPrice⟩ := hClosed z hZero hAnn hNonzero
    (fun k hk => hSoft k ((min_le_left _ _).trans hk)) (annular_freeFlight_continuous hAnn)
    hScale hStrength isCompact_Icc ⟨l,le_rfl,hlu.le⟩ hI
  let g := (sharpScale n*sharpStrength large n) • dilate (sharpScale n) (amplitude c.hbar z)
  let β := Real.exp (-(normAmp g)^2/2)
  let ξ (i : ℕ) := x.J (S.displacement g (v i) - (β : ℂ) • v i)
  have hKick : ∀ᶠ i in atTop, w.W g (x.J (v i)) = (β : ℂ) • x.J (v i) + ξ i :=
    Eventually.of_forall fun i => by
      rw [sharpReturn_firstKick_eq_ordinary shear S basis hx w z hZero hScalePos]
      simp only [ξ,g,map_sub,map_smul]
      abel
  have hLow := sharpReturn_firstLow_of_normalizedRows hAssigned A E S shear basis hx hAnn hTensor
    (fun k hk => hSoft k ((min_le_right _ _).trans hk)) hScale (strength := sharpStrength large n)
    v hTrue h1ε hFirstSlack hC₁ hd hfrac hFirstCompare (hRows.mono fun _ hi => hi.1)
    (hBounds.mono fun _ h n => (h n).mono fun _ hk σ hn => (hk σ hn).2) hLate
  obtain ⟨C,hIn⟩ := hIncident v d hd hRows hBounds n order hOrder ε hε
  have hOutput : ∃ G ≥ (0 : ℝ), ∀ y z, Graph (F₁.power j) y z →
      x.D.energy.graphBound q (if large then y else x.F.scaling (sharpScale n) y) (G*‖z‖) := by
    cases large
    · obtain ⟨G,hG,hG'⟩ := hOutgoing rfl n q hq (ε/2) (half_pos hε)
      refine ⟨G,hG,fun y z hz => ?_⟩
      have hqj : q+ε/2 = j := by dsimp [q,r]; ring
      change Graph (x.F.energy.power j) y z at hz
      exact hG' y z (by simpa only [hqj] using hz)
    · refine ⟨1,zero_le_one,fun y z hz => ?_⟩
      have hqj : q ≤ j := by dsimp [q,r]; linarith
      simpa only [Bool.true_eq,ite_true,one_mul] using powerMono hTrue hqj hz
  obtain ⟨G,hG,hGCompare⟩ := hOutput
  exact sharpReturn_graphTest_of_pricedClosingRows S w z hAnn large n N hlu hScalePos hV K hμ
    hTests M v ξ (Real.exp_pos _) hRows hExterior hKick hLow hSlack hj
    (D := C₂*d^(-r)) (by positivity) hG hTrue hF₁ hGCompare hIn (by
      exact hPrice.mono fun i hi t ht => (hi t ht).2)

end QG.Scalar.Fields
