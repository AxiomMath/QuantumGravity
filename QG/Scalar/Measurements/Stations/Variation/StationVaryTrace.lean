import QG.Scalar.Measurements.Stations.Variation.StationVaryRadial
import QG.Scalar.Measurements.Stations.Variation.StationVaryCost
import QG.Scalar.Measurements.Stations.Pulses.StationPhysicalJets

/-! The variation of the joined trace, including the forcing charge. -/

noncomputable section

open Set Metric MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares
open QG.Canonical.Stations QG.Canonical.StationRows

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ C y : ℝ} {u : Param} {I : Band}
  {n d : ℕ} {Z : StationCellCore} {U : Set StationCellPoint} {F₀ : StationCellBasis n}

/-- At the two parameters the affine cells and the angular coefficients
are identical. The conformal supports need only be disjoint within each
list. The second term pays for changing the potential in the interior. -/
theorem SeedBox.vary_traces (B : SeedBox e hχ b τ u) (hτ : 0 < τ)
    (V : ∀ θ ∈ closedBall u B.r, Canonical.Null.Inverse Barriers.modes (B.D θ) true C)
    (hI : StationCellPatch b y B.r I)
    (T : StationCellChoice (stationCellMatrix d Z.wave F₀) U c.G b u y B.r)
    (hZ : Z.Analytic U) {w H : ℝ} (hw : 0 < w) (hH : 0 ≤ H)
    (A : Fin (d+1) → ℕ → ℝ) (K : ℝ) :
    let P := B.prior hτ V I hI.top
    let f := fun (θ : P.box) cell s => T.placed F₀ s (stationCellCoord b θ.val cell)
    ∃ L > (0:ℝ), ∀ {N : ℕ}, 0 < N → ∀ {k : Scale N} {m E : ℝ}
      (M : StationOddMenu k P.disks) (S : StationPhysicalArray P f m w E M)
      (z : S.slots.layout.Ports → Bool → ℝ),
      let mass := M.modeMass S.slots.layout z
      let jets := fun (θ : P.box) => StationTraceJets I (Z.conformal c.G b θ.val) Z
        (stationCellParam c.G b (θ.val,0,0)) d N H A mass
        (∑ i, ∑ s, z i s • S.slots.rowSample θ i s)
      ∀ (θ φ : P.box) {F G : ℕ → Profile}, jets θ F → jets φ G → ∀ j : ModeIndex,
        let D := ‖θ.val - φ.val‖
        stationCellTraceEnergy (F 0 - G 0) j +
          (1+(j.degree:ℝ))^2 * (K*D)^2 * stationCellTraceEnergy (G 0) j ≤
          L*(N:ℝ)^3*D^2*(1+(j.degree:ℝ)/N)^4*mass j := by
  intro P f
  obtain ⟨R,hR,hRadial⟩ := T.radial_vary hZ hI c.gravity B.positive.2.1 hw
  obtain ⟨L,hL,hCost⟩ :=
    stationVary_cost (A₀ := A 0 0) (A₁ := A 0 1) (K := K) hR.le hH
  refine ⟨L,hL,?_⟩
  intro N hN k m E M S z mass jets θ φ F G hF hG j D
  have hRead (ψ : P.box) (Y : ℕ → Profile) (h : jets ψ Y) (s) (hs : s ∈ Icc I.A I.B) :
      Y 0 j (Z.conformal c.G b ψ.val s) =
        T.radial F₀ ψ.val S.cell (M.radialCoeff S.slots.layout z j) s := by
    rw [show Y 0 j (Z.conformal c.G b ψ.val s) = _ from (h.face j).trace s hs, S.raw ψ]
    exact congrFun (M.placed_components S.slots.layout z T F₀ ψ.val S.cell j) s
  obtain ⟨hi,h₀,hi',h₁⟩ := hRadial hN θ.val θ.property φ.val φ.property S.cell S.inside
    S.midpoint S.ordered S.width (M.radialCoeff S.slots.layout z j) (F 0 j) (G 0 j)
    ((hF.face j).regular 0 (Nat.zero_le _)).2 ((hG.face j).regular 0 (Nat.zero_le _)).2
    (hRead θ F hF) (hRead φ G hG)
  have g₀ := hG.integral j 0 0
  have g₁ := hG.integral j 0 1
  simp only [Fin.val_zero,zero_add,mul_zero,pow_zero,mul_one,pow_one,iteratedDeriv_zero,
    iteratedDeriv_one] at g₀ g₁
  exact hCost (Nat.one_le_cast.mpr hN) (M.modeMass_nonneg S.slots.layout z j)
    (F 0 - G 0) (G 0) j hi h₀ hi' h₁ g₀.1 g₀.2 g₁.1 g₁.2

end QG.Scalar.Measurements.Stations
