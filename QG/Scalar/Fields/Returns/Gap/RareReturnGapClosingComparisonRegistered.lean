import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonRate
import QG.Scalar.Fields.Returns.Sharp.SharpReturnFixedScaleGraphs

/-! The signed comparator available from the actual assigned map's laboratory graph bounds. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

variable {c : Constants} {x : Realized c}

private theorem closing_energy_column {H : Hilbert} {E : Spectrum H} (hE : E.nonnegative)
    {p : ℝ} (hp : 0 ≤ p) {v z : H.E} (hz : Graph (E.power (p+1)) v z) :
    ∃ y, Graph E.operator v y ∧ E.graphBound p y (2*‖z‖) := by
  obtain ⟨u, hu, _⟩ := powerMono hE (by linarith : (1 : ℝ) ≤ p+1) hz
  obtain ⟨w, hw, hn⟩ := powerMono hE (by linarith : p ≤ p+1) hz
  have hU : Graph (E.power p) u z := (powerProduct hE hu p z).mpr
    (by simpa only [add_comm (1 : ℝ)] using hz)
  refine ⟨u-v, (powerOne E _ _).mp (by rwa [sub_add_cancel]), z-w,
    graphMem.mpr ((E.power p).graph.sub_mem (graphMem.mp hU) (graphMem.mp hw)), ?_⟩
  exact (norm_sub_le _ _).trans (by linarith)

private theorem closing_apply_graphControl {H : Hilbert} {E : Spectrum H} {U : Unitary H H}
    {p q C : ℝ}
    (hU : ∀ v : (E.power q).domain, E.graphBound p (U v) (C * ‖E.power q v‖))
    {v z : H.E} (hv : Graph (E.power q) v z) : E.graphBound p (U v) (C * ‖z‖) := by
  obtain ⟨y, hy, hn⟩ := hU ⟨v, hv.choose⟩
  rw [graphValue hv _] at hn
  exact ⟨y, hy, hn⟩

/-- Assignment alone supplies graph membership and a uniform signed-orbit
bound for the exact commutator. It applies in particular with the input
equal to the first kicked state minus vacuum and its exact first jet.
The explicit dilation cost is the one from the laboratory graph. -/
theorem rareReturn_closing_registered_clockBound {f : Factors x} (hAssigned : Assigned x f)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) {p : ℝ} (hp : 0 ≤ p) :
    ∃ n C : ℝ, 0 ≤ n ∧ 0 < C ∧
      ∀ {L : ℝ}, 0 < L → ∀ T : ℝ, ∀ {v z : x.H.E},
        Graph (x.F.energy.power n) v z →
        RareReturnClosingClockBound x L T p ((max 1 L)^p * (C * ‖z‖)) v := by
  let E := x.F.energy
  let U := x.J.trans x.energyMap
  have hE : E.nonnegative := (freeOrbit x.F c.quantum).positive
  obtain ⟨q, C₁, hq, hC₁, hU₁⟩ := hAssigned.2.2.2.1 p hp
  obtain ⟨r, C₂, _, hC₂, hU₂⟩ := hAssigned.2.2.2.1 (p+1) (by positivity)
  let n := max (q+1) r
  let C := 2*(C₁+C₂)
  refine ⟨n, C, (by dsimp [n]; positivity), (by dsimp [C]; positivity), ?_⟩
  intro L hL T v z hz
  dsimp only [RareReturnClosingClockBound]
  obtain ⟨zq, hzq, hnq⟩ := powerMono hE (le_max_left (q+1) r) hz
  obtain ⟨v', hv', y, hy, hyN⟩ := closing_energy_column hE hq hzq
  have hr : r ≤ n := le_max_right (q+1) r
  obtain ⟨zr, hzr, hnr⟩ := powerMono hE hr hz
  refine ⟨v', hv', fun s _ => ?_⟩
  let t := L*T*s
  let W := x.F.free t
  have hNorm (u : x.H.E) : ‖W u‖ = ‖u‖ := by
    change ‖x.F.free t u‖ = ‖u‖
    rw [← translations_time x.F, LinearIsometryEquiv.norm_map]
  have hyv : Graph (E.power q) (W v') (W y) := boundedPreserves (powerMeas q) (forwardBB c.hbar t) hy
  have hzv : Graph (E.power r) (W v) (W zr) := boundedPreserves (powerMeas r) (forwardBB c.hbar t) hzr
  obtain ⟨a, ha, haN⟩ := closing_apply_graphControl hU₂ hzv
  obtain ⟨a', hA, wa, hwA, hwAN⟩ := closing_energy_column hE hp ha
  obtain ⟨wb, hwB, hwBN⟩ := closing_apply_graphControl hU₁ hyv
  have hw : Graph (E.power p) (a' - U (W v')) (wa-wb) :=
    graphMem.mpr ((E.power p).graph.sub_mem (graphMem.mp hwA) (graphMem.mp hwB))
  have hwN : ‖wa-wb‖ ≤ C * ‖z‖ := by
    rw [hNorm] at haN hwBN
    calc
      _ ≤ ‖wa‖ + ‖wb‖ := norm_sub_le _ _
      _ ≤ (2 * (C₂ * ‖zr‖)) + (C₁ * (2 * ‖zq‖)) := add_le_add
        (hwAN.trans (mul_le_mul_of_nonneg_left haN (by norm_num)))
        (hwBN.trans (mul_le_mul_of_nonneg_left hyN hC₁.le))
      _ ≤ (2 * (C₂ * ‖z‖)) + (C₁ * (2 * ‖z‖)) := by gcongr
      _ = _ := by dsimp only [C]; ring
  refine ⟨a', hA, ?_⟩
  change x.F.energy.graphBound p ((x.F.scaling L).symm (a' - U (W v')))
    ((max 1 L)^p * (C * ‖z‖))
  change Graph (x.F.energy.power p) _ _ at hw
  rw [hF] at hw ⊢
  obtain ⟨b, hb, hbN⟩ := sharpReturn_inverseScaling_power c S hL hp hw
  exact ⟨b, hb, hbN.trans (mul_le_mul_of_nonneg_left hwN (by positivity))⟩

/-- Signed wait comparison on the actual reached first kick after
subtracting both vacuum and its exact Stone column at zero strength.
The only required input for graph membership is a laboratory power
bound on this very remainder. -/
theorem rareReturn_closing_registered_jet_wait {f : Factors x} (hAssigned : Assigned x f)
    (w : Field x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) {p : ℝ} (hp : 0 ≤ p) :
    ∃ n C : ℝ, 0 ≤ n ∧ 0 < C ∧
      ∀ (z : Label) (_hz : Annular (amplitude c.hbar z)) (T : ℝ) {L : ℝ}, 0 < L →
        let t := L*T
        let g := L • dilate L (amplitude c.hbar z)
        let U := x.J.trans x.energyMap
        let D := (x.F.scaling L).symm
        let W₁ (β : ℝ) := A.W S B ((β : ℂ) • g)
        ∃ u, HasDerivAt (fun β => W₁ β S.vac) u 0 ∧
          ∀ b : ℝ, ∀ {y : x.H.E},
            let R := W₁ b S.vac - S.vac - (b : ℂ) • u
            Graph (x.F.energy.power n) R y →
            x.F.energy.graphBound p (D (x.F.free t (U R) - U (x.F.free t R)))
              (|t| / c.hbar * ((max 1 L)^p * (C * ‖y‖))) := by
  have hF : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  obtain ⟨n, C, hn, hC, hClock⟩ := rareReturn_closing_registered_clockBound hAssigned S hF hp
  refine ⟨n, C, hn, hC, ?_⟩
  intro z hz T L hL t g U D W₁
  obtain ⟨u, _, hu, _, _, _, _⟩ :=
    rareReturn_closing_compensated_wait_identity hAssigned w A S B hx z hz T hL
  refine ⟨u, hu, ?_⟩
  intro b y R hR
  obtain ⟨y', hy', hOrbit⟩ := hClock hL T hR
  exact rareReturn_closing_wait_graph S hF hL T p hy' (by positivity) hOrbit

/-- Carry a comoving graph through the actual installed identification.
Assignment determines a finite incident order. The output has the
explicit loss incurred by using only the laboratory graph of that map. -/
theorem rareReturn_closing_registered_scaled_map {f : Factors x} (hAssigned : Assigned x f)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) {p : ℝ} (hp : 0 ≤ p) :
    ∃ (m : ℕ) (K : ℝ), 0 < K ∧
      ∀ {L : ℝ}, 1 ≤ L → ∀ {v z : x.H.E},
        let D := (x.F.scaling L).symm
        Graph (x.F.energy.power m) (D v) z →
          x.F.energy.graphBound p (D (x.energyMap (x.J v))) ((max 1 L)^p * (K * ‖z‖)) := by
  obtain ⟨q, K, _, hK, hU⟩ := hAssigned.2.2.2.1 p hp
  obtain ⟨m, hqm⟩ := exists_nat_ge q
  refine ⟨m, K, hK, ?_⟩
  intro L hL v z D hz
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  change Graph (x.F.energy.power m) ((x.F.scaling L).symm v) z at hz
  rw [hF] at hz
  obtain ⟨u, hu, huN⟩ := sharpReturn_scaling_power c S hL₀ (Nat.cast_nonneg m) hz
  have hu' : Graph ((S.fock c.hbar).energy.power m) v u := by
    change Graph ((S.fock c.hbar).energy.power m) ((S.scaling L) ((S.scaling L).symm v)) u at hu
    rwa [LinearIsometryEquiv.apply_symm_apply] at hu
  have hu'N : ‖u‖ ≤ ‖z‖ := by
    simpa only [max_eq_left (inv_le_one_of_one_le₀ hL), Real.one_rpow, one_mul] using huN
  rw [← hF] at hu'
  obtain ⟨w, hw, hwN⟩ := powerMono (freeOrbit x.F c.quantum).positive hqm hu'
  obtain ⟨y, hy, hyN⟩ := closing_apply_graphControl hU hw
  change Graph (x.F.energy.power p) (x.energyMap (x.J v)) y at hy
  change x.F.energy.graphBound p ((x.F.scaling L).symm (x.energyMap (x.J v))) _
  rw [hF] at hy ⊢
  obtain ⟨y', hy', hy'N⟩ := sharpReturn_inverseScaling_power c S hL₀ hp hy
  exact ⟨y', hy', hy'N.trans (mul_le_mul_of_nonneg_left
    (hyN.trans (mul_le_mul_of_nonneg_left (hwN.trans hu'N) hK.le)) (by positivity))⟩

end QG.Scalar.Fields
