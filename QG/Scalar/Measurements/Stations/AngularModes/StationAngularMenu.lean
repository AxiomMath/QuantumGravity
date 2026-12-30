import QG.Scalar.Measurements.Stations.AngularModes.StationAngularFive
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularJointRate

/-! One angular menu for the entire station array. All columns, all
band normalizations and all fixed-order moment estimates are simultaneous. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Canonical.StationRows
open scoped Matrix.Norms.L2Operator

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 950000

/-- The chosen real correction and original reciprocal lattice are kept
for the launch, the degree localization and the azimuthal projections. -/
structure StationAngularMenu {O : Fin 5 → Disk} {p : ℕ}
    (T : ∀ d, StationAngularCutoff (O d) p) (l A u D K : ℝ)
    (W : ℕ → ℝ) (ε : ℝ) {N : ℕ} (k : Scale N) where
  grid : StationAngularLattice k p l A u D
  menu : StationOddMenu k O
  mix : Fin 5 → Matrix (Fin k.cols × Fin k.s) (Fin k.cols × Fin k.s) ℝ
  test : ∀ d, menu.test d = stationAngularMix (fun i => (T d).raw N (grid.m i)) (mix d)
  norm : ∀ d, ‖mix d‖ ≤ K
  outside : ∀ d i j, i.2 ≠ j.2 → |mix d i j| ≤ ε
  moments : ∀ (P : Layout k) (a : P.Ports → Bool → ℝ) (r : ℕ),
    (∑' m, (angular m)^r * menu.modeMass P a m) ≤ W r*(N:ℝ)^(2*r) * ∑ i, ∑ s, (a i s)^2

/-- Fix the five windows before the aperture. The density, normalization
constant, moment constants and rapid error precede the scale and level. -/
theorem stationAngularMenu {O : Fin 5 → Disk} {p : ℕ}
    (hO : Pairwise fun i j => Disjoint (O i).region (O j).region)
    (T : ∀ d, StationAngularCutoff (O d) p)
    {l A u D : ℝ} (hl : 0 < l) (hA : 0 < A) (hu : 0 < u) (hD : 0 < D) :
    ∃ δ > (0:ℝ), ∃ K > (0:ℝ), ∃ W : ℕ → ℝ, (∀ r, 0 ≤ W r) ∧
      ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ rapid atTop (fun n : ℕ => (n:ℝ)) ε ∧
      ∀ᶠ N : ℕ in atTop, ∀ k : Scale N, (k.cols:ℝ)*k.s ≤ δ*(N:ℝ)^2 →
        Nonempty (StationAngularMenu T l A u D K W (ε N) k) := by
  have hp := (T 0).pos
  obtain ⟨δ,hδ,hGrid⟩ := stationAngularLattice hp hl hA hu hD
  obtain ⟨X,hX,Z,hZ,hJets⟩ := stationAngularFive T l A u D
  let Y := 2*Real.pi^2/((p:ℝ)*p)*u^2
  let B := (Real.sqrt (Y^2/(4*X)))⁻¹
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨ε,hε,hRapid,hErr⟩ := stationAngularJointRate T l A u hD hδ hB.le
  obtain ⟨W,hW,hMoment⟩ := stationAngularFive_moments T l A u D hO (2*B)
  refine ⟨δ,hδ,2*B,by positivity,W,hW,ε,hε,hRapid,?_⟩
  have hLarge : Tendsto (fun n : ℕ => (n:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hGrid,hErr,hLarge.eventually_ge_atTop (2/(Y/(2*X)))] with N hg he hscale
  intro k hc
  obtain ⟨G⟩ := hg k hc
  obtain ⟨ζ,hζ,hGram,hSmall,hCost⟩ := he G hc
  have ht : 2 ≤ Y/(2*X)*(N:ℝ)^2 := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < Y/(2*X))).mp hscale
  let g (d : Fin 5) (i : Fin k.cols × Fin k.s) := (T d).raw N (G.m i)
  have hRaw (d i) := (T d).raw_supported N (G.m i)
  obtain ⟨M,R,hR,_⟩ := stationOddMenu_of_differential hO g hRaw G.scale hX hY hZ
    ht (hJets G) hζ hGram hSmall
  have hMix (d) := (hR d).1
  have hBound (d) := (hR d).2.1
  exact ⟨⟨G,M,R,hMix,hBound,fun d i j hij =>
    ((hR d).2.2 ζ hζ (hGram d) i j hij).trans hCost,hMoment G M R hMix hBound⟩⟩

end QG.Scalar.Measurements.Stations
