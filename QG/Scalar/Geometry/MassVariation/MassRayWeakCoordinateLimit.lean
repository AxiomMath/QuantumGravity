import QG.Scalar.Geometry.MassVariation.MassRayWeakResidualCoordinates

/-! Complete convergent physical ADM coordinates in the three norms
of the order-zero residual. -/

noncomputable section
open Filter MeasureTheory
open scoped BoundedContinuousFunction ENNReal Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Canonical

set_option synthInstance.maxSize 2048

private local instance weakCoordinateLimitThree : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

private def admBoundedValues (f : Space3 → ValueCoordinates) (hf : Continuous f)
    (R : ℝ) (hR : ∀ x, ‖f x‖ ≤ R) : Space3 →ᵇ ValueCoordinates :=
  BoundedContinuousFunction.mkOfBound ⟨f,hf⟩ (R+R) (fun x y =>
    (dist_le_norm_add_norm _ _).trans (add_le_add (hR x) (hR y)))

private theorem tendsto_Lp_of_physical_difference {ι : Type*} {l : Filter ι}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (D : ι → Function3) (D₀ : Function3) (h₀ : MemLp D₀ p volume)
    (F : ι → SpatialLp p)
    (hF : ∀ᶠ s in l, ∃ hd : MemLp (D s) p volume, F s = hd.toLp (D s))
    (hlim : Tendsto (fun s => lpNorm (D s - D₀) p volume) l (𝓝 0)) :
    Tendsto F l (𝓝 (h₀.toLp D₀)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply hlim.congr'
  filter_upwards [hF] with s hs
  obtain ⟨hD,he⟩ := hs
  rw [he, dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp]
  rfl

/-- Uniform convergence of the exact values and strong convergence of
the rates in physical (L^2) and (L^3) give a limit in the completed
coordinate space of the weak stationarity map. -/
theorem exists_weakADMCoordinates_tendsto {ι : Type*} {l : Filter ι}
    (c : Constants) (y : ι → Amp) (a : ι → Aux) (y₀ : Amp) (a₀ : Aux) :
    let V (s : ι) (x : Space3) := (baseDensityValues c (y s) (a s) x).coords
    let V₀ (x : Space3) := (baseDensityValues c y₀ a₀ x).coords
    let D (s : ι) (i : RateIndex) (x : Space3) := (baseDensityRates c (y s) (a s) x).entry i
    let D₀ (i : RateIndex) (x : Space3) := (baseDensityRates c y₀ a₀ x).entry i
    Continuous V₀ → (∃ M, ∀ x, ‖V₀ x‖ ≤ M) →
    (∀ i, MemLp (D₀ i) 2 volume ∧ MemLp (D₀ i) 3 volume) →
    (∀ᶠ s in l, Continuous (V s) ∧ ∀ i, MemLp (D s i) 2 volume ∧ MemLp (D s i) 3 volume) →
    (∀ ε > (0 : ℝ), ∀ᶠ s in l, ∀ x, ‖V s x - V₀ x‖ < ε) →
    (∀ i, Tendsto (fun s => lpNorm (D s i - D₀ i) 2 volume) l (𝓝 0) ∧
      Tendsto (fun s => lpNorm (D s i - D₀ i) 3 volume) l (𝓝 0)) →
    ∃ Z : ι → WeakADMCoordinates, ∃ Z₀ : WeakADMCoordinates,
      RepresentsWeakADMCoordinates c Z₀ y₀ a₀ ∧
      (∀ᶠ s in l, RepresentsWeakADMCoordinates c (Z s) (y s) (a s)) ∧
      Tendsto Z l (𝓝 Z₀) := by
  classical
  intro V V₀ D D₀ hV₀ hBound hD₀ hreg hV hD
  obtain ⟨M,hM⟩ := hBound
  let S (s : ι) := (Continuous (V s) ∧ ∀ x, ‖V s x‖ ≤ 1+M) ∧
    ∀ i, MemLp (D s i) 2 volume ∧ MemLp (D s i) 3 volume
  have hS : ∀ᶠ s in l, S s := by
    filter_upwards [hreg, hV 1 zero_lt_one] with s hs hv
    exact ⟨⟨hs.1, fun x => (norm_le_insert' (V s x) (V₀ x)).trans
      (by linarith only [(hv x).le, hM x])⟩,hs.2⟩
  let Z₀ : WeakADMCoordinates := (admBoundedValues V₀ hV₀ M hM,
    fun i => (hD₀ i).1.toLp (D₀ i), fun i => (hD₀ i).2.toLp (D₀ i))
  let Z (s : ι) : WeakADMCoordinates := if hs : S s then
    (admBoundedValues (V s) hs.1.1 (1+M) hs.1.2,
      fun i => (hs.2 i).1.toLp (D s i), fun i => (hs.2 i).2.toLp (D s i))
    else Z₀
  refine ⟨Z,Z₀,⟨fun _ => rfl, fun i => (hD₀ i).1.coeFn_toLp, fun i => (hD₀ i).2.coeFn_toLp⟩, ?_, ?_⟩
  · filter_upwards [hS] with s hs
    rw [show Z s = _ from dite_eq_left hs]
    exact ⟨fun _ => rfl, fun i => (hs.2 i).1.coeFn_toLp, fun i => (hs.2 i).2.coeFn_toLp⟩
  · apply Tendsto.prodMk_nhds
    · apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [hS, hV (ε/2) (half_pos hε)] with s hs hv
      rw [dist_eq_norm]
      refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (half_pos hε).le).2 fun x => ?_) (half_lt_self hε)
      change ‖(Z s).1 x - V₀ x‖ ≤ ε / 2
      rw [show Z s = _ from dite_eq_left hs]
      exact (hv x).le
    · apply Tendsto.prodMk_nhds
      · apply tendsto_pi_nhds.mpr
        intro i
        exact tendsto_Lp_of_physical_difference (D · i) (D₀ i) (hD₀ i).1 (fun s => (Z s).2.1 i)
          (hS.mono fun s hs => ⟨(hs.2 i).1, by rw [show Z s = _ from dite_eq_left hs]⟩) (hD i).1
      · apply tendsto_pi_nhds.mpr
        intro i
        exact tendsto_Lp_of_physical_difference (D · i) (D₀ i) (hD₀ i).2 (fun s => (Z s).2.2 i)
          (hS.mono fun s hs => ⟨(hs.2 i).2, by rw [show Z s = _ from dite_eq_left hs]⟩) (hD i).2

end QG.Scalar.Geometry.Dirichlet
