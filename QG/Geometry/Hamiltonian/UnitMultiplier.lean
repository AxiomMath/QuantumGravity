import QG.Geometry.Hamiltonian.DecayingMultiplier

/-! For both boundary conditions one neighborhood of flat space works
for every fixed weighted multiplier correction. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Geometry.Hamiltonian
open ScalarModel

set_option synthInstance.maxSize 1024

private theorem density_unit (c : Constants) (z : Fields) (p m : Potentials) :
    z.hamiltonianDensity c p m =
      fun x => z.hamiltonianDensity c p ⟨0, 0⟩ x + localDensity c z p m x := by
  funext x
  simp only [Fields.hamiltonianDensity, localDensity, shiftDensity, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero, add_assoc]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : ℕ} {c : Constants}
  {z : E → Fields} {p : E → Potentials} {y : E} {m : Potentials}

theorem unit_of_local (H : RegularState c (z y) (p y))
    (hn : ContDiff ℝ 2 m.u) (hv : Current m.Y)
    (h₀ : FrozenAt c z p ⟨0, 0⟩ y) (h : LocalAt c z p m y) :
    FrozenAt c z p m y := by
  constructor
  · filter_upwards [h₀.integrable, h.integrable] with w hi hi'
    rw [density_unit c (z w) (p w) m]
    exact hi.fun_add hi'
  · intro a ha hd X d
    obtain ⟨hi, hD⟩ := h₀.variation a ha hd
    obtain ⟨hi', hD'⟩ := h.variation a ha hd
    dsimp only at hi hD
    rw [add_zero] at hi hD
    have he (x : Space3) : pairing (X x) (d x) =
        pairing (generator c (z y) (p y) 1 0 x) (d x) +
        pairing (generator c (z y) (p y) m.u m.Y x) (d x) := by
      simpa only [one_smul, one_mul] using pairing_line H hn hv 1 x (d x)
    rw [funext he, integral_add hi hi']
    refine ⟨hi.fun_add hi', (hD.fun_add hD').congr_of_eventuallyEq ?_⟩
    have ht := hd.continuousAt.tendsto
    rw [ha] at ht
    filter_upwards [ht.eventually h₀.integrable, ht.eventually h.integrable] with t h₁ h₂
    simp only [Function.comp_apply, potential]
    rw [density_unit c _ _ m, integral_add h₁ h₂]

theorem all_multipliers {Z : E → FreeData s} {P : E → Unknown s}
    (hz : Z 0 = 0) (hp : P 0 = 0)
    (ha : AnalyticAt ℝ Z 0) (hb : AnalyticAt ℝ P 0)
    (hs : ∀ᶠ y in 𝓝 0, Symmetric c (readData (Z y)) (readPotential (P y))) :
    ∀ᶠ y in 𝓝 0, ∀ u : Unknown s,
      LocalAt c (readData ∘ Z) (readPotential ∘ P) (readPotential u) y ∧
      FrozenAt c (readData ∘ Z) (readPotential ∘ P) (readPotential u) y := by
  filter_upwards [small_frozen hz hp ha hb hs] with y h u
  have h₀ := h.2.self_of_nhds
  rw [readPotential_zero] at h₀
  have hl := decaying_of_small h.1 h.2 u
  exact ⟨hl, unit_of_local h.1 (readPotential_smooth u).1
    (fun i => ((readPotential_smooth u).2 i).of_le (by norm_num)) h₀ hl⟩

end QG.Geometry.Hamiltonian
