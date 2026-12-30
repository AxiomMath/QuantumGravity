import QG.Geometry.Hamiltonian.AuxiliaryDerivative

/-! Compact auxiliary variations determine all four constraints and
both parts of the gauge bracket pointwise. -/

noncomputable section
open MeasureTheory
open scoped ContDiff
namespace QG.Geometry.Hamiltonian
open ScalarModel

set_option synthInstance.maxSize 1024

def CompactPotential (u : Potentials) : Prop :=
  (HasCompactSupport u.u ∧ ∀ n : ℕ, ContDiff ℝ n u.u) ∧
    ∀ i, HasCompactSupport (u.Y i) ∧ ∀ n : ℕ, ContDiff ℝ n (u.Y i)

private theorem zero_field :
    HasCompactSupport (0 : Function3) ∧ ∀ n : ℕ, ContDiff ℝ n (0 : Function3) :=
  ⟨hasCompactSupport_iff_eventuallyEq.mpr .rfl, fun _ => contDiff_const⟩

theorem CompactPotential.zero : CompactPotential ⟨0,0⟩ :=
  ⟨zero_field, fun _ => zero_field⟩

theorem CompactPotential.lift {p : Potentials} (h : CompactPotential p) (s : ℕ) :
    ∃ v : Unknown s, readPotential v = p := by
  let f := h.1.1.toSchwartzMap (contDiff_infty.mpr h.1.2)
  let Y := fun i => (h.2 i).1.toSchwartzMap (contDiff_infty.mpr (h.2 i).2)
  refine ⟨(includeTest (s+3) 0 f, fun i => includeTest (s+3) 0 (Y i)), ?_⟩
  simp only [readPotential, sobValue_test]
  rfl

/-- All eight components are independent smooth compact tests. -/
def CompactVariations (f : Unknown 5 × Unknown 5 → ℝ) (a : Unknown 5 × Unknown 5) : Prop :=
  ∀ v w : Unknown 5, CompactPotential (readPotential v) → CompactPotential (readPotential w) →
    HasDerivAt (fun t : ℝ => f (a + t • (v,w))) 0 0

theorem compact_of_critical {f : Unknown 5 × Unknown 5 → ℝ} {a : Unknown 5 × Unknown 5}
    (h : HasFDerivAt f (0 : Unknown 5 × Unknown 5 →L[ℝ] ℝ) a) :
    CompactVariations f a := fun v w _ _ =>
  h.comp_hasDerivAt_of_eq 0 (pair_derivative a (v,w)) (by simp)

private theorem zero_of_test {f : Function3} (hf : Falls 11 f)
    (h : ∀ g : Function3, ContDiff ℝ ∞ g → HasCompactSupport g → (∫ x, g x * f x) = 0) :
    f = 0 := by
  have hc : Continuous f := by
    obtain ⟨F, he⟩ := hf.rep
    rw [funext he]
    exact (weightBCF 11).continuous.mul F.continuous
  exact Measure.eq_of_ae_eq
    (ae_eq_zero_of_integral_contDiff_smul_eq_zero hc.locallyIntegrable h) hc continuous_zero

private theorem four_tests {f : Function3} {g : Vector3} {k : ℝ}
    (hf : Falls 11 f) (hg : ∀ i, Falls 11 (g i)) (hk : k ≠ 0)
    (h : ∀ p, CompactPotential p →
      (∫ x, p.u x * f x + k * ∑ i, p.Y i x * g i x) = 0) :
    f = 0 ∧ ∀ i, g i = 0 := by
  constructor
  · apply zero_of_test hf
    intro φ hd hc
    have hp : CompactPotential ⟨φ,0⟩ := ⟨⟨hc, contDiff_infty.mp hd⟩, fun _ => zero_field⟩
    simpa using h _ hp
  · intro i
    apply zero_of_test (hg i)
    intro φ hd hc
    let p : Potentials := ⟨0, fun j => if j = i then φ else 0⟩
    have hp : CompactPotential p := by
      refine ⟨zero_field, fun j => ?_⟩
      by_cases hj : j = i
      · simp only [p, ite_eq_left hj]
        exact ⟨hc, contDiff_infty.mp hd⟩
      · simp only [p, ite_eq_right hj]
        exact zero_field
    have he : k * (∫ x, φ x * g i x) = 0 := by
      simpa [p, ite_apply, integral_const_mul] using h p hp
    exact (mul_eq_zero.mp he).resolve_left hk

variable {c : Constants} {Z : FreeData 5} {a : Unknown 5 × Unknown 5}

theorem AuxiliaryAt.equations (h : AuxiliaryAt c Z a)
    (hv : CompactVariations (auxiliaryAction c Z) a) :
    let z := readData Z
    let p := readPotential a.1
    z.AdmEquations c p ∧ PreservesGauge c z p (readPotential a.2) := by
  intro z p
  let m := readPotential a.2
  have ht (v w : Potentials) (h₁ : CompactPotential v) (h₂ : CompactPotential w) :
      (∫ x, localDensity c z p w x) = ∫ x, gaugeDensity c z p m v x := by
    obtain ⟨u, rfl⟩ := h₁.lift 5
    obtain ⟨l, rfl⟩ := h₂.lift 5
    have he := (h.analyticAt.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 (pair_derivative a (u,l)) (by simp)).unique (hv u l h₁ h₂)
    exact sub_eq_zero.mp ((h.variation u l).2.2.symm.trans he)
  constructor
  · obtain ⟨h₀, h₁⟩ := four_tests h.bounds.scalar h.bounds.vector one_ne_zero (fun w hw => by
      simpa only [gaugeDensity, localDensity, shiftDensity, Pi.zero_apply, zero_mul,
        Finset.sum_const_zero, mul_zero, add_zero, integral_zero, one_mul] using
          ht _ w CompactPotential.zero hw)
    exact fun x => ⟨congrFun h₀ x, fun i => congrFun (h₁ i) x⟩
  · obtain ⟨h₀, h₁⟩ := four_tests h.bounds.trace h.bounds.shift (two_ne_zero : (2:ℝ) ≠ 0)
      (fun v hv' => by
        simpa only [localDensity, shiftDensity, gaugeDensity, Pi.zero_apply, zero_mul,
          Finset.sum_const_zero, add_zero, integral_zero] using
            (ht v _ hv' CompactPotential.zero).symm)
    funext b
    rcases b with ⟨_ | i, x⟩
    · exact congrFun h₀ x
    · exact congrFun (h₁ i) x

theorem AuxiliaryAt.critical (h : AuxiliaryAt c Z a)
    (he : (readData Z).AdmEquations c (readPotential a.1))
    (hg : PreservesGauge c (readData Z) (readPotential a.1) (readPotential a.2)) :
    HasFDerivAt (auxiliaryAction c Z) (0 : Unknown 5 × Unknown 5 →L[ℝ] ℝ) a := by
  have hD := h.analyticAt.differentiableAt.hasFDerivAt
  suffices fderiv ℝ (auxiliaryAction c Z) a = 0 by rwa [this] at hD
  let z := readData Z
  let p := readPotential a.1
  let m := readPotential a.2
  have ht (x) : gaugeTrace c z p (1 + m.u) m.Y x = 0 := congrFun hg (none,x)
  have hs (i x) : gaugeShift c z p (1 + m.u) m.Y i x = 0 := congrFun hg (some i,x)
  dsimp only [z, p, m] at ht hs
  apply ContinuousLinearMap.ext
  rintro ⟨v,w⟩
  rw [(h.variation v w).2.2]
  simp only [localDensity, shiftDensity, gaugeDensity, (he _).1, (he _).2, ht, hs, mul_zero,
    Finset.sum_const_zero, add_zero, integral_zero, sub_self, zero_apply]

theorem AuxiliaryAt.compact_iff (h : AuxiliaryAt c Z a) :
    CompactVariations (auxiliaryAction c Z) a ↔
      HasFDerivAt (auxiliaryAction c Z) (0 : Unknown 5 × Unknown 5 →L[ℝ] ℝ) a :=
  ⟨fun hv => h.critical (h.equations hv).1 (h.equations hv).2, compact_of_critical⟩

end QG.Geometry.Hamiltonian
