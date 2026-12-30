import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitConsistencyScalar
import QG.Scalar.Laboratory.Newton.Flow.NewtonDilationCost

/-! Choose shrinking steps only after fixing the moving base points.
Both lower edges and all bounded direction sequences use the same steps. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Canonical Canonical.RadialDelay
open Canonical.CellRegion (scale)
open QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Laboratory
open private strongFree strongFree_hasFDerivAt
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakHilbert weakNorm weakNorm_physical
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private trialOrderedHeight from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

private theorem select_steps {d : ℕ → ℝ} {P : ℕ → ℝ → Prop}
    (hd : Tendsto d atTop (𝓝 0)) (hp : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, P n ε) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∃ h : ℕ → ℝ,
      (∀ n, 0 < h n) ∧ Tendsto h atTop (𝓝 0) ∧ (∀ n, P (φ n) (h n ^ 2)) ∧
        Tendsto (fun n => d (φ n) / h n) atTop (𝓝 0) := by
  let h (n : ℕ) := 1 / ((n:ℝ)+1)
  have hh (n : ℕ) : 0 < h n := by unfold h; positivity
  have ht : Tendsto h atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have pick (n : ℕ) : ∃ k ≥ n, P k (h n ^ 2) ∧ |d k| ≤ h n ^ 2 := by
    have hq := sq_pos_of_pos (hh n)
    exact ((eventually_ge_atTop n).and ((hp _ hq).and
      (hd.abs.eventually_le_const (by simpa only [abs_zero] using hq)))).exists
  choose φ hφ hP hD using pick
  refine ⟨φ,tendsto_atTop_mono hφ tendsto_id,h,hh,ht,hP,squeeze_zero_norm (fun n => ?_) ht⟩
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (hh n),div_le_iff₀ (hh n),← pow_two]
  exact hD n

variable {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh}
    {a C₀ : ℝ} {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c M)
    {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A (fun j => b j) ℓ C₀)

/-- Extract once. On this subsequence every bounded strong direction
gives the same first difference for the two Hamiltonians in the limit. -/
theorem orbit_consistency_steps (hb : Tendsto b atTop atTop)
    {i : ℕ → ℕ} (hi : ∀ n, m ≤ i n) (hit : Tendsto i atTop atTop)
    {L : ℕ → ℝ} (hl : ∀ n, 0 < L n) {R : ℝ}
    (hr : ∀ n, L n / scale (i n) ∈ Icc 1 R)
    {s : ℝ} (hs : 0 < s) (hRatio : Tendsto (fun n => L n / scale (i n)) atTop (𝓝 s))
    {u : ℕ → E} {y : Amp} (hy : X 2 y) (hp : 0 < normAmp y)
    (hSmall : xNorm 2 y < Real.sqrt (c.mass*a)/(4*(1+c.length^2)))
    (hu : Tendsto u atTop (𝓝 (newtonPoint y)))
    (hUpper : s * normAmp y ^ 2 ≤ 7/4 * (c.mass*a))
    {t : ℝ} (hBall : ‖newtonPhaseDilation hs (newtonPoint y)‖ < t)
    {f : ℕ → E → ℝ} (hf : ∀ n, OrbitRowReading d P (hl n) (hi n) (f n)) :
    let j (n : ℕ) := (⟨d.windows.stage (scale (i n)),(P.onset _ (hi n)).choose⟩ :
      {j : ℕ // P.first ≤ j})
    let D n := newtonPhaseDilation (zero_lt_one.trans_le (hr n).1)
    let gap n := orbitPlateauGap d P (j n)
    (∀ ε > (0:ℝ), ∀ᶠ n in atTop, OrbitCopyBound d P (j n) t ε) →
    Tendsto (fun n => gap n (D n (u n))) atTop (𝓝 0) →
    (∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop →
      ∀ {v : ℕ → E} {h : ℕ → ℝ} {B : ℝ}, (∀ n, ‖v n‖ ≤ B) →
        (∀ n, 0 < h n) → Tendsto h atTop (𝓝 0) →
        Tendsto (fun n => (gap (φ n) (D (φ n) (u (φ n)) + h n • v n) -
          gap (φ n) (D (φ n) (u (φ n)))) / h n) atTop (𝓝 0)) →
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∃ h : ℕ → ℝ,
      (∀ n, 0 < h n) ∧ Tendsto h atTop (𝓝 0) ∧
      ∀ {v : ℕ → E} {K : ℝ}, (∀ n, ‖v n‖ ≤ K) →
        Tendsto (fun n => (f (φ n) (u (φ n) + h n • v n) -
          newtonPhysicalRow d P (hl (φ n)) (i (φ n)) (u (φ n) + h n • v n)) / h n)
          atTop (𝓝 0) := by
  intro j D gap copy limit twin
  obtain ⟨φ,hφ,h,hh,ht,edge,base⟩ := select_steps limit copy
  refine ⟨φ,hφ,h,hh,ht,?_⟩
  intro v K hv
  have hShift : Tendsto (fun n => h n • v n) atTop (𝓝 0) := by
    have hK : Tendsto (fun n => h n * K) atTop (𝓝 0) := by simpa using ht.mul_const K
    refine squeeze_zero_norm (fun n => ?_) hK
    rw [norm_smul,Real.norm_of_nonneg (hh n).le]
    exact mul_le_mul_of_nonneg_left (hv n) (hh n).le
  have hMove : Tendsto (fun n => u (φ n) + h n • v n) atTop (𝓝 (newtonPoint y)) := by
    simpa only [Function.comp_apply,add_zero] using (hu.comp hφ).add hShift
  refine orbit_consistency_scalar d P hb (i := i ∘ φ) (fun n => hi (φ n)) (hit.comp hφ)
    (L := L ∘ φ) (fun n => hl (φ n)) (fun n => (hr (φ n)).1) hs (hRatio.comp hφ)
    hy hp hSmall hMove hUpper hBall (f := f ∘ φ) (fun n => hf (φ n)) hh ht edge ?_
  obtain ⟨M,hM,cost⟩ := newton_dilation_cost R
  have hV (n : ℕ) : ‖D (φ n) (v n)‖ ≤ M*K :=
    ((D (φ n)).le_opNorm _).trans (mul_le_mul
      (cost (hr (φ n)).1 (hr (φ n)).2).1 (hv n) (norm_nonneg _) (zero_le_one.trans hM))
  have hd := (twin φ hφ hV hh ht).add base
  rw [add_zero] at hd
  refine hd.congr fun n => ?_
  simp only [Function.comp_apply,map_add,map_smul,← add_div,sub_add_cancel]
  rfl

end QG.Scalar.Dynamics.Einstein
