import QG.Scalar.Fields.Newton.Profiles.NewtonFarShell
import QG.Scalar.Laboratory.Newton.Flow.NewtonGradientSum
import QG.Scalar.Laboratory.Newton.Flow.NewtonInteraction
import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelSum
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhaseBall
import QG.Scalar.Laboratory.Newton.Flow.NewtonRowTranslation

/-! Uniform derivative bounds on one phase ball for the whole
finite rescaled Hamiltonian. At most five germs contribute at any point. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Fields Scattering Canonical Canonical.RadialDelay
open Canonical.CellRegion (scale)
open Geometry.Dirichlet
open private strongFree strongFree_hasFDerivAt
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private abbrev E := ↥freeSpace

variable {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh}
    {a C₀ : ℝ} {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c M)
    {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A (fun j => b j) ℓ C₀)

theorem newton_energy_near (G : TrialShellBounds x.F.energy (P.rows d) (c.mass*a) (24*(c.mass/4800)/c.mass)) (t : ℝ) :
    ∃ J : Finset ℕ, J.card ≤ 5 ∧
      ∀ i, i ∈ J ↔ t/4 ≤ c.mass*a*scale i ∧ c.mass*a*scale i ≤ 4*t := by
  by_cases ht : 0 < t
  · obtain ⟨J,hJ,hNear,_⟩ := newton_far_shell G ht
    exact ⟨J,hJ,hNear⟩
  refine ⟨∅,by simp,fun i => iff_of_false (Finset.notMem_empty _) ?_⟩
  intro h
  have hpos := mul_pos G.scale_pos (show 0 < scale i by unfold scale; positivity)
  linarith only [ht,hpos,h.2]

/-- Sum over the full fixed list. For each phase point separately the
weak and strong prices count only the five nearest indices. -/
theorem newton_sum_jets (G : TrialShellBounds x.F.energy (P.rows d) (c.mass*a) (24*(c.mass/4800)/c.mass)) {L : ℝ} (hL : 0 < L)
    (I : Finset ℕ) {k : ℕ} {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hUnit : 5*C ≤ 1)
    (h : ∀ i ∈ I, NewtonKernelPair (newtonPhysicalRow d P hL i) ∧
      ∀ z : E, ‖z‖ ≤ newtonPhaseRadius c a →
        NewtonKernelJets 0 z (newtonPhysicalRow d P hL i) B B C ∧
        NewtonKernelJets k z (newtonPhysicalRow d P hL i) B B B) :
    NewtonInteraction (fun z => ∑ i ∈ I, newtonPhysicalRow d P hL i z)
      (newtonPhaseRadius c a) (5*B) k := by
  let f := newtonPhysicalRow d P hL
  refine ⟨fun z => (newton_gradient_sum (f := f) (I := I)
    (x := z) (fun i hi => (h i hi).1 z)).1,?_,?_⟩
  · intro v z
    obtain ⟨y,hy,he⟩ := freeSpace_realize z.property
    rw [← (Subtype.ext he : trialStrongPoint hy = z),newtonTranslate_apply]
    exact Finset.sum_congr rfl fun i _ => newton_physical_row_translate d P hL i hy v
  intro z hz
  obtain ⟨J,hJ,hNear⟩ := newton_energy_near d P G (L * strongFree z)
  have hOff (i : ℕ) (hi : i ∈ I) (hj : i ∉ J) : NewtonKernelJets k z (f i) 0 0 0 :=
    newton_kernel_zero_of_eventuallyEq ⟨z,B,B,B,((h i hi).2 z hz).2⟩
      (newton_row_off_near d P hL hNear hj rfl)
  have hLow := newton_kernel_sum (f := f) (I := I) hJ hB hB hC
    (fun i hi _ => ((h i hi).2 z hz).1) (fun i hi hj => (hOff i hi hj).lower (Nat.zero_le k))
  exact ⟨hLow.mono le_rfl le_rfl hUnit,newton_kernel_sum hJ hB hB hB
    (fun i hi _ => ((h i hi).2 z hz).2) hOff⟩

/-- Choose the smallness thresholds before the stage schedule. The
dyad list depends only on the energy interval and the scale. The
estimates then hold on the entire ball, including at zero. -/
theorem newton_energy_jets (c : Constants) :
    ∃ r K M : ℝ, 0 < r ∧ 0 < K ∧ 0 < M ∧
      ∀ {x : Realized c} {U : RadialDelay.UpperMesh} {a C₀ : ℝ}
        {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c U)
        {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A (fun j => b j) ℓ C₀),
        let t := 4 * Real.sqrt (c.mass*a)
        t ≤ r → K*t^7 ≤ P.b₀*a^3 → P.b₀*a^3 ≤ 1 → M * Real.sqrt a ≤ 1 →
        TrialShellBounds x.F.energy (P.rows d) (c.mass*a) (24*(c.mass/4800)/c.mass) →
        Tendsto b atTop atTop → Tendsto ℓ atTop atTop →
        ∀ {lo hi : ℝ}, 0 < lo → 4*hi ≤ c.mass*a →
        ∀ k : ℕ, ∃ D > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ I : Finset ℕ,
          NewtonDyadList (c.mass*a) lo hi L I →
            (∀ i ∈ I, NewtonKernelPair (newtonPhysicalRow d P hL i)) ∧
            NewtonInteraction (fun z => ∑ i ∈ I, newtonPhysicalRow d P hL i z)
              (newtonPhaseRadius c a) D k := by
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  obtain ⟨r,K,M,hr,hK,hM,rows⟩ :=
    newton_row_jets c (T := 4 * Real.sqrt c.mass) (by positivity)
  refine ⟨r,K,5*M,hr,hK,by positivity,?_⟩
  intro x U a C₀ m b ℓ d A P t htr hV hBudget hUnit G hb hℓ lo hi hlo hhi k
  have hT : 4 * Real.sqrt c.mass * Real.sqrt a = t := by
    rw [mul_assoc,← Real.sqrt_mul hm.le]
  have hThreshold : 4 * Real.sqrt c.mass * Real.sqrt a ≤ r := hT.trans_le htr
  obtain ⟨B,hB,late⟩ := rows d P hThreshold (by rw [hT]; exact hV) hBudget hb hℓ
    (4*(c.mass*a)/lo) k
  refine ⟨5*B,by positivity,?_⟩
  filter_upwards [newton_dyad_list_tail (hi := hi) G.scale_pos hlo late] with L hList hL I hI
  have hScale := newton_dyad_list_scale G.scale_pos hL hlo hhi hI
  have row (i : ℕ) (hi : i ∈ I) := hList I hI i hi hL (hScale i hi)
  refine ⟨fun i hi => (row i hi).1, newton_sum_jets d P G hL I hB.le
    (mul_nonneg hM.le (Real.sqrt_nonneg a)) (by rwa [← mul_assoc]) ?_⟩
  intro i hi
  refine ⟨(row i hi).1,newton_row_on_ball d P hL (hScale i hi).1 hB.le
    (mul_nonneg hM.le (Real.sqrt_nonneg a)) ?_ (row i hi).2⟩
  rw [hT]
  exact mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)

end QG.Scalar.Laboratory
