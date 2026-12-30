import QG.Scalar.Scattering.Products.OrderedDense
import QG.Scalar.Scattering.SoftLimits.Packets.Singleton
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Density of compact smooth ordered packets in the Cartesian sector norm. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson

open private compactSupport_of_zero_off from QG.Scalar.Scattering.SoftLimits.Packets.Singleton
open private lowerClock_ordered_add lowerClock_ordered_smul
  from QG.Scalar.Scattering.LowerClock.LowerClockLiftLinearity

private theorem softSmooth_annular_product (c : Constants) {n : ℕ} {g : Fin n → Amp}
    (hg : ∀ j, Annular (g j)) :
    ∃ K : Set (Shell n), IsCompact K ∧ (∀ p ∈ K, ∀ j, p j ≠ 0) ∧
      supported K (invariant c (productLabel g)) ∧
      (∀ i (m : ℕ), ContDiff ℝ m (fun p => invariant c (productLabel g) p i)) := by
  choose a b ha _ hOff using fun j => (hg j).2.2
  let A (j : Fin n) : Set Space3 := {q | ‖q‖ ∈ Set.Icc (a j) (b j)}
  have hA (j : Fin n) : IsCompact (A j) := by
    have hEq : A j = Metric.closedBall 0 (b j) \ Metric.ball 0 (a j) := by
      ext q
      simp [A, dist_zero_right, not_lt, and_comm]
    rw [hEq]
    exact (isCompact_closedBall _ _).diff Metric.isOpen_ball
  let S : Shell n ≃ₜ Shell n := Homeomorph.smulOfNeZero c.hbar⁻¹ (inv_ne_zero c.quantum.ne')
  let K := S ⁻¹' Set.pi Set.univ A
  have hK : IsCompact K := S.isCompact_preimage.mpr (isCompact_univ_pi hA)
  have hLeg (p : Shell n) (hp : p ∈ K) (j : Fin n) : p j ≠ 0 := by
    have hj : ‖(c.hbar⁻¹ • p) j‖ ∈ Set.Icc (a j) (b j) :=
      Set.mem_pi.mp hp j (Set.mem_univ j)
    intro h0
    rw [Pi.smul_apply, h0, smul_zero, norm_zero] at hj
    exact (ha j).not_ge hj.1
  have hZero (p : Shell n) (hp : p ∉ K) : invariant c (productLabel g) p = 0 := by
    have hNot : ¬ ∀ j, (c.hbar⁻¹ • p) j ∈ A j := by
      intro hAll
      exact hp (Set.mem_pi.mpr fun j _ => hAll j)
    obtain ⟨j, hj⟩ := not_forall.mp hNot
    funext i
    have hFactor := congrFun (hOff j ((c.hbar⁻¹ • p) j) hj) (i j)
    have hProd : (∏ l, g l ((c.hbar⁻¹ • p) l) (i l)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) hFactor
    simp only [invariant, productLabel, hProd, mul_zero, Pi.zero_apply]
  have hSmooth (i : Spins n) (m : ℕ) :
      ContDiff ℝ m (fun p => invariant c (productLabel g) p i) := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases hp : p ∈ K
    · have hJac : ContDiffAt ℝ m (fun q : Shell n => jac c q) p := by
        unfold jac
        apply contDiffAt_prod
        intro j _
        have hNorm := (contDiffAt_norm ℝ (n := (m : WithTop ℕ∞)) (hLeg p hp j)).comp p
          (contDiffAt_apply ℝ Space3 j p)
        have harg : 0 < (2 * Real.pi) ^ 3 * 2 * ‖p j‖ / c.hbar ^ 3 := by
          have := norm_pos_iff.mpr (hLeg p hp j)
          have := Real.pi_pos
          have := c.quantum
          positivity
        exact (Real.contDiffAt_sqrt harg.ne').comp p
          ((contDiffAt_const.mul hNorm).div_const _)
      have hProduct : ContDiffAt ℝ m
          (fun q : Shell n => ∏ j, g j ((c.hbar⁻¹ • q) j) (i j)) p := by
        apply contDiffAt_prod
        intro j _
        exact ((hg j).2.1 (i j) m).contDiffAt.comp p
          ((contDiffAt_apply ℝ Space3 j p).const_smul c.hbar⁻¹)
      exact (Complex.ofRealCLM.contDiff.contDiffAt.comp p hJac).mul hProduct
    · have hConst : ContDiffAt ℝ m (fun _ : Shell n => (0 : ℂ)) p := contDiffAt_const
      apply hConst.congr_of_eventuallyEq
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hp] with q hq
      exact congrFun (hZero q hq) i
  have hScreen : ∀ᵐ p : Shell n ∂volume, ∀ i j,
      Screen (p j) (fun s => invariant c (productLabel g) p (Function.update i j s)) := by
    have hPull := (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell n))
      (inv_ne_zero c.quantum.ne')).ae (product_screen (fun j => (hg j).1))
    filter_upwards [hPull] with p hp i j
    have h := screen_of_smul (inv_ne_zero c.quantum.ne') (hp i j)
    exact screen_smul (jac c p : ℂ) h
  refine ⟨K, hK, hLeg, ⟨⟨fun i => ?_, hScreen⟩, Eventually.of_forall hZero⟩, hSmooth⟩
  exact (hSmooth i 0).continuous.memLp_of_hasCompactSupport
    (compactSupport_of_zero_off hK (fun p hp => congrFun (hZero p hp) i))

private theorem softSmooth_span (c : Constants) {n : ℕ} {u : Sector n}
    (hu : u ∈ Submodule.span ℂ {w : Sector n | ∃ g : Fin n → Amp,
      (∀ j, Annular (g j)) ∧ w = invariant c (productLabel g)}) :
    ∃ K : Set (Shell n), IsCompact K ∧ (∀ p ∈ K, ∀ j, p j ≠ 0) ∧
      supported K u ∧ (∀ i (m : ℕ), ContDiff ℝ m (fun p => u p i)) := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
      obtain ⟨g, hg, rfl⟩ := hu
      exact softSmooth_annular_product c hg
  | zero =>
      refine ⟨∅, isCompact_empty, by simp, ?_, fun i m => contDiff_const⟩
      exact ⟨⟨fun _ => MemLp.zero, Eventually.of_forall fun p _ j => screen_zero (p j)⟩,
        Eventually.of_forall fun _ _ => rfl⟩
  | add u v _ _ ihu ihv =>
      obtain ⟨K, hK, hKLeg, hu, huSmooth⟩ := ihu
      obtain ⟨L, hL, hLLeg, hv, hvSmooth⟩ := ihv
      refine ⟨K ∪ L, hK.union hL, ?_, ⟨lowerClock_ordered_add hu.1 hv.1, ?_⟩,
        fun i m => (huSmooth i m).add (hvSmooth i m)⟩
      · intro p hp
        exact hp.elim (hKLeg p) (hLLeg p)
      · filter_upwards [hu.2, hv.2] with p hpu hpv hOut
        rw [Pi.add_apply, hpu (fun h => hOut (Or.inl h)), hpv (fun h => hOut (Or.inr h)),
          add_zero]
  | smul z u _ ihu =>
      obtain ⟨K, hK, hLeg, hu, huSmooth⟩ := ihu
      refine ⟨K, hK, hLeg, ⟨lowerClock_ordered_smul z hu.1, ?_⟩,
        fun i m => (huSmooth i m).const_smul z⟩
      filter_upwards [hu.2] with p hpu hOut
      rw [Pi.smul_apply, hpu hOut, smul_zero]

/-- Smooth singleton packets approximate ordered labels in the Cartesian sector norm. -/
theorem softSmooth_dense (c : Constants) {n : ℕ} {u : Sector n}
    (hu : Ordered (cartesian c u)) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : Sector n, (∃ A : Set (Shell n), SmoothPackets c {v} A) ∧
      normSector (cartesian c (u - v)) < ε := by
  obtain ⟨v, hSpan, _, hNear⟩ := ordered_dense c hu hε
  obtain ⟨A, hA, hLeg, hSupported, hSmooth⟩ := softSmooth_span c hSpan
  exact ⟨v, ⟨A, smooth_singleton c hA hLeg hSupported hSmooth⟩, hNear⟩

end QG.Scalar.Scattering
