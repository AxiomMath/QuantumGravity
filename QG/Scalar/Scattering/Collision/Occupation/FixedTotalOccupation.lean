import QG.Boson.RealFrame.Space
import Mathlib.Algebra.Group.Submonoid.Membership
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalSpectatorMeasure
import QG.Scalar.Scattering.LateTime.Groups.LogMassSpin
import QG.Scalar.Scattering.Collision.Occupation.MarkedRestPermutation
import QG.Scalar.Scattering.Radial.OccupationRadialValid
import QG.Scalar.Scattering.Collision.Mixed.MixedFibrePairing

/-! The screened Bose occupation Hilbert space at a fixed timelike total. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology ENNReal

namespace QG.Scalar.Scattering
open ScalarModel
open private occupationFibreMeasure_finite from QG.Scalar.Scattering.Collision.Occupation.FixedTotalSpectatorMeasure
open private symmetrize_pointwise_perm from QG.Scalar.Scattering.Radial.OccupationRadialValid

abbrev FixedTotalSpin (n : ℕ) := EuclideanSpace ℂ (Spins (2+n))

abbrev FixedTotalOccupationAmbient (n : ℕ) (P : Four) :=
  Lp (FixedTotalSpin n) 2 (occupationFibreMeasure n P)

def FixedTotalOccupationValid (n : ℕ) (P : Four) (f : FixedTotalOccupationAmbient n P) : Prop :=
  (∀ᵐ q ∂occupationFibreMeasure n P, SpinScreened q (f q).ofLp) ∧
  ∀ σ : Equiv.Perm (Fin (2+n)), ∀ᵐ q ∂occupationFibreMeasure n P,
    ∀ i : Spins (2+n), (f (q ∘ σ)).ofLp (i ∘ σ) = (f q).ofLp i

theorem occupationFibreMeasure_perm_preserving (n : ℕ) {P : Four} (hP : P ∈ futureCone)
    (σ : Equiv.Perm (Fin (2+n))) :
    MeasurePreserving (fun q : Shell (2+n) => q ∘ σ) (occupationFibreMeasure n P)
      (occupationFibreMeasure n P) := by
  have hm := (Boson.shell_perm_preserving σ).measurable
  refine ⟨hm, Measure.ext fun B hB => ?_⟩
  let F : Shell (2+n) → ℝ≥0∞ := B.indicator 1
  have hF : Measurable F := measurable_one.indicator hB
  rw [← lintegral_indicator_one hB, ← lintegral_indicator_one hB, lintegral_map hF hm]
  exact lintegral_occupationFibreMeasure_comp_perm hP σ hF

def fixedTotalOccupation (n : ℕ) (P : Four) (hP : P ∈ futureCone) :
    Submodule ℂ (FixedTotalOccupationAmbient n P) where
  carrier := {f | FixedTotalOccupationValid n P f}
  zero_mem' := by
    let hz := Lp.coeFn_zero (FixedTotalSpin n) 2 (occupationFibreMeasure n P)
    constructor
    · filter_upwards [hz] with q hq
      rw [hq]
      intro l i
      exact Boson.screen_zero _
    · intro σ
      filter_upwards [hz, (occupationFibreMeasure_perm_preserving n hP σ).quasiMeasurePreserving.ae hz]
        with q hq hσ
      rw [hq, hσ]
      intro i
      rfl
  add_mem' {f g} hf hg := by
    let hadd := Lp.coeFn_add f g
    constructor
    · filter_upwards [hf.1, hg.1, hadd] with q hq hq' he
      rw [he]
      intro l i
      exact Boson.screen_add (hq l i) (hq' l i)
    · intro σ
      filter_upwards [hf.2 σ, hg.2 σ, hadd,
        (occupationFibreMeasure_perm_preserving n hP σ).quasiMeasurePreserving.ae hadd] with q hq hq' h₁ h₂
      rw [h₁, h₂]
      intro i
      change (f (q ∘ σ)).ofLp (i ∘ σ) + (g (q ∘ σ)).ofLp (i ∘ σ) = (f q).ofLp i + (g q).ofLp i
      rw [hq i, hq' i]
  smul_mem' c f hf := by
    let hc := Lp.coeFn_smul c f
    constructor
    · filter_upwards [hf.1, hc] with q hq he
      rw [he]
      intro l i
      exact Boson.screen_smul c (hq l i)
    · intro σ
      filter_upwards [hf.2 σ, hc, (occupationFibreMeasure_perm_preserving n hP σ).quasiMeasurePreserving.ae hc]
        with q hq h₁ h₂
      rw [h₁, h₂]
      intro i
      change c * (f (q ∘ σ)).ofLp (i ∘ σ) = c * (f q).ofLp i
      rw [hq i]

theorem isClosed_fixedTotalOccupation (n : ℕ) (P : Four) (hP : P ∈ futureCone) :
    IsClosed (fixedTotalOccupation n P hP : Set (FixedTotalOccupationAmbient n P)) := by
  apply IsSeqClosed.isClosed
  intro v w hv hw
  obtain ⟨u, -, hu⟩ := (tendstoInMeasure_of_tendsto_Lp hw).exists_seq_tendsto_ae
  have hvalid (m : ℕ) : FixedTotalOccupationValid n P (v (u m)) := hv (u m)
  have hscreen : ∀ᵐ q ∂occupationFibreMeasure n P, ∀ m, SpinScreened q (v (u m) q).ofLp :=
    ae_all_iff.mpr fun m => (hvalid m).1
  change FixedTotalOccupationValid n P w
  constructor
  · filter_upwards [hu, hscreen] with q hq hsq
    intro l i
    change (fun a => (w q).ofLp (Function.update i l a)) ∈ {f : Fibre | Screen (q l) f}
    refine (Boson.frame_screen_closed (q l)).mem_of_tendsto (b := atTop)
      (f := fun m a => (v (u m) q).ofLp (Function.update i l a)) ?_ (Eventually.of_forall fun m => hsq m l i)
    exact tendsto_pi_nhds.mpr fun a =>
      (PiLp.continuous_apply 2 (fun _ : Spins (2+n) => ℂ) (Function.update i l a)).continuousAt.tendsto.comp hq
  · intro σ
    have hsym : ∀ᵐ q ∂occupationFibreMeasure n P, ∀ m, ∀ i : Spins (2+n),
        (v (u m) (q ∘ σ)).ofLp (i ∘ σ) = (v (u m) q).ofLp i :=
      ae_all_iff.mpr fun m => (hvalid m).2 σ
    filter_upwards [hu, (occupationFibreMeasure_perm_preserving n hP σ).quasiMeasurePreserving.ae hu,
      hsym] with q hq hq' hsymq
    intro i
    have hl : Tendsto (fun m => (v (u m) (q ∘ σ)).ofLp (i ∘ σ)) atTop (𝓝 ((w (q ∘ σ)).ofLp (i ∘ σ))) :=
      (PiLp.continuous_apply 2 (fun _ : Spins (2+n) => ℂ) (i ∘ σ)).continuousAt.tendsto.comp hq'
    have hr : Tendsto (fun m => (v (u m) q).ofLp i) atTop (𝓝 ((w q).ofLp i)) :=
      (PiLp.continuous_apply 2 (fun _ : Spins (2+n) => ℂ) i).continuousAt.tendsto.comp hq
    rw [show (fun m => (v (u m) (q ∘ σ)).ofLp (i ∘ σ)) = (fun m => (v (u m) q).ofLp i)
      from funext fun m => hsymq m i] at hl
    exact tendsto_nhds_unique hl hr

/-- The closed occupation sector carries the invariant momentum and spin
norm, with Bose symmetry and the transverse-traceless screen imposed. -/
def fixedTotalOccupationHilbert (n : ℕ) (P : Four) (hP : P ∈ futureCone) : Hilbert := by
  letI : CompleteSpace (fixedTotalOccupation n P hP) := (isClosed_fixedTotalOccupation n P hP).completeSpace_coe
  letI : IsFiniteMeasure (occupationFibreMeasure n P) := occupationFibreMeasure_finite n P
  letI : IsSeparable (occupationFibreMeasure n P) := isSeparable_of_sigmaFinite _
  letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  letI : SecondCountableTopology (FixedTotalOccupationAmbient n P) := Lp.SecondCountableTopology
  letI : TopologicalSpace.SeparableSpace (fixedTotalOccupation n P hP) :=
    Topology.IsEmbedding.subtypeVal.separableSpace
  exact .mk (fixedTotalOccupation n P hP)

/-- Choose the symmetrization of the measurable `Lp` representative. -/
def fixedTotalOccupationWave {n : ℕ} {P : Four} {hP : P ∈ futureCone}
    (f : fixedTotalOccupation n P hP) : Sector (2+n) :=
  symmetrize fun q => (f.val q).ofLp

theorem measurable_fixedTotalOccupationWave {n : ℕ} {P : Four} {hP : P ∈ futureCone}
    (f : fixedTotalOccupation n P hP) (i : Spins (2+n)) :
    Measurable (fun q => fixedTotalOccupationWave f q i) := by
  unfold fixedTotalOccupationWave symmetrize
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro σ _
  exact ((PiLp.continuous_apply 2 (fun _ : Spins (2+n) => ℂ) (i ∘ σ)).measurable.comp
    (Lp.stronglyMeasurable f.val).measurable).comp (occupationFibreMeasure_perm_preserving n hP σ).measurable

theorem fixedTotalOccupationWave_perm {n : ℕ} {P : Four} {hP : P ∈ futureCone}
    (f : fixedTotalOccupation n P hP) (σ : Equiv.Perm (Fin (2+n))) (q : Shell (2+n)) (i : Spins (2+n)) :
    fixedTotalOccupationWave f (q ∘ σ) (i ∘ σ) = fixedTotalOccupationWave f q i :=
  symmetrize_pointwise_perm _ σ q i

theorem fixedTotalOccupationWave_ae {n : ℕ} {P : Four} {hP : P ∈ futureCone}
    (f : fixedTotalOccupation n P hP) :
    fixedTotalOccupationWave f =ᵐ[occupationFibreMeasure n P] fun q => (f.val q).ofLp := by
  have hf : FixedTotalOccupationValid n P f.val := f.property
  filter_upwards [ae_all_iff.mpr hf.2] with q hq
  funext i
  unfold fixedTotalOccupationWave symmetrize
  simp only [hq, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

theorem fixedTotalOccupationWave_norm {n : ℕ} {P : Four} {hP : P ∈ futureCone}
    (f : fixedTotalOccupation n P hP) :
    (∫⁻ q, mixedFibreDensity (fixedTotalOccupationWave f) q ∂occupationFibreMeasure n P) =
      ENNReal.ofReal (‖f‖ ^ 2) := by
  have h (q : Shell (2+n)) : mixedFibreDensity (fun p => (f.val p).ofLp) q = ‖f.val q‖ₑ ^ 2 := by
    unfold mixedFibreDensity
    simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), PiLp.norm_sq_eq_of_L2]
  calc
    _ = ∫⁻ q, ‖f.val q‖ₑ ^ 2 ∂occupationFibreMeasure n P :=
      lintegral_congr_ae ((fixedTotalOccupationWave_ae f).mono fun q hq => by
        have hh := congrArg (fun g : Spins (2+n) → ℂ => ∑ i, ‖g i‖ₑ ^ 2) hq
        exact hh.trans (h q))
    _ = ENNReal.ofReal (‖f‖ ^ 2) := by
      change _ = ENNReal.ofReal (‖f.val‖ ^ 2)
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, Lp.enorm_def]
      simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] using
        (eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) (Lp.aestronglyMeasurable f.val)).symm

abbrev FixedTotalOccupationSum (P : Four) (hP : P ∈ futureCone) :=
  lp (fun n => (fixedTotalOccupationHilbert n P hP).E) 2

private theorem separable_fixedTotalOccupationSum (P : Four) (hP : P ∈ futureCone) :
    TopologicalSpace.SeparableSpace (FixedTotalOccupationSum P hP) := by
  choose D hD hd using fun n : ℕ => TopologicalSpace.exists_countable_dense (fixedTotalOccupationHilbert n P hP).E
  let S : Set (FixedTotalOccupationSum P hP) := ⋃ n, lp.single 2 n '' D n
  let C := AddSubmonoid.closure S
  have hs : S.Countable := Set.countable_iUnion fun n => (hD n).image _
  let : Countable S := hs.to_subtype
  have hC : (C : Set (FixedTotalOccupationSum P hP)).Countable := by
    dsimp [C]
    rw [AddSubmonoid.closure_eq_mrange]
    exact Set.countable_range (FreeAddMonoid.lift ((↑) : S → FixedTotalOccupationSum P hP))
  refine ⟨⟨C, hC, fun f => ?_⟩⟩
  change f ∈ (C.topologicalClosure : Set (FixedTotalOccupationSum P hP))
  have hsingle (n : ℕ) (w : (fixedTotalOccupationHilbert n P hP).E) : lp.single 2 n w ∈ C.topologicalClosure :=
    closure_mono (fun _ hz => AddSubmonoid.subset_closure ((Set.subset_iUnion (fun k => lp.single 2 k '' D k) n) hz))
      (mem_closure_image (lp.isometry_single (p := 2) n).continuous.continuousAt (hd n w))
  exact C.isClosed_topologicalClosure.mem_of_tendsto (lp.hasSum_single (by norm_num) f)
    (Eventually.of_forall fun s => AddSubmonoid.sum_mem _ fun n _ => hsingle n (f n))

abbrev fixedTotalOccupationSumHilbert (P : Four) (hP : P ∈ futureCone) : Hilbert := by
  letI := separable_fixedTotalOccupationSum P hP
  exact .mk (FixedTotalOccupationSum P hP)

def fixedTotalOccupationSumWave {P : Four} {hP : P ∈ futureCone} (f : FixedTotalOccupationSum P hP)
    (n : ℕ) : Sector (2+n) :=
  fixedTotalOccupationWave (show fixedTotalOccupation n P hP from f n)

theorem fixedTotalOccupationSumWave_norm {P : Four} {hP : P ∈ futureCone} (f : FixedTotalOccupationSum P hP)
    (N : ℕ) : (∑ n ∈ Finset.range (N+1),
      ∫⁻ q, mixedFibreDensity (fixedTotalOccupationSumWave f n) q ∂occupationFibreMeasure n P) ≤
      ENNReal.ofReal (‖f‖ ^ 2) := by
  have hnorm : ‖f‖ ^ 2 = ∑' n, ‖f n‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f
  have hs : Summable (fun n => ‖f n‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  calc
    _ = ∑ n ∈ Finset.range (N+1), ENNReal.ofReal (‖f n‖ ^ 2) :=
      Finset.sum_congr rfl fun n _ => fixedTotalOccupationWave_norm (show fixedTotalOccupation n P hP from f n)
    _ = ENNReal.ofReal (∑ n ∈ Finset.range (N+1), ‖f n‖ ^ 2) :=
      (ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)).symm
    _ ≤ _ := by
      rw [hnorm]
      exact ENNReal.ofReal_le_ofReal (hs.sum_le_tsum _ (fun _ _ => sq_nonneg _))

/-- The finite-count vectors in the physical occupation sum. -/
def fixedTotalFiniteOccupations (P : Four) (hP : P ∈ futureCone) :
    Submodule ℂ (FixedTotalOccupationSum P hP) where
  carrier := {f | ∃ N : ℕ, ∀ n > N, f n = 0}
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  add_mem' {f g} hf hg := by
    obtain ⟨M,hM⟩ := hf
    obtain ⟨N,hN⟩ := hg
    refine ⟨max M N, fun n hn => ?_⟩
    change f n + g n = 0
    rw [hM n (lt_of_le_of_lt (le_max_left _ _) hn), hN n (lt_of_le_of_lt (le_max_right _ _) hn), zero_add]
  smul_mem' c f hf := by
    obtain ⟨N,hN⟩ := hf
    refine ⟨N, fun n hn => ?_⟩
    change c • f n = 0
    rw [hN n hn, smul_zero]

theorem dense_fixedTotalFiniteOccupations (P : Four) (hP : P ∈ futureCone) :
    Dense (fixedTotalFiniteOccupations P hP : Set (FixedTotalOccupationSum P hP)) := by
  let D := fixedTotalFiniteOccupations P hP
  intro f
  change f ∈ (D.topologicalClosure : Set (FixedTotalOccupationSum P hP))
  refine D.isClosed_topologicalClosure.mem_of_tendsto (lp.hasSum_single (by norm_num) f) ?_
  refine Eventually.of_forall fun s => D.le_topologicalClosure ?_
  apply D.sum_mem
  intro n _
  refine ⟨n, fun m hm => ?_⟩
  exact lp.single_apply_ne (E := fun i => (fixedTotalOccupationHilbert i P hP).E) 2 n (f n) (ne_of_gt hm)

end QG.Scalar.Scattering
