import QG.Scalar.Scattering.AnnularFrames.CellContinuationProjection
import QG.Scalar.Scattering.Collision.Angular.PairHardLeading
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCountMass
import QG.Scalar.BlackHoles.Records.Memory.Tensor
import QG.Boson.Ordinary
import QG.Boson.Motion.Continuity
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Compact physical starting preparations for one fixed Volume I layer. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal NNReal symmDiff ComplexConjugate

namespace QG.Scalar.Scattering.AnnularFrame

open ScalarModel Boson

open private fockSectorCoordinates from QG.Scalar.Scattering.Radial.FockRadialAssembly

variable {c : Constants} {x : Realized c}

private theorem ordered_ae_congr {n : ℕ} {u v : Sector n}
    (h : u =ᵐ[volume] v) (hu : Ordered u) : Ordered v := by
  refine ⟨fun i => (memLp_congr_ae (h.mono fun _ hk => congrFun hk i)).mp (hu.1 i), ?_⟩
  filter_upwards [h, hu.2] with k he hs
  rwa [← he]

private theorem symmetrize_ae_congr_layer {n : ℕ} {u v : Sector n}
    (h : u =ᵐ[volume] v) : symmetrize u =ᵐ[volume] symmetrize v := by
  have hp (σ : Equiv.Perm (Fin n)) : ∀ᵐ k ∂volume, u (k ∘ σ) = v (k ∘ σ) :=
    (shell_perm_preserving σ).quasiMeasurePreserving.ae h
  filter_upwards [ae_all_iff.mpr hp] with k hk
  funext i
  simp only [symmetrize, hk]

/-- Actual raw normal-ordered sector: `Packets.inject` performs the single
Bose symmetrization, in the original Hilbert space with Lebesgue norm. -/
def rawLayerInject (p : Packets x) {n : ℕ} (u : Sector n) : x.H.E :=
  p.inject n (invariant c u)

private theorem rawLayerInject_wave (p : Packets x) {n : ℕ} {u : Sector n}
    (hu : Ordered u) : x.F.wave n (rawLayerInject p u) =ᵐ[volume] symmetrize u :=
  (p.same n _ (ordered_ae_congr (ae_cartesian_invariant c u).symm hu)).trans
    (symmetrize_ae_congr_layer (ae_cartesian_invariant c u))

private theorem rawLayerInject_others (p : Packets x) {m n : ℕ} {u : Sector n}
    (hu : Ordered u) (hm : n ≠ m) : x.F.wave m (rawLayerInject p u) =ᵐ[volume] 0 :=
  p.others n _ (ordered_ae_congr (ae_cartesian_invariant c u).symm hu) m hm

private theorem layer_wave_sub (m : ℕ) (a b : x.H.E) :
    x.F.wave m (a - b) =ᵐ[volume] x.F.wave m a - x.F.wave m b := by
  let S := fockSectorCoordinates x.F
  have he := (S.wave_add m a ((-1 : ℂ) • b)).trans
    (EventuallyEq.rfl.add (S.wave_smul m (-1) b))
  change S.wave m (a - b) =ᵐ[volume] S.wave m a - S.wave m b
  simpa only [neg_smul, one_smul, sub_eq_add_neg] using he

private theorem rawLayerInject_sub_wave (p : Packets x) {m n : ℕ} {u v : Sector n}
    (hu : Ordered u) (hv : Ordered v) :
    x.F.wave m (rawLayerInject p u - rawLayerInject p v) =ᵐ[volume]
      if h : n = m then h ▸ (symmetrize u - symmetrize v) else 0 := by
  by_cases h : n = m
  · subst m
    simpa only [dite_eq_left (show n = n from rfl), dite_true] using (layer_wave_sub n _ _).trans
      ((rawLayerInject_wave p hu).sub (rawLayerInject_wave p hv))
  · simpa only [dite_eq_right h, sub_zero] using (layer_wave_sub m _ _).trans
      ((rawLayerInject_others p hu h).sub (rawLayerInject_others p hv h))

private theorem rawLayerInject_sq_dist (p : Packets x) {n : ℕ} {u v : Sector n}
    (hu : Ordered u) (hv : Ordered v) :
    dist (rawLayerInject p u) (rawLayerInject p v) ^ 2 =
      ∫ k, ∑ j : Spins n, ‖symmetrize u k j - symmetrize v k j‖ ^ 2 := by
  rw [dist_eq_norm]
  let f (m : ℕ) : Sector m := if h : n = m then h ▸ (symmetrize u - symmetrize v) else 0
  have he := (fock_sector_diagonal_hasSum x.F (rawLayerInject p u - rawLayerInject p v)).congr_fun
    (fun m => congrArg Complex.re (sectorInner_congr (rawLayerInject_sub_wave p hu hv)
      (rawLayerInject_sub_wave p hu hv)).symm)
  have hn : HasSum (fun m => (sectorInner (f m) (f m)).re)
      (sectorInner (symmetrize u - symmetrize v) (symmetrize u - symmetrize v)).re := by
    refine (hasSum_ite_eq n _).congr_fun fun m => ?_
    by_cases h : n = m
    · subst m
      simp [f]
    · simp [f, h, Ne.symm h, sectorInner]
  rw [he.unique hn, sectorInner_diag_re]
  rfl

private theorem norm_layer_symmetrize_le {n : ℕ} {u : Sector n} {k : Shell n}
    {C : ℝ} (h : ∀ σ : Equiv.Perm (Fin n), ∀ j, ‖u (k ∘ σ) j‖ ≤ C)
    (j : Spins n) : ‖symmetrize u k j‖ ≤ C := by
  have hfact : 0 < (n.factorial : ℝ) := by positivity
  rw [symmetrize, norm_div, Complex.norm_natCast, div_le_iff₀ hfact]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin n), C := Finset.sum_le_sum fun σ _ => h σ _
    _ = _ := by simp [Fintype.card_perm, mul_comm]

/-- Continuity of the actual Fock injection from pointwise continuous raw
sections in one common bounded support. The support is permutation invariant. -/
theorem rawLayerInject_continuous {Z : Type*} [TopologicalSpace Z] [FirstCountableTopology Z]
    (p : Packets x) {n : ℕ} (w : Z → Sector n) (horder : ∀ z, Ordered (w z))
    {K : Set (Shell n)} (hK : IsCompact K)
    (hperm : ∀ σ : Equiv.Perm (Fin n), ∀ k ∉ K, k ∘ σ ∉ K)
    {C : ℝ} (hbound : ∀ z k j, ‖w z k j‖ ≤ C)
    (hsupport : ∀ z k, k ∉ K → w z k = 0)
    (hcont : ∀ k j, Continuous (fun z => w z k j)) :
    Continuous (fun z => rawLayerInject p (w z)) := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro z
  let g (a : Z) (k : Shell n) := ∑ j : Spins n, ‖symmetrize (w a) k j - symmetrize (w z) k j‖ ^ 2
  let B := (Fintype.card (Spins n) : ℝ) * (C + C) ^ 2
  have hmajor : Integrable (K.indicator fun _ => B) (volume : Measure (Shell n)) :=
    (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.isClosed.measurableSet
  have hmeas (a : Z) : AEStronglyMeasurable (g a) (volume : Measure (Shell n)) := by
    have hsum := Finset.aestronglyMeasurable_sum (s := (Finset.univ : Finset (Spins n)))
      (f := fun j k => ‖symmetrize (w a) k j - symmetrize (w z) k j‖ ^ 2) fun j _ =>
        (((ordered_symmetrize (horder a)).1 j).aestronglyMeasurable.sub
          ((ordered_symmetrize (horder z)).1 j).aestronglyMeasurable).norm.pow 2
    convert hsum using 1
    funext k
    simp only [g, Finset.sum_apply]
  have hg : Tendsto (fun a => ∫ k, g a k) (𝓝 z) (𝓝 (∫ _ : Shell n, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall hmeas) ?_ hmajor ?_
    · apply Eventually.of_forall
      intro a
      apply Eventually.of_forall
      intro k
      have hpos : 0 ≤ g a k := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [Real.norm_of_nonneg hpos]
      by_cases hk : k ∈ K
      · rw [indicator_of_mem hk]
        calc
          _ ≤ ∑ _ : Spins n, (C + C) ^ 2 :=
            Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
              (add_le_add (norm_layer_symmetrize_le (fun σ i => hbound a _ i) j)
                (norm_layer_symmetrize_le (fun σ i => hbound z _ i) j))) _
          _ = _ := by simp [B]
      · rw [indicator_of_notMem hk]
        have hzero (b : Z) (j : Spins n) : symmetrize (w b) k j = 0 := by
          simp [symmetrize, hsupport b _ (hperm _ k hk)]
        simp [g, hzero]
    · apply Eventually.of_forall
      intro k
      have ht (j : Spins n) : Continuous (fun a => symmetrize (w a) k j) := by
        unfold symmetrize
        exact (continuous_finsetSum (Finset.univ : Finset (Equiv.Perm (Fin n)))
          (fun σ _ => hcont (k ∘ σ) (j ∘ σ))).div_const _
      have hf : Continuous (fun a => g a k) :=
        continuous_finsetSum _ fun j _ => (((ht j).sub continuous_const).norm.pow 2)
      have hz : g z k = 0 := by simp [g]
      rw [← hz]
      exact hf.continuousAt
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  simp only [integral_zero] at hg
  have he (a : Z) : ∫ k, g a k = dist (rawLayerInject p (w a)) (rawLayerInject p (w z)) ^ 2 :=
    (rawLayerInject_sq_dist p (horder a) (horder z)).symm
  simp only [he] at hg
  simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using hg.sqrt

section HardLists

variable {ι : Type*} [Fintype ι] {n : ℕ} {count : ι → ℕ}

private def siteSlots (e : (Σ a, Fin (count a)) ≃ Fin n) (a : ι) : Fin (count a) → Fin n :=
  fun j => e ⟨a, j⟩

/-- The Cartesian tensor before Bose averaging, with the fixed-occupation
normalization and each site's translation in wave-number coordinates. -/
def rawTranslatedHardWave (e : (Σ a, Fin (count a)) ≃ Fin n)
    (Y : ι → Space3) (v : ∀ a, Sector (count a)) : Sector n :=
  fun k s =>
    (Real.sqrt ((n.factorial : ℝ) / ∏ a, ((count a).factorial : ℝ)) : ℂ) *
      (∏ a, ∏ j : Fin (count a), Complex.exp
        (-Complex.I * (⟪Y a, k (siteSlots e a j)⟫_ℝ : ℂ))) *
      ∏ a, v a (k ∘ siteSlots e a) (s ∘ siteSlots e a)

private theorem hardBox_compact (n : ℕ) (R : ℝ) :
    IsCompact {k : Shell n | ∀ j, ‖k j‖ ≤ R} := by
  have h := isCompact_univ_pi (fun _ : Fin n => isCompact_closedBall (0 : Space3) R)
  convert h using 1
  ext k
  simp

private theorem rawTranslatedHardWave_support (e : (Σ a, Fin (count a)) ≃ Fin n)
    (Y : ι → Space3) (v : ∀ a, Sector (count a)) {R : ℝ}
    (h : ∀ a k, (¬ ∀ j, ‖k j‖ ≤ R) → v a k = 0) (k : Shell n)
    (hk : ¬ ∀ j, ‖k j‖ ≤ R) : rawTranslatedHardWave e Y v k = 0 := by
  classical
  obtain ⟨i, hi⟩ := not_forall.mp hk
  obtain ⟨⟨a,j⟩, rfl⟩ := e.surjective i
  have hv : v a (k ∘ siteSlots e a) = 0 := h a _ fun ha => hi (ha j)
  funext s
  have hprod : (∏ q, v q (k ∘ siteSlots e q) (s ∘ siteSlots e q)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ a) (by simp [hv])
  simp only [rawTranslatedHardWave, hprod, mul_zero, Pi.zero_apply]

private theorem rawTranslatedHardWave_bound (e : (Σ a, Fin (count a)) ≃ Fin n)
    (Y : ι → Space3) (v : ∀ a, Sector (count a)) {B : ℝ}
    (h : ∀ a k s, ‖v a k s‖ ≤ B) (k : Shell n) (s : Spins n) :
    ‖rawTranslatedHardWave e Y v k s‖ ≤
      Real.sqrt ((n.factorial : ℝ) / ∏ a, ((count a).factorial : ℝ)) * B ^ Fintype.card ι := by
  simp only [rawTranslatedHardWave, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    norm_prod, Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, neg_zero, zero_mul, Real.exp_zero,
    Finset.prod_const_one, mul_one]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  calc
    _ ≤ ∏ _ : ι, B := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun a _ => h a _ _
    _ = _ := by simp

private theorem rawTranslatedHardWave_screen (e : (Σ a, Fin (count a)) ≃ Fin n)
    (Y : ι → Space3) (v : ∀ a, Sector (count a))
    (h : ∀ a k s j, Screen (k j) fun b => v a k (Function.update s j b))
    (k : Shell n) (s : Spins n) (i : Fin n) :
    Screen (k i) fun b => rawTranslatedHardWave e Y v k (Function.update s i b) := by
  classical
  obtain ⟨⟨a,j⟩, rfl⟩ := e.surjective i
  have hSame (b : Component) : Function.update s (e ⟨a,j⟩) b ∘ siteSlots e a =
      Function.update (s ∘ siteSlots e a) j b := by
    funext l
    by_cases hl : l = j
    · subst l
      simp [siteSlots]
    · have hn : e ⟨a,l⟩ ≠ e ⟨a,j⟩ := fun he => hl (by simpa using e.injective he)
      simp [siteSlots, Function.update_of_ne hn, Function.update_of_ne hl]
  have hOther (q : ι) (hq : q ≠ a) (b : Component) :
      Function.update s (e ⟨a,j⟩) b ∘ siteSlots e q = s ∘ siteSlots e q := by
    funext l
    have hn : e ⟨q,l⟩ ≠ e ⟨a,j⟩ := fun he => hq (congrArg Sigma.fst (e.injective he))
    simp [siteSlots, Function.update_of_ne hn]
  let z := (Real.sqrt ((n.factorial : ℝ) / ∏ a, ((count a).factorial : ℝ)) : ℂ) *
    (∏ a, ∏ j : Fin (count a), Complex.exp (-Complex.I * (⟪Y a, k (siteSlots e a j)⟫_ℝ : ℂ))) *
    (∏ q ∈ (Finset.univ : Finset ι).erase a, v q (k ∘ siteSlots e q) (s ∘ siteSlots e q))
  have he : (fun b => rawTranslatedHardWave e Y v k (Function.update s (e ⟨a,j⟩) b)) =
      z • (fun b => v a (k ∘ siteSlots e a) (Function.update (s ∘ siteSlots e a) j b)) := by
    funext b
    unfold rawTranslatedHardWave
    rw [← Finset.mul_prod_erase (Finset.univ : Finset ι)
      (fun q => v q (k ∘ siteSlots e q) (Function.update s (e ⟨a,j⟩) b ∘ siteSlots e q))
      (Finset.mem_univ a), hSame]
    have hP : (∏ q ∈ (Finset.univ : Finset ι).erase a,
        v q (k ∘ siteSlots e q) (Function.update s (e ⟨a,j⟩) b ∘ siteSlots e q)) =
        ∏ q ∈ (Finset.univ : Finset ι).erase a,
          v q (k ∘ siteSlots e q) (s ∘ siteSlots e q) := by
      apply Finset.prod_congr rfl
      intro q hq
      rw [hOther q (Finset.mem_erase.mp hq).1]
    rw [hP]
    simp only [Pi.smul_apply, smul_eq_mul, z]
    ac_rfl
  rw [he]
  exact screen_smul z (h a (k ∘ siteSlots e a) (s ∘ siteSlots e a) j)

/-- Uniformly bounded hard profiles in a common finite momentum box, translated
over a compact set of layer parameters, have a compact image. Profiles may
be entangled across the legs at a site. -/
theorem rawTranslatedHardList_compact {Z : Type*} [TopologicalSpace Z] [FirstCountableTopology Z]
    (p : Packets x) (e : (Σ a, Fin (count a)) ≃ Fin n) {Q : Set Z} (hQ : IsCompact Q)
    (Y : Z → ι → Space3) (hY : ∀ a, Continuous (fun z => Y z a))
    (v : Z → ∀ a, Sector (count a)) {R B : ℝ}
    (hbound : ∀ z a k s, ‖v z a k s‖ ≤ B)
    (hsupport : ∀ z a k, (¬ ∀ j, ‖k j‖ ≤ R) → v z a k = 0)
    (hscreen : ∀ z a k s j, Screen (k j) fun b => v z a k (Function.update s j b))
    (hpacket : ∀ z a s, Measurable (fun k => v z a k s))
    (hcont : ∀ a k s, Continuous (fun z => v z a k s)) :
    IsCompact ((fun z => rawLayerInject p (rawTranslatedHardWave e (Y z) (v z))) '' Q) := by
  classical
  let K : Set (Shell n) := {k | ∀ j, ‖k j‖ ≤ R}
  have hK : IsCompact K := hardBox_compact n R
  have hsupport' (z : Z) (k : Shell n) : k ∉ K → rawTranslatedHardWave e (Y z) (v z) k = 0 :=
    rawTranslatedHardWave_support e _ _ (hsupport z) k
  have hbound' (z : Z) (k : Shell n) (s : Spins n) :=
    rawTranslatedHardWave_bound e (Y z) (v z) (hbound z) k s
  have hmomentum (z : Z) (s : Spins n) : Measurable (fun k => rawTranslatedHardWave e (Y z) (v z) k s) := by
    unfold rawTranslatedHardWave
    apply Measurable.mul
    · apply Measurable.mul measurable_const
      apply Finset.measurable_prod
      intro a _
      apply Finset.measurable_prod
      intro j _
      have hk : Continuous (fun k : Shell n => k (siteSlots e a j)) := continuous_apply _
      exact (show Continuous (fun k : Shell n => Complex.exp
        (-Complex.I * (⟪Y z a, k (siteSlots e a j)⟫_ℝ : ℂ))) by fun_prop).measurable
    · exact Finset.measurable_prod _ fun a _ =>
        (hpacket z a (s ∘ siteSlots e a)).comp
          (Measurable.of_eval fun j => measurable_pi_apply (siteSlots e a j))
  have horder (z : Z) : Ordered (rawTranslatedHardWave e (Y z) (v z)) := by
    refine ⟨fun s => ?_, Eventually.of_forall fun k s j => rawTranslatedHardWave_screen e _ _ (hscreen z) k s j⟩
    let w := fun k => rawTranslatedHardWave e (Y z) (v z) k s
    have hw : K.indicator w = w := by
      funext k
      by_cases hk : k ∈ K
      · simp [hk]
      · simp [hk, w, hsupport' z k hk]
    change MemLp w 2 volume
    rw [← hw, memLp_indicator_iff_restrict hK.isClosed.measurableSet.nullMeasurableSet]
    let : IsFiniteMeasure ((volume : Measure (Shell n)).restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    exact (memLp_top_of_bound (hmomentum z s).aestronglyMeasurable _
      (Eventually.of_forall fun k => hbound' z k s)).mono_exponent le_top
  apply hQ.image
  apply rawLayerInject_continuous p _ horder hK (fun σ k hk h => hk fun j => by
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h (σ.symm j)) hbound' hsupport'
  intro k s
  unfold rawTranslatedHardWave
  apply Continuous.mul
  · apply Continuous.mul continuous_const
    apply continuous_finsetProd
    intro a _
    apply continuous_finsetProd
    intro j _
    have h : Continuous (fun z => Y z a) := hY a
    fun_prop
  · exact continuous_finsetProd _ fun a _ => hcont a _ _

private def hardBox (m : ℕ) (R : ℝ) : Set (Shell m) := {k | ∀ j, ‖k j‖ ≤ R}

open BoundedContinuousFunction

private def boundedHardProfiles (m : ℕ) (R B : ℝ) (D : ℝ≥0) :
    Set (hardBox m R →ᵇ (Spins m → ℂ)) :=
  {f | (∀ k, ‖f k‖ ≤ B) ∧ (∀ k l, dist (f k) (f l) ≤ D * dist k l) ∧
    ∀ k s j, Screen (k.val j) (fun b => f k (Function.update s j b))}

private theorem boundedHardProfiles_compact (m : ℕ) (R B : ℝ) (D : ℝ≥0) :
    IsCompact (boundedHardProfiles m R B D) := by
  classical
  let : CompactSpace (hardBox m R) := isCompact_iff_compactSpace.mp (hardBox_compact m R)
  have hEval (k : hardBox m R) := (lipschitz_eval_const (β := Spins m → ℂ) k).continuous
  have hClosed : IsClosed (boundedHardProfiles m R B D) := by
    simp only [boundedHardProfiles, Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_iInter fun k => isClosed_le (hEval k).norm continuous_const).inter
      ((isClosed_iInter fun k => isClosed_iInter fun l =>
        isClosed_le ((hEval k).dist (hEval l)) continuous_const).inter ?_)
    exact isClosed_iInter fun k => isClosed_iInter fun s => isClosed_iInter fun j =>
      (frame_screen_closed (k.val j)).preimage
        (continuous_pi fun b => (continuous_apply (Function.update s j b)).comp (hEval k))
  refine arzela_ascoli₂ (Metric.closedBall 0 B) (isCompact_closedBall _ _) _ hClosed ?_ ?_
  · intro f k hf
    simpa only [Metric.mem_closedBall, dist_zero_right] using hf.1 k
  · apply (Metric.uniformEquicontinuous_of_continuity_modulus (fun r : ℝ => (D : ℝ) * r) ?_ _ ?_).equicontinuous
    · simpa only [mul_zero, id_eq] using tendsto_const_nhds.mul
        (tendsto_id : Tendsto (fun r : ℝ => r) (𝓝 0) (𝓝 0))
    · intro k l f
      exact f.property.2.1 k l

/-- At fixed site occupations the raw translated list has compact closure
from just the zeroth and first uniform derivative bounds on the smooth
profiles. Each translation ranges in its own fixed ball. -/
theorem rawTranslatedHardList_compactClosure_of_fderiv
    (p : Packets x) (e : (Σ a, Fin (count a)) ≃ Fin n)
    (R B P : ℝ) (hB : 0 ≤ B) (D : ℝ≥0) :
    IsCompact (closure {u | ∃ (Y : ι → Space3) (v : ∀ a, Sector (count a)),
      (∀ a, ‖Y a‖ ≤ P) ∧ (∀ a k s, ‖v a k s‖ ≤ B) ∧
      (∀ a k, (¬ ∀ j, ‖k j‖ ≤ R) → v a k = 0) ∧
      (∀ a k s j, Screen (k j) fun b => v a k (Function.update s j b)) ∧
      (∀ a, Differentiable ℝ (v a)) ∧ (∀ a k, ‖fderiv ℝ (v a) k‖₊ ≤ D) ∧
      rawLayerInject p (rawTranslatedHardWave e Y v) = u}) := by
  classical
  let Z := (ι → Metric.closedBall (0 : Space3) P) ×
    (∀ a, boundedHardProfiles (count a) R B D)
  let : CompactSpace (Metric.closedBall (0 : Space3) P) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let (a : ι) : CompactSpace (boundedHardProfiles (count a) R B D) :=
    isCompact_iff_compactSpace.mp (boundedHardProfiles_compact (count a) R B D)
  let Y (z : Z) (a : ι) : Space3 := z.1 a
  let v (z : Z) (a : ι) : Sector (count a) :=
    Function.extend Subtype.val (z.2 a).val 0
  have hOn (z : Z) (a : ι) (k : hardBox (count a) R) : v z a k.val = (z.2 a).val k :=
    Subtype.val_injective.extend_apply _ _ _
  have hOff (z : Z) (a : ι) (k : Shell (count a)) (hk : k ∉ hardBox (count a) R) : v z a k = 0 :=
    Function.extend_apply' _ _ _ (fun ⟨l, hl⟩ => hk (hl ▸ l.property))
  have hcompact := rawTranslatedHardList_compact p e (Q := (univ : Set Z)) isCompact_univ Y
    (fun a => continuous_subtype_val.comp ((continuous_apply a).comp continuous_fst)) v
    (R := R) (B := B) (fun z a k s => ?_) hOff (fun z a k s j => ?_) (fun z a s => ?_)
    (fun a k s => ?_)
  rotate_left
  · by_cases hk : k ∈ hardBox (count a) R
    · rw [hOn z a ⟨k, hk⟩]
      exact (norm_le_pi_norm _ _).trans ((z.2 a).property.1 ⟨k, hk⟩)
    · simpa [hOff z a k hk] using hB
  · by_cases hk : k ∈ hardBox (count a) R
    · rw [hOn z a ⟨k, hk⟩]
      exact (z.2 a).property.2.2 ⟨k, hk⟩ s j
    · simp [hOff z a k hk, Screen]
  · exact (measurable_pi_apply s).comp
      ((MeasurableEmbedding.subtype_coe ((hardBox_compact (count a) R).isClosed.measurableSet)).measurable_extend
        (z.2 a).val.continuous.measurable measurable_const)
  · by_cases hk : k ∈ hardBox (count a) R
    · simp only [hOn _ _ (⟨k, hk⟩ : hardBox (count a) R)]
      exact (continuous_apply s).comp ((lipschitz_eval_const (⟨k, hk⟩ : hardBox (count a) R)).continuous.comp
        (continuous_subtype_val.comp ((continuous_apply a).comp continuous_snd)))
    · simp only [hOff _ _ _ hk, Pi.zero_apply]
      exact continuous_const
  refine hcompact.of_isClosed_subset isClosed_closure (closure_minimal ?_ hcompact.isClosed)
  rintro _ ⟨Y₀, v₀, hY₀, hbound, hsupport, hscreen, hd, hD, rfl⟩
  have hNorm (a : ι) (k : Shell (count a)) : ‖v₀ a k‖ ≤ B :=
    (pi_norm_le_iff_of_nonneg hB).mpr (hbound a k)
  let f (a : ι) : hardBox (count a) R →ᵇ (Spins (count a) → ℂ) :=
    ofNormedAddCommGroup (v₀ a ∘ Subtype.val) ((hd a).continuous.comp continuous_subtype_val)
      B (fun k => hNorm a k)
  have hf (a : ι) : f a ∈ boundedHardProfiles (count a) R B D :=
    ⟨fun k => hNorm a k, fun k l => by
      change dist (v₀ a k.val) (v₀ a l.val) ≤ D * dist k.val l.val
      exact (lipschitzWith_of_nnnorm_fderiv_le (hd a) (hD a)).dist_le_mul _ _,
      fun k => hscreen a k⟩
  let z : Z := ⟨fun a => ⟨Y₀ a, by simpa using hY₀ a⟩, fun a => ⟨f a, hf a⟩⟩
  have he : v z = v₀ := by
    funext a k
    by_cases hk : k ∈ hardBox (count a) R
    · exact hOn z a ⟨k, hk⟩
    · rw [hOff z a k hk, hsupport a k hk]
  refine ⟨z, mem_univ z, ?_⟩
  change rawLayerInject p (rawTranslatedHardWave e (Y z) (v z)) = _
  rw [he]

end HardLists

section BandCuts

private def radialLayerBand (soft : Bool) (r : ℝ) : Set Space3 :=
  if soft then {k | ‖k‖ < r} else {k | r ≤ ‖k‖}

private theorem radialLayerBand_measurable (soft : Bool) (r : ℝ) :
    MeasurableSet (radialLayerBand soft r) := by
  cases soft
  · exact measurableSet_le measurable_const continuous_norm.measurable
  · exact measurableSet_lt continuous_norm.measurable measurable_const

private theorem radialLayerBand_eventually (soft : Bool) {k : Space3} {r : ℝ} (hk : ‖k‖ ≠ r) :
    ∀ᶠ t in 𝓝 r, k ∈ radialLayerBand soft t ↔ k ∈ radialLayerBand soft r := by
  rcases lt_or_gt_of_ne hk with h | h
  · filter_upwards [Ioi_mem_nhds h] with t ht
    have ht' : ‖k‖ < t := ht
    cases soft <;> simp [radialLayerBand, h, ht', h.not_ge, ht'.not_ge]
  · filter_upwards [Iio_mem_nhds h] with t ht
    have ht' : t < ‖k‖ := ht
    cases soft <;> simp [radialLayerBand, h.not_gt, ht'.not_gt, h.le, ht'.le]

private theorem norm_ne_ae_onShell (n : ℕ) (r : ℝ) :
    ∀ᵐ k : Shell n ∂volume, ∀ j, ‖k j‖ ≠ r := by
  rw [ae_all_iff]
  intro j
  have hn : ∀ᵐ k : Space3 ∂volume, ‖k‖ ≠ r := by
    rw [ae_iff]
    simpa only [not_not, Metric.sphere, dist_zero_right] using
      (Measure.addHaar_sphere (volume : Measure Space3) 0 r)
  exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure Space3)) j).ae hn

/-- Physical occupation projection for either side of the moving split
at wave-number radius `r`. The zero-occupation cut in the complementary
band retains the corresponding Fock factor, including vacuum. -/
def physicalLayerBandCount (x : Realized c) (soft : Bool) (r : ℝ) (p : ℕ) : Op x.H :=
  (trialActiveCountSpectrum x.F (radialLayerBand_measurable soft r)).P {p}

private theorem physicalLayerBandEvent_eventually (soft : Bool) (n p : ℕ) {r : ℝ} {k : Shell n}
    (hk : ∀ j, ‖k j‖ ≠ r) :
    ∀ᶠ t in 𝓝 r, k ∈ trialActiveCountEvent (radialLayerBand soft t) n p ↔
      k ∈ trialActiveCountEvent (radialLayerBand soft r) n p := by
  have h := Filter.eventually_all.mpr (fun j => radialLayerBand_eventually soft (hk j))
  filter_upwards [h] with t ht
  have he : trialActiveLegs (radialLayerBand soft t) k = trialActiveLegs (radialLayerBand soft r) k := by
    ext j
    simpa [trialActiveLegs] using ht j
  simp only [trialActiveCountEvent, mem_ofPred_eq, he]

/-- Strong continuity of the exact sharp band counts through moving radii.
Lebesgue-null spheres give the almost-everywhere limit at each number, and
the original Fock norm supplies the summable domination over the counts. -/
theorem physicalLayerBandCount_strong (x : Realized c) (soft : Bool) (p : ℕ) (v : x.H.E) :
    Continuous (fun r : ℝ => physicalLayerBandCount x soft r p v) := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro r
  let u (t : ℝ) := physicalLayerBandCount x soft t p v
  let A (t : ℝ) (n : ℕ) := trialActiveCountEvent (radialLayerBand soft t) n p
  let d (n : ℕ) (k : Shell n) := ∑ i : Spins n, ‖x.F.wave n v k i‖ ^ 2
  let g (t : ℝ) (n : ℕ) (k : Shell n) := (A t n ∆ A r n).indicator (d n) k
  have hA (t : ℝ) (n : ℕ) : MeasurableSet (A t n) :=
    trialActiveCountEvent_measurable (radialLayerBand_measurable soft t) n p
  have hInt (n : ℕ) : Integrable (d n) volume := sectorMass_integrable (x.F.valid n v)
  have hbound (t : ℝ) (n : ℕ) (k : Shell n) : ‖g t n k‖ ≤ d n k := by
    have hd : 0 ≤ d n k := Finset.sum_nonneg fun _ _ => sq_nonneg _
    by_cases hk : k ∈ A t n ∆ A r n <;> simp [g, hk, abs_of_nonneg hd, hd]
  have hEq (t : ℝ) (n : ℕ) :
      (sectorInner (x.F.wave n (u t - u r)) (x.F.wave n (u t - u r))).re = ∫ k, g t n k := by
    have hw (s : ℝ) := trialActiveCountSpectrum_wave x.F (radialLayerBand_measurable soft s) n p v
    rw [sectorInner_diag_re]
    apply integral_congr_ae
    filter_upwards [layer_wave_sub n (u t) (u r), hw t, hw r] with k hsub ht hr
    change x.F.wave n (u t) k = (A t n).indicator (x.F.wave n v) k at ht
    change x.F.wave n (u r) k = (A r n).indicator (x.F.wave n v) k at hr
    rw [hsub, Pi.sub_apply, ht, hr]
    by_cases h₁ : k ∈ A t n <;> by_cases h₂ : k ∈ A r n <;>
      simp [g, d, Set.mem_symmDiff, h₁, h₂]
  have hLim (n : ℕ) : Tendsto (fun t => ∫ k, g t n k) (𝓝 r) (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : Shell n, (0 : ℝ) from (integral_zero _ _).symm]
    refine tendsto_integral_filter_of_dominated_convergence (d n)
      (.of_forall fun t => ((hInt n).indicator ((hA t n).symmDiff (hA r n))).aestronglyMeasurable)
      (.of_forall fun t => .of_forall (hbound t n)) (hInt n) ?_
    filter_upwards [norm_ne_ae_onShell n r] with k hk
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [physicalLayerBandEvent_eventually soft n p hk] with t ht
    have hz : k ∉ A t n ∆ A r n := by
      change k ∈ A t n ↔ k ∈ A r n at ht
      by_cases h : k ∈ A r n <;> simp [Set.mem_symmDiff, h, ht]
    simp [g, hz]
  have hSum := tendsto_tsum_of_dominated_convergence (fock_sector_diagonal_hasSum x.F v).summable hLim
    (Eventually.of_forall fun t n => by
      rw [sectorInner_diag_re]
      exact (norm_integral_le_integral_norm _).trans
        (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          (hInt n) (Eventually.of_forall (hbound t n))))
  have hnorm (t : ℝ) : (∑' n, ∫ k, g t n k) = dist (u t) (u r) ^ 2 := by
    simp_rw [← hEq]
    rw [(fock_sector_diagonal_hasSum x.F (u t - u r)).tsum_eq, dist_eq_norm]
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  change Tendsto (fun t => dist (u t) (u r)) _ _
  simp only [hnorm, tsum_zero] at hSum
  simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using hSum.sqrt

end BandCuts

section BandJoin

open QG.Recognition QG.Witness QG.Scalar.Records

private def coherentSpan {I : Type} (g : I → x.H.E) : Submodule ℂ x.H.E :=
  (Submodule.span ℂ (range g)).topologicalClosure

private instance {I : Type} (g : I → x.H.E) : CompleteSpace (coherentSpan g) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

private abbrev coherentHilbert {I : Type} (g : I → x.H.E) : Hilbert where
  E := coherentSpan g
  complete := inferInstance

private def coherentColumn {I : Type} (g : I → x.H.E) (i : I) : (coherentHilbert g).E :=
  ⟨g i, Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self i))⟩

private theorem coherentColumn_total {I : Type} (g : I → x.H.E) : Total (coherentColumn g) := by
  rw [totalSpan]
  intro v
  rw [closure_subtype]
  change (v : x.H.E) ∈ closure (((coherentSpan g).subtype) ''
    (Submodule.span ℂ (range (coherentColumn g)) : Set (coherentSpan g)))
  rw [← Submodule.map_coe, Submodule.map_span, ← range_comp]
  exact v.property

private theorem layerFock_coherent_total (x : Realized c) :
    Total (fun f : {f : Amp // Amplitude f} => x.F.expVec f) := by
  rw [totalSpan]
  apply x.F.total.mono
  apply Submodule.span_mono
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨⟨f, hf⟩, rfl⟩

private theorem layerFock_exp_pair (x : Realized c) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    ⟪x.F.expVec f, x.F.expVec g⟫_ℂ = Complex.exp (pairAmp f g) :=
  (x.F.inner _ _).unique ((exponential_sum f g).congr_fun fun n =>
    sectorInner_congr (x.F.exponential f hf n) (x.F.exponential g hg n))

private theorem map_mem_of_coherent_total {H K : Hilbert} {I : Type} {u : I → H.E}
    (hu : Total u) (T : Between H K) (S : Submodule ℂ K.E)
    (hS : IsClosed (S : Set K.E)) (h : ∀ i, T (u i) ∈ S) (z : H.E) : T z ∈ S := by
  have hSpan : Submodule.span ℂ (range u) ≤ S.comap T.toLinearMap :=
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact h i)
  exact closure_minimal hSpan (hS.preimage T.continuous) ((totalSpan _).mp hu z)

private theorem coherent_pair_total {H K L : Hilbert} {I J : Type} (D : Split H K L)
    {u : I → H.E} {v : J → K.E} (hu : Total u) (hv : Total v) :
    Total (fun p : I × J => D.pair (u p.1) (v p.2)) := by
  rw [totalSpan]
  let S := Submodule.span ℂ (range fun p : I × J => D.pair (u p.1) (v p.2))
  have hs : Submodule.span ℂ {w | ∃ x y, w = D.pair x y} ≤ S.topologicalClosure := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, b, rfl⟩
    refine map_mem_of_coherent_total hv (pairWith (swapLegs D) a) S.topologicalClosure
      S.isClosed_topologicalClosure (fun j => ?_) b
    exact map_mem_of_coherent_total hu (pairWith D (v j)) S.topologicalClosure
      S.isClosed_topologicalClosure (fun i =>
        S.le_topologicalClosure (Submodule.subset_span (mem_range_self (i,j)))) a
  intro z
  exact closure_minimal hs S.isClosed_topologicalClosure (D.full z)

/-- One-particle multiplier for the chosen side of the sharp radial split. -/
def layerBandAmp (soft : Bool) (r : ℝ) (f : Amp) : Amp :=
  (radialLayerBand soft r).indicator f

private theorem layerBandAmp_valid (soft : Bool) (r : ℝ) {f : Amp} (hf : Amplitude f) :
    Amplitude (layerBandAmp soft r f) := by
  refine ⟨fun i => ?_, ?_⟩
  · convert (hf.1 i).indicator (radialLayerBand_measurable soft r).nullMeasurableSet using 1
    funext k
    by_cases hk : k ∈ radialLayerBand soft r <;> simp [layerBandAmp, hk]
  · filter_upwards [hf.2] with k hk
    by_cases h : k ∈ radialLayerBand soft r
    · simpa [layerBandAmp, h] using hk
    · simp [layerBandAmp, h, Screen]

private theorem radialLayerBand_false (r : ℝ) : radialLayerBand false r = (radialLayerBand true r)ᶜ := by
  ext k
  simp [radialLayerBand]

private theorem layerBandAmp_add (r : ℝ) (f g : Amp) (soft : Bool) :
    layerBandAmp soft r (layerBandAmp true r f + layerBandAmp false r g) =
      if soft then layerBandAmp true r f else layerBandAmp false r g := by
  funext k
  rw [show layerBandAmp false r g = (radialLayerBand true r)ᶜ.indicator g from by
    rw [layerBandAmp, radialLayerBand_false]]
  cases soft <;> by_cases hk : k ∈ radialLayerBand true r <;>
    simp [layerBandAmp, radialLayerBand_false, hk]

private theorem layerBandPair_split (r : ℝ) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    pairAmp f g = pairAmp (layerBandAmp true r f) (layerBandAmp true r g) +
      pairAmp (layerBandAmp false r f) (layerBandAmp false r g) := by
  have he (soft : Bool) : pairAmp (layerBandAmp soft r f) (layerBandAmp soft r g) =
      ∫ k in radialLayerBand soft r, ∑ i, conj (f k i) * g k i := by
    rw [← integral_indicator (radialLayerBand_measurable soft r)]
    unfold pairAmp
    apply integral_congr_ae
    exact Eventually.of_forall fun k => by
      by_cases h : k ∈ radialLayerBand soft r <;> simp [layerBandAmp, h]
  rw [he true, he false, radialLayerBand_false, integral_add_compl (radialLayerBand_measurable true r)]
  · rfl
  · exact integrable_finsetSum _ fun i _ => (hf.1 i).star.integrable_mul (hg.1 i)

private def layerBandKept (x : Realized c) (soft : Bool) (r : ℝ) : Op x.H :=
  physicalLayerBandCount x (!soft) r 0

private theorem layerBandKept_coherent (x : Realized c) (soft : Bool) (r : ℝ) {f : Amp}
    (hf : Amplitude f) :
    layerBandKept x soft r (x.F.expVec f) = x.F.expVec (layerBandAmp soft r f) := by
  classical
  apply wave_extensionality x.F
  intro n
  have hw := trialActiveCountSpectrum_wave x.F (radialLayerBand_measurable (!soft) r) n 0 (x.F.expVec f)
  filter_upwards [hw, x.F.exponential f hf n,
    x.F.exponential (layerBandAmp soft r f) (layerBandAmp_valid soft r hf) n] with k hk he hg
  change x.F.wave n (layerBandKept x soft r (x.F.expVec f)) k = _ at hk
  rw [hk, hg]
  have hc (z : Space3) : z ∉ radialLayerBand (!soft) r ↔ z ∈ radialLayerBand soft r := by
    cases soft <;> simp [radialLayerBand_false]
  by_cases h : k ∈ trialActiveCountEvent (radialLayerBand (!soft) r) n 0
  · rw [indicator_of_mem h, he]
    have hAll (j : Fin n) : k j ∈ radialLayerBand soft r := by
      apply (hc _).mp
      intro hj
      have hempty := Finset.card_eq_zero.mp h
      have hj' : j ∈ trialActiveLegs (radialLayerBand (!soft) r) k := by simpa [trialActiveLegs] using hj
      rw [hempty] at hj'
      exact Finset.notMem_empty _ hj'
    funext i
    simp only [exponentialSector, layerBandAmp, indicator_of_mem (hAll _)]
  · rw [indicator_of_notMem h]
    obtain ⟨j, hj⟩ : (trialActiveLegs (radialLayerBand (!soft) r) k).Nonempty :=
      Finset.card_pos.mp (Nat.pos_of_ne_zero h)
    have hj' : k j ∉ radialLayerBand soft r := fun hs =>
      (hc _).mpr hs (by simpa [trialActiveLegs] using hj)
    funext i
    have hProd : (∏ l, layerBandAmp soft r f (k l) (i l)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [layerBandAmp, hj']
    simp [exponentialSector, hProd]

private def layerBandExp (x : Realized c) (soft : Bool) (r : ℝ) (f : {f : Amp // Amplitude f}) : x.H.E :=
  x.F.expVec (layerBandAmp soft r f)

private abbrev layerBandHilbert (x : Realized c) (soft : Bool) (r : ℝ) : Hilbert :=
  coherentHilbert (layerBandExp x soft r)

private theorem physicalLayerBandSplit_exists (x : Realized c) (r : ℝ) :
    ∃ J : Split (layerBandHilbert x true r) (layerBandHilbert x false r) x.H,
      ∀ f g : {f : Amp // Amplitude f},
        J.pair (coherentColumn (layerBandExp x true r) f)
          (coherentColumn (layerBandExp x false r) g) =
            x.F.expVec (layerBandAmp true r f + layerBandAmp false r g) := by
  obtain ⟨B, ⟨D⟩⟩ := hasSplit (layerBandHilbert x true r) (layerBandHilbert x false r)
  let w (f : {f : Amp // Amplitude f}) := D.pair
    (coherentColumn (layerBandExp x true r) f) (coherentColumn (layerBandExp x false r) f)
  have hTotal : Total w := by
    apply (totalSpan _).mpr
    refine ((totalSpan _).mp (coherent_pair_total D (coherentColumn_total _) (coherentColumn_total _))).mono ?_
    apply Submodule.span_mono
    rintro _ ⟨⟨f, g⟩, rfl⟩
    let a := layerBandAmp true r f + layerBandAmp false r g
    have ha := amplitude_add (layerBandAmp_valid true r f.property) (layerBandAmp_valid false r g.property)
    refine ⟨⟨a, ha⟩, congrArg₂ D.pair ?_ ?_⟩
    · apply Subtype.ext
      exact congrArg x.F.expVec (by simpa only [ite_true] using layerBandAmp_add r f g true)
    · apply Subtype.ext
      exact congrArg x.F.expVec (by simpa only [Bool.false_eq_true, ite_false] using layerBandAmp_add r f g false)
  have hGram : Matrix.gram ℂ (fun f : {f : Amp // Amplitude f} => x.F.expVec f) = Matrix.gram ℂ w := by
    ext f g
    simp only [Matrix.gram_apply, w, D.inner]
    change ⟪x.F.expVec f, x.F.expVec g⟫_ℂ =
      ⟪x.F.expVec (layerBandAmp true r f), x.F.expVec (layerBandAmp true r g)⟫_ℂ *
      ⟪x.F.expVec (layerBandAmp false r f), x.F.expVec (layerBandAmp false r g)⟫_ℂ
    rw [layerFock_exp_pair _ f.property g.property,
      layerFock_exp_pair _ (layerBandAmp_valid true r f.property) (layerBandAmp_valid true r g.property),
      layerFock_exp_pair _ (layerBandAmp_valid false r f.property) (layerBandAmp_valid false r g.property),
      ← Complex.exp_add, ← layerBandPair_split r f.property g.property]
  obtain ⟨U, hU⟩ := totalEquiv (layerFock_coherent_total x) hTotal hGram
  refine ⟨transportSplit D U, fun f g => ?_⟩
  let a := layerBandAmp true r f + layerBandAmp false r g
  have ha := amplitude_add (layerBandAmp_valid true r f.property) (layerBandAmp_valid false r g.property)
  apply U.injective
  change U (U.symm (D.pair _ _)) = U (x.F.expVec a)
  rw [U.apply_symm_apply, show U (x.F.expVec a) = w ⟨a, ha⟩ from hU ⟨a, ha⟩]
  apply congrArg₂ D.pair <;> apply Subtype.ext
  · exact congrArg x.F.expVec (by simpa only [ite_true] using (layerBandAmp_add r f g true).symm)
  · exact congrArg x.F.expVec (by simpa only [Bool.false_eq_true, ite_false] using (layerBandAmp_add r f g false).symm)

private def physicalLayerBandSplit (x : Realized c) (r : ℝ) :
    Split (layerBandHilbert x true r) (layerBandHilbert x false r) x.H :=
  (physicalLayerBandSplit_exists x r).choose

private theorem layerBandKept_mem (x : Realized c) (soft : Bool) (r : ℝ) (v : x.H.E) :
    layerBandKept x soft r v ∈ coherentSpan (layerBandExp x soft r) := by
  refine map_mem_of_coherent_total (layerFock_coherent_total x) (layerBandKept x soft r)
    _ (Submodule.isClosed_topologicalClosure _) (fun f => ?_) v
  rw [layerBandKept_coherent x soft r f.property]
  exact (coherentColumn (layerBandExp x soft r) f).property

private def layerBandColumn (x : Realized c) (soft : Bool) (r : ℝ) :
    Between x.H (layerBandHilbert x soft r) :=
  (layerBandKept x soft r).codRestrict _ (layerBandKept_mem x soft r)

/-- Join the soft and hard parts by the canonical physical Bose tensor
factorization for the sharp cut at radius `r`. -/
def physicalLayerJoin (x : Realized c) (r : ℝ) (v w : x.H.E) : x.H.E :=
  (physicalLayerBandSplit x r).pair (layerBandColumn x true r v) (layerBandColumn x false r w)

/-- The join is characterized on the total family of exponential vectors. -/
theorem physicalLayerJoin_coherent (x : Realized c) (r : ℝ) (f g : {f : Amp // Amplitude f}) :
    physicalLayerJoin x r (x.F.expVec f) (x.F.expVec g) =
      x.F.expVec (layerBandAmp true r f + layerBandAmp false r g) := by
  have he (soft : Bool) (a : {f : Amp // Amplitude f}) :
      layerBandColumn x soft r (x.F.expVec a) = coherentColumn (layerBandExp x soft r) a :=
    Subtype.ext (layerBandKept_coherent x soft r a.property)
  rw [physicalLayerJoin, he true f, he false g]
  exact (physicalLayerBandSplit_exists x r).choose_spec f g

private theorem layerBandAmp_continuous (soft : Bool) {f : Amp} (hf : Amplitude f) :
    Continuous (fun r : ℝ => ampLp (layerBandAmp soft r f)) := by
  apply continuous_iff_continuousAt.mpr
  intro r
  have hu (t : ℝ) := layerBandAmp_valid soft t hf
  apply (ampLp_tendsto hu (hu r)).mpr
  let w (t : ℝ) := layerBandAmp soft t f - layerBandAmp soft r f
  let d (k : Space3) := ∑ i : Component, ‖f k i‖ ^ 2
  let g (t : ℝ) (k : Space3) := ∑ i : Component, ‖w t k i‖ ^ 2
  have hD : Integrable d volume := integrable_finsetSum _ fun i _ => (hf.1 i).integrable_norm_pow (by decide)
  have hMeas (t : ℝ) : AEStronglyMeasurable (g t) volume :=
    (integrable_finsetSum _ fun i _ => ((amplitude_sub (hu t) (hu r)).1 i).integrable_norm_pow
      (by decide)).aestronglyMeasurable
  have hT : Tendsto (fun t => ∫ k, g t k) (𝓝 r) (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : Space3, (0 : ℝ) from (integral_zero _ _).symm]
    refine tendsto_integral_filter_of_dominated_convergence d (.of_forall hMeas) ?_ hD ?_
    · refine .of_forall fun t => .of_forall fun k => ?_
      have hd : 0 ≤ d k := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hd' : ‖(∑ i : Component, ‖f k i‖ ^ 2 : ℝ)‖ ≤ d k := by
        change ‖d k‖ ≤ d k
        rw [Real.norm_of_nonneg hd]
      by_cases ht : k ∈ radialLayerBand soft t
      · by_cases hr : k ∈ radialLayerBand soft r
        · simpa [g, w, layerBandAmp, ht, hr] using hd
        · simpa [g, w, layerBandAmp, ht, hr] using hd'
      · by_cases hr : k ∈ radialLayerBand soft r
        · simpa [g, w, layerBandAmp, ht, hr] using hd'
        · simpa [g, w, layerBandAmp, ht, hr] using hd
    · have hn : ∀ᵐ k : Space3 ∂volume, ‖k‖ ≠ r := by
        rw [ae_iff]
        simpa only [not_not, Metric.sphere, dist_zero_right] using
          (Measure.addHaar_sphere (volume : Measure Space3) 0 r)
      filter_upwards [hn] with k hk
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [radialLayerBand_eventually soft hk] with t ht
      by_cases h : k ∈ radialLayerBand soft r <;> simp [g, w, layerBandAmp, h, ht]
  have hNorm (t : ℝ) : normAmp (w t) = Real.sqrt (∫ k, g t k) := by
    simp only [normAmp, pairAmp, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum,
      integral_complex_ofReal, Complex.ofReal_re, g]
  simpa only [← hNorm, Real.sqrt_zero, w] using hT.sqrt

private def layerJoinLeft (x : Realized c) (r : ℝ) (w : x.H.E) : Op x.H :=
  (pairWith (physicalLayerBandSplit x r) (layerBandColumn x false r w)).comp (layerBandColumn x true r)

private def layerJoinRight (x : Realized c) (r : ℝ) (v : x.H.E) : Op x.H :=
  (pairWith (swapLegs (physicalLayerBandSplit x r)) (layerBandColumn x true r v)).comp (layerBandColumn x false r)

theorem physicalLayerJoin_norm (x : Realized c) (r : ℝ) (v w : x.H.E) :
    ‖physicalLayerJoin x r v w‖ =
      ‖physicalLayerBandCount x false r 0 v‖ * ‖physicalLayerBandCount x true r 0 w‖ := by
  rw [physicalLayerJoin, pairNorm]
  rfl

private theorem physicalLayerJoin_norm_le (x : Realized c) (r : ℝ) (v w : x.H.E) :
    ‖physicalLayerJoin x r v w‖ ≤ ‖v‖ * ‖w‖ := by
  rw [physicalLayerJoin, pairNorm]
  have h (soft : Bool) (z : x.H.E) : ‖layerBandColumn x soft r z‖ ≤ ‖z‖ :=
    (fromSpectral (trialActiveCountSpectrum x.F (radialLayerBand_measurable (!soft) r))).toEvents.contract
      (measurableSet_singleton 0) z
  exact mul_le_mul (h true v) (h false w) (norm_nonneg _) (norm_nonneg _)

private theorem strong_layerOperator_of_coherent (x : Realized c) (T : ℝ → Op x.H) {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ r u, ‖T r u‖ ≤ M * ‖u‖)
    (hc : ∀ f : {f : Amp // Amplitude f}, Continuous (fun r => T r (x.F.expVec f))) (u : x.H.E) :
    Continuous (fun r => T r u) := by
  let b : ℂ := (M + 1 : ℝ)
  have hB : 0 < M + 1 := by positivity
  have hcon (r : ℝ) (z : x.H.E) : ‖(b⁻¹ • T r) z‖ ≤ ‖z‖ := by
    simp only [smul_apply, norm_smul, norm_inv, b, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hB]
    exact (mul_le_mul_of_nonneg_left (hb r z) (by positivity)).trans
      (by rw [← mul_assoc]; calc
        _ ≤ 1 * ‖z‖ := by gcongr; exact (inv_mul_le_one_of_le₀ (by linarith : M ≤ M + 1) hB.le)
        _ = _ := one_mul _)
  apply continuous_iff_continuousAt.mpr
  intro r
  have h := contractionsOnTotal (layerFock_coherent_total x) (fun t => b⁻¹ • T t) (b⁻¹ • T r) hcon (hcon r)
    (fun f => by simpa only [smul_apply] using ((hc f).tendsto r).const_smul b⁻¹) u
  have hb0 : b ≠ 0 := by simpa only [b, Complex.ofReal_ne_zero] using hB.ne'
  rw [ContinuousAt]
  simpa only [smul_apply, smul_smul, mul_inv_cancel₀ hb0, one_smul] using h.const_smul b

/-- Strong continuity of the exact join at every pair of Fock inputs. -/
theorem physicalLayerJoin_strong (x : Realized c) (v w : x.H.E) :
    Continuous (fun r => physicalLayerJoin x r v w) := by
  refine strong_layerOperator_of_coherent x (fun r => layerJoinLeft x r w) (norm_nonneg w)
    (fun r z => by
      change ‖physicalLayerJoin x r z w‖ ≤ ‖w‖ * ‖z‖
      rw [mul_comm]
      exact physicalLayerJoin_norm_le x r z w) (fun f => ?_) v
  refine strong_layerOperator_of_coherent x (fun r => layerJoinRight x r (x.F.expVec f))
    (norm_nonneg _) (fun r z => physicalLayerJoin_norm_le x r (x.F.expVec f) z) (fun g => ?_) w
  change Continuous (fun r => physicalLayerJoin x r (x.F.expVec f) (x.F.expVec g))
  simp only [physicalLayerJoin_coherent]
  apply continuous_iff_continuousAt.mpr
  intro r
  have h (t : ℝ) := amplitude_add (layerBandAmp_valid true t f.property) (layerBandAmp_valid false t g.property)
  have ht := (layerBandAmp_continuous true f.property).continuousAt (x := r)
  have hs := (layerBandAmp_continuous false g.property).continuousAt (x := r)
  have ht' : Tendsto (fun t => ampLp (layerBandAmp true t f + layerBandAmp false t g)) (𝓝 r)
      (𝓝 (ampLp (layerBandAmp true r f + layerBandAmp false r g))) := by
    simp only [ampLp_add (layerBandAmp_valid true _ f.property) (layerBandAmp_valid false _ g.property)]
    exact ht.add hs
  let S := fockSectorCoordinates x.F
  have he (a : Amp) (ha : Amplitude a) : S.expVec a = x.F.expVec a :=
    wave_extensionality x.F fun n => (S.exponential ha n).trans (x.F.exponential a ha n).symm
  rw [ContinuousAt]
  simpa only [he _ (h _)] using S.expVec_tendsto h (h r) ht'

/-- Joint continuity of the sharp physical join in the radius and both
unrestricted Fock inputs. -/
theorem physicalLayerJoin_continuous (x : Realized c) :
    Continuous (fun z : ℝ × (x.H.E × x.H.E) => physicalLayerJoin x z.1 z.2.1 z.2.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨r, v, w⟩
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hl (t : ℝ) (a b z : x.H.E) :
      dist (physicalLayerJoin x t a z) (physicalLayerJoin x t b z) ≤ dist a b * ‖z‖ := by
    rw [dist_eq_norm, dist_eq_norm]
    change ‖layerJoinLeft x t z a - layerJoinLeft x t z b‖ ≤ _
    rw [← map_sub]
    exact physicalLayerJoin_norm_le x t (a-b) z
  have hr (t : ℝ) (a b z : x.H.E) :
      dist (physicalLayerJoin x t z a) (physicalLayerJoin x t z b) ≤ ‖z‖ * dist a b := by
    rw [dist_eq_norm, dist_eq_norm]
    change ‖layerJoinRight x t z a - layerJoinRight x t z b‖ ≤ _
    rw [← map_sub]
    exact physicalLayerJoin_norm_le x t z (a-b)
  let z₀ : ℝ × (x.H.E × x.H.E) := (r, v, w)
  have ht₁ : Tendsto (fun z : ℝ × (x.H.E × x.H.E) => dist z.2.1 v * ‖z.2.2‖) (𝓝 z₀) (𝓝 0) := by
    have he : Continuous (fun z : ℝ × (x.H.E × x.H.E) => dist z.2.1 v * ‖z.2.2‖) := by fun_prop
    simpa only [z₀, dist_self, zero_mul] using he.tendsto z₀
  have ht₂ : Tendsto (fun z : ℝ × (x.H.E × x.H.E) => ‖v‖ * dist z.2.2 w) (𝓝 z₀) (𝓝 0) := by
    have he : Continuous (fun z : ℝ × (x.H.E × x.H.E) => ‖v‖ * dist z.2.2 w) := by fun_prop
    simpa only [z₀, dist_self, mul_zero] using he.tendsto z₀
  have ht₃ : Tendsto (fun z : ℝ × (x.H.E × x.H.E) =>
      dist (physicalLayerJoin x z.1 v w) (physicalLayerJoin x r v w)) (𝓝 z₀) (𝓝 0) := by
    have he := (physicalLayerJoin_strong x v w).comp
      (continuous_fst : Continuous (Prod.fst : ℝ × (x.H.E × x.H.E) → ℝ))
    exact tendsto_iff_dist_tendsto_zero.mp (he.tendsto z₀)
  refine squeeze_zero (fun _ => dist_nonneg) (fun z => ?_) (by simpa only [zero_add] using (ht₁.add ht₂).add ht₃)
  exact (dist_triangle4 _ (physicalLayerJoin x z.1 v z.2.2) (physicalLayerJoin x z.1 v w) _).trans
    (add_le_add (add_le_add (hl z.1 z.2.1 v z.2.2) (hr z.1 z.2.2 w v)) le_rfl)

/-- Joining totally bounded input factors over a compact set of sharp radii
has compact closure on the original physical Fock carrier. -/
theorem physicalLayerJoinedList_compactClosure (x : Realized c) {R : Set ℝ} (hR : IsCompact R)
    {K L : Set x.H.E} (hK : TotallyBounded K) (hL : TotallyBounded L) :
    IsCompact (closure {u | ∃ r ∈ R, ∃ v ∈ K, ∃ w ∈ L, physicalLayerJoin x r v w = u}) := by
  have hK' := hK.closure.isCompact_of_isClosed isClosed_closure
  have hL' := hL.closure.isCompact_of_isClosed isClosed_closure
  have h := (hR.prod (hK'.prod hL')).image (physicalLayerJoin_continuous x)
  refine h.of_isClosed_subset isClosed_closure (closure_minimal ?_ h.isClosed)
  rintro _ ⟨r, hr, v, hv, w, hw, rfl⟩
  exact ⟨(r, v, w), ⟨hr, subset_closure hv, subset_closure hw⟩, rfl⟩

end BandJoin

open QG.Scalar.Fields

/-- The physical second quantizations of the dilations on a compact set
of positive scales are pointwise strongly precompact. -/
theorem physicalLayerScalingFamily_precompact (x : Realized c)
    {T : Set ℝ} (hT : IsCompact T) (hpos : T ⊆ Ioi 0) :
    PrecompactUnitaryFamily (x.F.scaling '' T) := by
  let S := fockSectorCoordinates x.F
  have hExp (a : Amp) (ha : Amplitude a) : S.expVec a = x.F.expVec a :=
    wave_extensionality x.F fun n => (S.exponential ha n).trans (x.F.exponential a ha n).symm
  have hScale (t : ℝ) (ht : 0 < t) : x.F.scaling t = S.scaling t := by
    apply QG.Recognition.unitaryOnTotal (layerFock_coherent_total x)
    intro f
    rw [x.F.scalingLaw t ht _ f.property, ← hExp _ f.property, S.scalingLaw t ht _ f.property,
      hExp _ (dilate_valid ht f.property)]
  intro v
  rw [image_image]
  refine (hT.image_of_continuousOn ?_).totallyBounded
  exact ((S.scaling_continuous v).mono hpos).congr (fun t ht => by rw [hScale t (hpos ht)])

/-- The physical soft preparation before splitting: first the original cut
Weyl, then the fixed inner and outer coordinate changes. `inputChange`
transports a fluctuation specified in the earlier field coordinates. -/
def rawSoftLayerColumn (w : Field x)
    (inputChange innerChange outerChange : Unitary x.H x.H)
    (f : screenSpace) (v : x.H.E) : x.H.E :=
  outerChange (innerChange (x.J.symm (completedCutWeyl w f (x.J (inputChange v)))))

/-- On a genuine Schwartz label the completed preparation is exactly the
original `CutField.W`, including both coordinate changes. -/
theorem rawSoftLayerColumn_schwartz (w : Field x)
    (inputChange innerChange outerChange : Unitary x.H x.H) (z : Label) (v : x.H.E) :
    rawSoftLayerColumn w inputChange innerChange outerChange (labelVector c z) v =
      outerChange (innerChange (x.θ.boundary.cut.W z (inputChange v))) := by
  unfold rawSoftLayerColumn
  rw [completedCutWeyl_on_amplitude w (amplitude_valid c.quantum z) _ rfl, w.extend,
    Realized.kick, x.Q.fields, x.J.symm_apply_apply]
  rw [show x.θ.identify.field.symm (x.J (inputChange v)) = inputChange v from
    x.J.symm_apply_apply _]

/-- Compact soft labels and totally bounded input fluctuations give a compact
closure of the soft preparations on the original Fock carrier before splitting. -/
theorem rawSoftLayerList_compactClosure (w : Field x)
    (inputChange innerChange outerChange : Unitary x.H x.H)
    {L : Set screenSpace} (hL : IsCompact L) {K : Set x.H.E} (hK : TotallyBounded K) :
    IsCompact (closure {u | ∃ f ∈ L, ∃ v ∈ K,
      rawSoftLayerColumn w inputChange innerChange outerChange f v = u}) := by
  let A := (completedCutWeyl w) '' L
  have hA : PrecompactUnitaryFamily A := by
    intro v
    change TotallyBounded ((fun U : Unitary x.H x.H => U v) '' (completedCutWeyl w '' L))
    rw [image_image]
    exact (hL.image (completedCutWeyl_strong w v)).totallyBounded
  let before := inputChange.trans x.J
  let after := (x.J.symm.trans innerChange).trans outerChange
  have hBefore : TotallyBounded (before '' K) := hK.image before.isometry.uniformContinuous
  have hAction := hA.image_apply hBefore
  have hAfter := hAction.image after.isometry.uniformContinuous
  apply TotallyBounded.isCompact_of_isClosed _ isClosed_closure
  apply TotallyBounded.closure
  apply hAfter.subset
  rintro _ ⟨f, hf, v, hv, rfl⟩
  refine ⟨completedCutWeyl w f (before v), ?_, ?_⟩
  · exact ⟨completedCutWeyl w f, ⟨f, hf, rfl⟩, before v, ⟨v, hv, rfl⟩, rfl⟩
  · rfl

/-- The same layer allows all independently supplied strongly precompact
field-coordinate changes before or after the whole cut Weyl. -/
theorem physicalLayerPreparation_of_families_totallyBounded (w : Field x)
    {I Z O : Set (Unitary x.H x.H)}
    (hI : PrecompactUnitaryFamily I) (hZ : PrecompactUnitaryFamily Z) (hO : PrecompactUnitaryFamily O)
    {R : Set ℝ} (hR : IsCompact R) {L : Set screenSpace} (hL : IsCompact L)
    {K H : Set x.H.E} (hK : TotallyBounded K) (hH : TotallyBounded H) :
    TotallyBounded {u | ∃ r ∈ R, ∃ f ∈ L, ∃ v ∈ K, ∃ a ∈ H,
      ∃ i ∈ I, ∃ z ∈ Z, ∃ o ∈ O, physicalLayerJoin x r (rawSoftLayerColumn w i z o f v) a = u} := by
  have hA : PrecompactUnitaryFamily (completedCutWeyl w '' L) := by
    intro v
    rw [image_image]
    exact (hL.image (completedCutWeyl_strong w v)).totallyBounded
  have hEntered := (hI.image_apply hK).image x.J.isometry.uniformContinuous
  have hShifted := (hA.image_apply hEntered).image x.J.symm.isometry.uniformContinuous
  have hSoft := hO.image_apply (hZ.image_apply hShifted)
  refine (physicalLayerJoinedList_compactClosure x hR hSoft hH).totallyBounded.subset ?_
  rintro _ ⟨r, hr, f, hf, v, hv, a, ha, i, hi, z, hz, o, ho, rfl⟩
  refine subset_closure ⟨r, hr, _, ⟨o, ho, _, ⟨z, hz, _, ?_, rfl⟩, rfl⟩, a, ha, rfl⟩
  exact ⟨completedCutWeyl w f (x.J (i v)),
    ⟨completedCutWeyl w f, ⟨f, hf, rfl⟩, x.J (i v), ⟨i v, ⟨i, hi, v, hv, rfl⟩, rfl⟩, rfl⟩, rfl⟩

/-- The fixed-layer physical inputs, with the prepared soft vector and the
translated hard vector joined only after taking their complementary bands. -/
theorem physicalLayerPreparation_totallyBounded (w : Field x)
    (inputChange innerChange outerChange : Unitary x.H x.H)
    {R : Set ℝ} (hR : IsCompact R) {L : Set screenSpace} (hL : IsCompact L)
    {K H : Set x.H.E} (hK : TotallyBounded K) (hH : TotallyBounded H) :
    TotallyBounded {u | ∃ r ∈ R, ∃ f ∈ L, ∃ v ∈ K, ∃ a ∈ H,
      physicalLayerJoin x r (rawSoftLayerColumn w inputChange innerChange outerChange f v) a = u} := by
  let S := {u | ∃ f ∈ L, ∃ v ∈ K, rawSoftLayerColumn w inputChange innerChange outerChange f v = u}
  have hS : TotallyBounded S :=
    (rawSoftLayerList_compactClosure w inputChange innerChange outerChange hL hK).totallyBounded.subset
      subset_closure
  apply (physicalLayerJoinedList_compactClosure x hR hS hH).totallyBounded.subset
  rintro _ ⟨r, hr, f, hf, v, hv, a, ha, rfl⟩
  exact subset_closure ⟨r, hr, _, ⟨f, hf, v, hv, rfl⟩, a, ha, rfl⟩

/-- Simultaneous inputs over a compact positive scale set, including the
physical dilation of the fluctuation and a continuously varying cut radius. -/
theorem physicalLayerScaledPreparation_totallyBounded (w : Field x)
    (inputChange innerChange outerChange : Unitary x.H x.H)
    {T : Set ℝ} (hT : IsCompact T) (hpos : T ⊆ Ioi 0)
    (radius : ℝ → ℝ) (hRadius : ContinuousOn radius T)
    {L : Set screenSpace} (hL : IsCompact L)
    {K H : Set x.H.E} (hK : TotallyBounded K) (hH : TotallyBounded H) :
    TotallyBounded {u | ∃ t ∈ T, ∃ f ∈ L, ∃ v ∈ K, ∃ a ∈ H,
      physicalLayerJoin x (radius t)
        (rawSoftLayerColumn w inputChange innerChange outerChange f (x.F.scaling t v)) a = u} := by
  have hDilated := (physicalLayerScalingFamily_precompact x hT hpos).image_apply hK
  refine (physicalLayerPreparation_totallyBounded w inputChange innerChange outerChange
    (hT.image_of_continuousOn hRadius) hL hDilated hH).subset ?_
  rintro _ ⟨t, ht, f, hf, v, hv, a, ha, rfl⟩
  exact ⟨radius t, ⟨t, ht, rfl⟩, f, hf, x.F.scaling t v,
    ⟨x.F.scaling t, ⟨t, ht, rfl⟩, v, hv, rfl⟩, a, ha, rfl⟩

/-- A finite list of allowed site-count or occupation choices gives one
initial compact layer after closure, as required by the prefix construction. -/
theorem physicalLayer_finite_compactClosure {I : Type*} [Finite I]
    (K : I → Set x.H.E) (hK : ∀ i, IsCompact (closure (K i))) :
    IsCompact (closure (⋃ i, K i)) := by
  apply (isCompact_iUnion hK).of_isClosed_subset isClosed_closure
  exact closure_minimal (iUnion_mono fun i => subset_closure) (isCompact_iUnion hK).isClosed

end QG.Scalar.Scattering.AnnularFrame
