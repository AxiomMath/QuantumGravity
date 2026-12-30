import QG.Scalar.Scattering.LowerClock.LiftCoreForm
import QG.Scalar.Scattering.Collision.Generators.BlockMeasurable

/-! Weighted shell marginals suffice for absolute integrability of the
canonical spectator lift. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c}

theorem conservation_sigmaFinite {r s : ℕ} {μ : Measure (Shell r × Shell s)}
    (hμ : Conservation μ) : SigmaFinite μ := by
  let U : Set (Shell r × Shell s) := {z | massShell z.1 ∧ massShell z.2}
  have hU : IsOpen U := (isOpen_massShell.preimage continuous_fst).inter
    (isOpen_massShell.preimage continuous_snd)
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  let K (n : ℕ) : Set (Shell r × Shell s) := Subtype.val '' compactCovering U n
  have hK (n : ℕ) : IsCompact (K n) := (isCompact_compactCovering U n).image continuous_subtype_val
  have hsub (n : ℕ) : K n ⊆ U := by rintro _ ⟨v, _, rfl⟩; exact v.property
  have hcover : ⋃ n, K n = U := by
    simp only [K, ← image_iUnion, iUnion_compactCovering, image_univ, Subtype.range_coe]
  have hfin (n : ℕ) : μ (K n) < ∞ := by
    obtain ⟨f, hf, hfc, hfs, hfn⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen (hK n) hU (hsub n)
    have hi := (hμ.2 f f.continuous hfc fun z hz => hfs hz).1
    exact (hi.measure_le_integral (Eventually.of_forall fun z => (hfn z).1)
      (fun z hz => (show f z = 1 from hf hz).ge)).trans_lt ENNReal.ofReal_lt_top
  have hnull : μ Uᶜ = 0 := by
    exact ae_iff.mp (hμ.1.mono (fun z hz => show z ∈ U from ⟨hz.1, hz.2.1⟩))
  refine ⟨⟨⟨fun n => K n ∪ Uᶜ, fun _ => trivial, fun n => ?_, ?_⟩⟩⟩
  · exact (measure_union_le (K n) Uᶜ).trans_lt (by rw [hnull, add_zero]; exact hfin n)
  · rw [← iUnion_union, hcover, union_compl_self]

private theorem weighted_square_lintegral_lt_top {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {κ : Measure X} {ν : Measure Y} {ρ : Measure Z} [SFinite κ] [SFinite ν] [SFinite ρ]
    {w : Z → ℝ≥0∞} (hw : Measurable w)
    {b : Z → Y} (hb : Measurable b) {C : ℝ}
    (hdom : (ρ.withDensity w).map b ≤ ENNReal.ofReal C • ν)
    {F : X × Y → ℂ} (hF : MemLp F 2 (κ.prod ν)) :
    (∫⁻ z, w z.2 * ‖F (z.1, b z.2)‖ₑ ^ 2 ∂κ.prod ρ) < ∞ := by
  let ρw := ρ.withDensity w
  have : SFinite ρw := inferInstanceAs (SFinite (ρ.withDensity w))
  have hmap : (κ.prod ρw).map (Prod.map id b) ≤ ENNReal.ofReal C • (κ.prod ν) := by
    rw [← Measure.map_prod_map _ _ measurable_id hb, Measure.map_id, ← Measure.prod_smul_right]
    exact Measure.prod_mono le_rfl hdom
  have hf := (hF.of_measure_le_smul ENNReal.ofReal_ne_top hmap).comp_of_map
    (measurable_id.prodMap hb).aemeasurable
  have hfin : (∫⁻ z : X × Z, ‖F (z.1, b z.2)‖ₑ ^ 2 ∂κ.prod ρw) < ∞ := by
    have he : Prod.map id b = (fun z : X × Z => (z.1, b z.2)) := by
      funext z
      cases z
      rfl
    simpa only [enorm_eq_self, Function.comp_apply, he] using
      hasFiniteIntegral_iff_enorm.mp ((hf.integrable_enorm_pow (by decide : 2 ≠ 0)).hasFiniteIntegral)
  have hae : AEMeasurable (fun z : X × Z => ‖F (z.1, b z.2)‖ₑ ^ 2) (κ.prod ρw) :=
    hf.aestronglyMeasurable.enorm.pow_const 2
  have he : κ.prod ρw = (κ.prod ρ).withDensity (fun z => w z.2) :=
    prod_withDensity_right hw
  rw [he] at hae hfin
  rw [lintegral_withDensity_eq_lintegral_mul₀' (show AEMeasurable (fun z : X × Z => w z.2) _
    from (hw.comp measurable_snd).aemeasurable) hae] at hfin
  exact hfin

private def leftCartesian (c : Constants) {r s : ℕ} (z : Shell r × Shell s) : Shell r :=
  c.hbar⁻¹ • z.1

private def rightCartesian (c : Constants) {r s : ℕ} (z : Shell r × Shell s) : Shell s :=
  c.hbar⁻¹ • z.2

private def shellEnergySet (r s : ℕ) (D : ℝ) : Set (Shell r × Shell s) :=
  {z | (total z.1).1 ≤ D ∧ (total z.2).1 ≤ D}

private theorem measurableSet_shellEnergySet (r s : ℕ) (D : ℝ) :
    MeasurableSet (shellEnergySet r s D) := by
  have ht (n : ℕ) : Continuous (total (n := n)) := by unfold total nullVec; fun_prop
  exact (measurableSet_le ((ht r).measurable.comp measurable_fst).fst measurable_const).inter
    (measurableSet_le ((ht s).measurable.comp measurable_snd).fst measurable_const)

private def shellLeftWeight (c : Constants) {r s : ℕ} (M : KernelRS r s) (i : Spins r) (j : Spins s)
    (z : Shell r × Shell s) : ℝ≥0∞ := ‖M z.1 z.2 i j‖ₑ * ‖jac c z.1‖ₑ ^ 2

private def shellRightWeight (c : Constants) {r s : ℕ} (M : KernelRS r s) (i : Spins r) (j : Spins s)
    (z : Shell r × Shell s) : ℝ≥0∞ := ‖M z.1 z.2 i j‖ₑ * ‖jac c z.2‖ₑ ^ 2

/-- The two Cartesian marginals for one block entry are bounded by
the indicated multiples of shell volume on a lab-energy cut. -/
def ShellWeightedMarginalAt (p : Packets x) {r s : ℕ} (M : KernelRS r s)
    (D : ℝ) (i : Spins r) (j : Spins s) (C L : ℝ) : Prop :=
    (((p.measure r s).restrict (shellEnergySet r s D)).withDensity
      (shellLeftWeight c M i j)).map (leftCartesian c) ≤ ENNReal.ofReal C • volume ∧
    (((p.measure r s).restrict (shellEnergySet r s D)).withDensity
      (shellRightWeight c M i j)).map (rightCartesian c) ≤ ENNReal.ofReal L • volume

/-- Both absolute block marginals with the squared invariant Jacobian
have finite bounds in Cartesian coordinates at the fixed total energy. -/
def ShellWeightedMarginals (p : Packets x) {r s : ℕ} (M : KernelRS r s) (D : ℝ) : Prop :=
  ∀ i j, ∃ C L : ℝ, ShellWeightedMarginalAt p M D i j C L

theorem wave_append_cartesian_memLp {n r : ℕ} (u : x.H.E) (i : Spins (r + n)) :
    MemLp (fun z : Shell n × Shell r => x.F.wave (r + n) u (Fin.append z.2 z.1) i) 2
      ((volume : Measure (Shell n)).prod volume) := by
  have hswap : MeasurePreserving (Prod.swap : Shell n × Shell r → Shell r × Shell n)
      ((volume : Measure (Shell n)).prod volume) ((volume : Measure (Shell r)).prod volume) :=
    Measure.measurePreserving_swap
  exact ((x.F.valid (r + n) u).1 i).comp_measurePreserving
    ((fin_append_volume_preserving (V := Space3) r n).comp hswap)

private theorem total_le_freeTotal_append {r n : ℕ} (p : Shell r) (k : Shell n) :
    (total p).1 ≤ (freeTotal c.hbar (Fin.append (c.hbar⁻¹ • p) k)).1 := by
  have happend : c.hbar • Fin.append (c.hbar⁻¹ • p) k = Fin.append p (c.hbar • k) := by
    funext a
    refine Fin.addCases (fun j => ?_) (fun j => ?_) a
    · simp only [Pi.smul_apply, Fin.append_left, smul_smul, mul_inv_cancel₀ c.quantum.ne', one_smul]
    · simp only [Pi.smul_apply, Fin.append_right]
  rw [freeTotal_eq_total c, happend, total_append, Prod.fst_add]
  exact le_add_of_nonneg_right (by simp only [total, nullVec, Prod.fst_sum]; positivity)

theorem wave_append_activeEnergy_support {r n : ℕ} (u : x.H.E) (i : Spins (r + n))
    {D : ℝ} (hu : boundedEnergy x D u) :
    ∀ᵐ z : Shell n × Shell r ∂(volume : Measure (Shell n)).prod volume,
      D < (total z.2).1 → x.F.wave (r + n) u (Fin.append (c.hbar⁻¹ • z.2) z.1) i = 0 := by
  have hswap : MeasurePreserving (Prod.swap : Shell n × Shell r → Shell r × Shell n)
      ((volume : Measure (Shell n)).prod volume) ((volume : Measure (Shell r)).prod volume) :=
    Measure.measurePreserving_swap
  have hscale := Measure.quasiMeasurePreserving_smul (volume : Measure (Shell r))
    (inv_ne_zero c.quantum.ne')
  have hscale' := QuasiMeasurePreserving.prodMap (MeasurePreserving.id (volume : Measure (Shell n))).quasiMeasurePreserving hscale
  have hmap := ((fin_append_volume_preserving (V := Space3) r n).comp hswap).quasiMeasurePreserving.comp hscale'
  filter_upwards [hmap.ae ((boundedEnergy_iff D u).mp hu (r + n))] with z hz hD
  exact congrFun (hz (hD.trans_le (total_le_freeTotal_append (c := c) z.2 z.1))) i

private theorem enorm_weighted_product_le (m u v : ℂ) (a b : ℝ) :
    ‖conj ((b : ℂ) * v) * m * ((a : ℂ) * u)‖ₑ ≤
      ‖m‖ₑ * ‖a‖ₑ ^ 2 * ‖u‖ₑ ^ 2 + ‖m‖ₑ * ‖b‖ₑ ^ 2 * ‖v‖ₑ ^ 2 := by
  have hmul : (‖b‖ * ‖v‖) * (‖a‖ * ‖u‖) ≤ (‖a‖ * ‖u‖) ^ 2 + (‖b‖ * ‖v‖) ^ 2 := by
    nlinarith only [sq_nonneg (‖a‖ * ‖u‖ - ‖b‖ * ‖v‖),
      mul_nonneg (mul_nonneg (norm_nonneg a) (norm_nonneg u))
        (mul_nonneg (norm_nonneg b) (norm_nonneg v))]
  have h : ‖conj ((b : ℂ) * v) * m * ((a : ℂ) * u)‖ ≤
      ‖m‖ * ‖a‖ ^ 2 * ‖u‖ ^ 2 + ‖m‖ * ‖b‖ ^ 2 * ‖v‖ ^ 2 := by
    simp only [norm_mul, Complex.norm_conj, Complex.norm_real]
    calc
      _ = ‖m‖ * ((‖b‖ * ‖v‖) * (‖a‖ * ‖u‖)) := by ring
      _ ≤ ‖m‖ * ((‖a‖ * ‖u‖) ^ 2 + (‖b‖ * ‖v‖) ^ 2) := mul_le_mul_of_nonneg_left hmul (norm_nonneg m)
      _ = _ := by ring
  have hp (d : ℝ) (w : ℂ) : ENNReal.ofReal (‖m‖ * ‖d‖ ^ 2 * ‖w‖ ^ 2) =
      ‖m‖ₑ * ‖d‖ₑ ^ 2 * ‖w‖ₑ ^ 2 := by
    rw [ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (sq_nonneg _)),
      ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ofReal_norm, ofReal_norm]
  have he := ENNReal.ofReal_le_ofReal h
  rw [ofReal_norm, ENNReal.ofReal_add (by positivity) (by positivity), hp, hp] at he
  exact he

private theorem measurable_jac (c : Constants) (r : ℕ) : Measurable (jac c (n := r)) := by
  unfold jac
  fun_prop

/-- The weighted shell marginals bound mixed contractions with arbitrary
Cartesian sections. The two wave functions may come from different
radial transforms. It suffices that their product vanish off the cut. -/
theorem integrable_cartesian_contraction_of_weightedMarginals (p : Packets x)
    {r s n : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (M : KernelRS r s)
    (hm : ∀ i j, Measurable (fun z : Shell r × Shell s => M z.1 z.2 i j))
    {D : ℝ} (hd : ShellWeightedMarginals p M D)
    (U : Shell n → Sector r) (V : Shell n → Sector s)
    (hU : ∀ i, MemLp (fun z : Shell n × Shell r => U z.1 z.2 i) 2
      ((volume : Measure (Shell n)).prod volume))
    (hV : ∀ j, MemLp (fun z : Shell n × Shell s => V z.1 z.2 j) 2
      ((volume : Measure (Shell n)).prod volume))
    (hzero : ∀ᵐ z : Shell n × (Shell r × Shell s) ∂
        (volume : Measure (Shell n)).prod (p.measure r s),
      (D < (total z.2.1).1 ∨ D < (total z.2.2).1) →
        U z.1 (c.hbar⁻¹ • z.2.1) = 0 ∨ V z.1 (c.hbar⁻¹ • z.2.2) = 0) :
    Integrable (fun z : Shell n × (Shell r × Shell s) =>
      contraction M (invariant c (U z.1)) (invariant c (V z.1)) z.2)
      ((volume : Measure (Shell n)).prod (p.measure r s)) := by
  let ν : Measure (Shell n) := volume
  let μ := p.measure r s
  let cut := shellEnergySet r s D
  let ρ := μ.restrict cut
  have : SigmaFinite μ := conservation_sigmaFinite (p.coarea r s hr hs)
  have : SigmaFinite ρ := inferInstanceAs (SigmaFinite (μ.restrict cut))
  obtain ⟨hL, hR⟩ := ae_shell_projections (p.coarea r s hr hs)
    (local_marginals (p.coarea r s hr hs))
  let l := leftCartesian c (r := r) (s := s)
  let rmap := rightCartesian c (r := r) (s := s)
  have hlQ : Measure.QuasiMeasurePreserving l μ volume :=
    (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell r)) (inv_ne_zero c.quantum.ne')).comp hL
  have hrQ : Measure.QuasiMeasurePreserving rmap μ volume :=
    (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell s)) (inv_ne_zero c.quantum.ne')).comp hR
  let νid := (MeasurePreserving.id ν).quasiMeasurePreserving
  change Integrable _ (ν.prod μ)
  unfold contraction
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  let F (z : Shell n × Shell r) := U z.1 z.2 i
  let G (z : Shell n × Shell s) := V z.1 z.2 j
  let f (z : Shell n × (Shell r × Shell s)) :=
    conj (invariant c (V z.1) z.2.2 j) * M z.2.1 z.2.2 i j * invariant c (U z.1) z.2.1 i
  change Integrable f (ν.prod μ)
  have hF : MemLp F 2 (ν.prod volume) := hU i
  have hG : MemLp G 2 (ν.prod volume) := hV j
  have hFa := hF.aestronglyMeasurable.comp_quasiMeasurePreserving (QuasiMeasurePreserving.prodMap νid hlQ)
  have hGa := hG.aestronglyMeasurable.comp_quasiMeasurePreserving (QuasiMeasurePreserving.prodMap νid hrQ)
  have hjL := Complex.continuous_ofReal.measurable.comp
    ((measurable_jac c r).comp (measurable_snd.fst : Measurable fun z : Shell n × (Shell r × Shell s) => z.2.1))
  have hjR := Complex.continuous_ofReal.measurable.comp
    ((measurable_jac c s).comp (measurable_snd.snd : Measurable fun z : Shell n × (Shell r × Shell s) => z.2.2))
  have hfa : AEStronglyMeasurable f (ν.prod μ) :=
    ((((hjR.aestronglyMeasurable.mul hGa).star).mul
      ((hm i j).comp measurable_snd).aestronglyMeasurable).mul
      (hjL.aestronglyMeasurable.mul hFa))
  let wL := shellLeftWeight c M i j
  let wR := shellRightWeight c M i j
  have hwL : Measurable wL := (hm i j).enorm.mul
    (((measurable_jac c r).comp measurable_fst).enorm.pow_const 2)
  have hwR : Measurable wR := (hm i j).enorm.mul
    (((measurable_jac c s).comp measurable_snd).enorm.pow_const 2)
  obtain ⟨C, L, hdL, hdR⟩ := hd i j
  have hleft := weighted_square_lintegral_lt_top (κ := ν) (ρ := ρ) hwL hlQ.measurable hdL hF
  have hright := weighted_square_lintegral_lt_top (κ := ν) (ρ := ρ) hwR hrQ.measurable hdR hG
  let A (z : Shell n × (Shell r × Shell s)) := wL z.2 * ‖F (z.1, l z.2)‖ₑ ^ 2
  let B (z : Shell n × (Shell r × Shell s)) := wR z.2 * ‖G (z.1, rmap z.2)‖ₑ ^ 2
  have hAa : AEMeasurable A (ν.prod ρ) :=
    ((hwL.comp measurable_snd).aemeasurable.mul (hFa.enorm.pow_const 2)).mono_ac
      (Measure.prod_mono le_rfl Measure.restrict_le_self).absolutelyContinuous
  have hrestr : ν.prod ρ = (ν.prod μ).restrict (univ ×ˢ cut) := by
    simpa only [ρ, Measure.restrict_univ] using
      (Measure.prod_restrict (μ := ν) (ν := μ) univ cut)
  have hInt : IntegrableOn f (univ ×ˢ cut) (ν.prod μ) := by
    change Integrable f ((ν.prod μ).restrict (univ ×ˢ cut))
    rw [← hrestr]
    refine ⟨hfa.mono_ac (Measure.prod_mono le_rfl Measure.restrict_le_self).absolutelyContinuous,
      hasFiniteIntegral_iff_enorm.mpr ?_⟩
    have hpoint (z : Shell n × (Shell r × Shell s)) : ‖f z‖ₑ ≤ A z + B z :=
      enorm_weighted_product_le (M z.2.1 z.2.2 i j) (F (z.1, l z.2)) (G (z.1, rmap z.2))
        (jac c z.2.1) (jac c z.2.2)
    refine (lintegral_mono hpoint).trans_lt ?_
    change (∫⁻ z, A z + B z ∂ν.prod ρ) < ∞
    rw [lintegral_add_left' hAa]
    exact ENNReal.add_lt_top.mpr ⟨hleft, hright⟩
  refine ((integrable_indicator_iff (MeasurableSet.univ.prod (measurableSet_shellEnergySet r s D))).mpr hInt).congr ?_
  filter_upwards [hzero] with z hz
  by_cases hmem : z ∈ univ ×ˢ cut
  · rw [indicator_of_mem hmem f]
  rw [indicator_of_notMem hmem f]
  have hout : ¬ ((total z.2.1).1 ≤ D ∧ (total z.2.2).1 ≤ D) :=
    fun h => hmem ⟨mem_univ _, h⟩
  have hD : D < (total z.2.1).1 ∨ D < (total z.2.2).1 :=
    (not_and_or.mp hout).imp (lt_of_not_ge ·) (lt_of_not_ge ·)
  rcases hz hD with hu | hv
  · simp [f, invariant, hu]
  · simp [f, invariant, hv]

/-- The weighted shell marginals imply joint absolute integrability on the
spectator and conserving measures. The input and test may be arbitrary
finite-energy Fock vectors, and no occupation bound enters this result. -/
theorem integrable_spectator_contraction_of_weightedMarginals (p : Packets x)
    {r s n : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (M : KernelRS r s)
    (hm : ∀ i j, Measurable (fun z : Shell r × Shell s => M z.1 z.2 i j))
    {D : ℝ} (hd : ShellWeightedMarginals p M D)
    (u v : x.H.E) (hu : boundedEnergy x D u) (hv : boundedEnergy x D v) (a : Spins n) :
    Integrable (fun z : Shell n × (Shell r × Shell s) =>
      contraction M (spectator x u z.1 a) (spectator x v z.1 a) z.2)
      ((volume : Measure (Shell n)).prod (p.measure r s)) := by
  let U (k : Shell n) (q : Shell r) (i : Spins r) :=
    x.F.wave (r+n) u (Fin.append q k) (Fin.append i a)
  let V (k : Shell n) (q : Shell s) (j : Spins s) :=
    x.F.wave (s+n) v (Fin.append q k) (Fin.append j a)
  have : SigmaFinite (p.measure r s) := conservation_sigmaFinite (p.coarea r s hr hs)
  obtain ⟨hL, hR⟩ := ae_shell_projections (p.coarea r s hr hs) (local_marginals (p.coarea r s hr hs))
  let νid := (MeasurePreserving.id (volume : Measure (Shell n))).quasiMeasurePreserving
  refine integrable_cartesian_contraction_of_weightedMarginals p hr hs M hm hd U V
    (fun i => wave_append_cartesian_memLp u _) (fun j => wave_append_cartesian_memLp v _) ?_
  filter_upwards [ae_all_iff.mpr fun i =>
    (QuasiMeasurePreserving.prodMap νid hL).ae (wave_append_activeEnergy_support u (Fin.append i a) hu),
    ae_all_iff.mpr fun j =>
    (QuasiMeasurePreserving.prodMap νid hR).ae (wave_append_activeEnergy_support v (Fin.append j a) hv)] with z hzu hzv
  rintro (hD | hD)
  · exact Or.inl (funext fun i => hzu i hD)
  · exact Or.inr (funext fun j => hzv j hD)

/-- The signed prescription's nested spectator integrability follows from
weighted shell marginal domination at each fixed energy. -/
theorem collisionLiftIntegrable_of_weightedMarginals (p : Packets x) (M : BlockLaw)
    (hm : ∀ r s i j, Measurable (fun z : Shell r × Shell s => M r s z.1 z.2 i j))
    (hd : ∀ r s, 2 ≤ r → 2 ≤ s → ∀ D, ShellWeightedMarginals p (M r s) D) :
    CollisionLiftIntegrable p M := by
  intro r s n hr hs u v a
  obtain ⟨_, D, hu, _⟩ := u.property
  obtain ⟨_, E, hv, _⟩ := v.property
  have hu' : boundedEnergy x (max D E) u := (boundedEnergy_iff _ _).mpr fun n =>
    ((boundedEnergy_iff D _).mp hu n).mono fun _ hk h => hk ((le_max_left D E).trans_lt h)
  have hv' : boundedEnergy x (max D E) v := (boundedEnergy_iff _ _).mpr fun n =>
    ((boundedEnergy_iff E _).mp hv n).mono fun _ hk h => hk ((le_max_right D E).trans_lt h)
  have : SigmaFinite (p.measure r s) := conservation_sigmaFinite (p.coarea r s hr hs)
  have hi := integrable_spectator_contraction_of_weightedMarginals p hr hs (M r s) (hm r s)
    (hd r s hr hs (max D E)) u v hu' hv' a
  exact ⟨hi.prod_right_ae, hi.integral_prod_left⟩

theorem signedCollisionLiftIntegrable_of_weightedMarginals (p : Packets x) (A : CollisionData)
    (hd : ∀ r s, 2 ≤ r → 2 ≤ s → ∀ D, ShellWeightedMarginals p (prescribedBlock A c false r s) D) :
    CollisionLiftIntegrable p (prescribedBlock A c false) :=
  collisionLiftIntegrable_of_weightedMarginals p _ (fun _ _ => measurable_prescribedBlock A c false) hd

end QG.Scalar.Scattering
