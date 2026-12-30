import QG.Scalar.Scattering.Collision.Angular.PairHardLeading
import QG.Scalar.Scattering.Collision.Occupation.WeightedMarkPairing

/-! Hard packet pairings for the conserving two-body coarea measure. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology ComplexConjugate ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

def permutedShellSet {n : ℕ} (P : Set (Shell n)) : Set (Shell n) :=
  {p | ∃ σ : Equiv.Perm (Fin n), p ∘ σ ∈ P}

private theorem compact_permutedShellSet {n : ℕ} {P : Set (Shell n)} (hP : IsCompact P) :
    IsCompact (permutedShellSet P) := by
  have he : permutedShellSet P = ⋃ σ : Equiv.Perm (Fin n), (shellPermHomeomorph σ.symm) '' P := by
    ext p
    simp only [permutedShellSet, mem_ofPred_eq, mem_iUnion, mem_image, shellPermHomeomorph_apply]
    constructor
    · rintro ⟨σ, hσ⟩
      refine ⟨σ, p ∘ σ, hσ, ?_⟩
      funext i
      simp
    · rintro ⟨σ, q, hq, rfl⟩
      refine ⟨σ, ?_⟩
      convert hq using 1
      funext i
      simp
  rw [he]
  exact isCompact_iUnion fun σ => hP.image (shellPermHomeomorph σ.symm).continuous

theorem hard_permutedShellSet {r s : ℕ} {P : Set (Shell r)} {Q : Set (Shell s)}
    (h : Hard P Q) : Hard (permutedShellSet P) (permutedShellSet Q) := by
  obtain ⟨hP, hQ, δ, hδ, hp, hq, hvirtual⟩ := h
  have hlegs {n : ℕ} {R : Set (Shell n)}
      (hR : ∀ p ∈ R, (∀ i, δ ≤ ‖p i‖) ∧ δ ≤ invariantMass (total p)) :
      ∀ p ∈ permutedShellSet R, (∀ i, δ ≤ ‖p i‖) ∧ δ ≤ invariantMass (total p) := by
    rintro p ⟨σ, hσ⟩
    obtain ⟨h₁, h₂⟩ := hR _ hσ
    refine ⟨fun i => ?_, by simpa only [total_perm] using h₂⟩
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h₁ (σ.symm i)
  refine ⟨compact_permutedShellSet hP, compact_permutedShellSet hQ, δ, hδ, hlegs hp, hlegs hq, ?_⟩
  rintro p ⟨σ, hσ⟩ q ⟨τ, hτ⟩ hcons B hB
  let e : PairIndex r s ≃ PairIndex r s := Equiv.sumCongr σ τ
  have hk : signedLegs (p ∘ σ) (q ∘ τ) = signedLegs p q ∘ e := by
    funext i
    cases i <;> rfl
  have hcon' : ∑ l, signedLegs (p ∘ σ) (q ∘ τ) l = 0 := by
    rw [signedLegs_sum_eq, total_perm, total_perm, ← signedLegs_sum_eq]
    exact hcons
  have hB' : e.symm.finsetCongr B ∈ internal (PairIndex r s) := by
    simpa only [internal, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Equiv.finsetCongr_apply, Finset.card_map] using hB
  have hh := hvirtual _ hσ _ hτ hcon' _ hB'
  rw [hk] at hh
  have hmass : squareMass (signedLegs p q ∘ e) (e.symm.finsetCongr B) =
      squareMass (signedLegs p q) B := by
    simp only [squareMass, Equiv.finsetCongr_apply, Finset.sum_map, Equiv.toEmbedding_apply,
      Function.comp_apply, Equiv.apply_symm_apply]
  rwa [hmass] at hh

private theorem pairHard_invariant_symmetrize (c : Constants) {n : ℕ}
    (u : Sector n) (k : Shell n) (hk : ∀ i, k i ≠ 0) :
    invariant c (symmetrize (cartesian c u)) k = symmetrize u k := by
  have hscale (σ : Equiv.Perm (Fin n)) : c.hbar • ((c.hbar⁻¹ • k) ∘ σ) = k ∘ σ :=
    congrArg (fun z : Shell n => z ∘ σ) (smul_inv_smul₀ c.quantum.ne' k)
  have hjac (σ : Equiv.Perm (Fin n)) : jac c (k ∘ σ) = jac c k :=
    Equiv.prod_comp σ (fun j => Real.sqrt ((2 * Real.pi) ^ 3 * 2 * ‖k j‖ / c.hbar ^ 3))
  have hpos : 0 < jac c k := by
    unfold jac
    exact Finset.prod_pos fun j _ => Real.sqrt_pos.mpr
      (div_pos (mul_pos (by positivity) (norm_pos_iff.mpr (hk j))) (pow_pos c.quantum _))
  funext i
  simp only [invariant, symmetrize, cartesian, hscale, hjac, ← Finset.sum_div]
  rw [← mul_div_assoc, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hpos.ne')]

private theorem pairHard_symmetrize_sq {c : Constants} {x : Realized c} (p : Packets x)
    {u : Sector 2} (hu : Ordered (cartesian c u)) (i : Spins 2) :
    (∫ k, ‖symmetrize (cartesian c u) k i‖^2) ≤ normSector (cartesian c u)^2 := by
  have hLp := (ordered_symmetrize hu).1
  have hi (j : Spins 2) : Integrable (fun k => ‖symmetrize (cartesian c u) k j‖^2) :=
    (hLp j).integrable_norm_pow (p := 2) (by decide)
  calc
    _ ≤ ∫ k, ∑ j, ‖symmetrize (cartesian c u) k j‖^2 :=
      integral_mono (hi i) (integrable_finsetSum _ fun j _ => hi j) fun k =>
        Finset.single_le_sum (fun j _ => sq_nonneg ‖symmetrize (cartesian c u) k j‖)
          (Finset.mem_univ i)
    _ = ‖p.inject 2 u‖^2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), inject_inner p hu hu]
      exact (sectorInner_diag_re _).symm
    _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) (inject_norm_le_normSector p hu) 2

private theorem pairHard_project_sq {c : Constants} {x : Realized c} (p : Packets x)
    {ρ : Measure (Shell 2 × Shell 2)} {f : Shell 2 × Shell 2 → Shell 2}
    (hf : Measurable f) {C J : ℝ} (hC : 0 ≤ C) (_hJ : 0 ≤ J)
    (hdom : ρ.map f ≤ ENNReal.ofReal C • volume)
    (hleg : ∀ᵐ z ∂ρ, ∀ i, f z i ≠ 0) (hjac : ∀ᵐ z ∂ρ, ‖jac c (f z)‖ ≤ J)
    {u : Sector 2} (hu : Ordered (cartesian c u)) (i : Spins 2) :
    let g := fun z => ‖symmetrize u (f z) i‖
    MemLp g 2 ρ ∧ (∫ z, g z^2 ∂ρ) ≤
      (J^2 * (C * |(c.hbar⁻¹ ^ Module.finrank ℝ (Shell 2))⁻¹|)) * normSector (cartesian c u)^2 := by
  intro g
  let b : Shell 2 × Shell 2 → Shell 2 := fun z => c.hbar⁻¹ • f z
  let F : Shell 2 → ℂ := fun k => symmetrize (cartesian c u) k i
  let L := C * |(c.hbar⁻¹ ^ Module.finrank ℝ (Shell 2))⁻¹|
  have hL : 0 ≤ L := by positivity
  have hb : Measurable b := (measurable_const_smul _).comp hf
  have hbdom : ρ.map b ≤ ENNReal.ofReal L • volume := by
    change ρ.map ((fun k : Shell 2 => c.hbar⁻¹ • k) ∘ f) ≤ _
    rw [← Measure.map_map (measurable_const_smul _) hf]
    refine (Measure.map_mono hdom (measurable_const_smul c.hbar⁻¹)).trans_eq ?_
    rw [Measure.map_smul, Measure.map_addHaar_smul volume (inv_ne_zero c.quantum.ne'),
      smul_smul, ← ENNReal.ofReal_mul hC]
    exact (measurable_const_smul c.hbar⁻¹).aemeasurable
  have hF : MemLp F 2 volume := (ordered_symmetrize hu).1 i
  have hFm := hF.of_measure_le_smul ENNReal.ofReal_ne_top hbdom
  have hproj : MemLp (F ∘ b) 2 ρ := hFm.comp_of_map hb.aemeasurable
  have hpull : (∫ z, ‖F (b z)‖^2 ∂ρ) ≤ L * (∫ k, ‖F k‖^2) := by
    have ha : AEStronglyMeasurable (fun k => ‖F k‖^2) (ρ.map b) :=
      hFm.aestronglyMeasurable.norm.pow 2
    rw [← integral_map hb.aemeasurable ha]
    have hi := (hF.integrable_norm_pow (p := 2) (by decide)).smul_measure
      (c := ENNReal.ofReal L) ENNReal.ofReal_ne_top
    have hm := integral_mono_measure hbdom (ae_of_all _ fun k => sq_nonneg ‖F k‖) hi
    simpa only [integral_smul_measure, ENNReal.toReal_ofReal hL, smul_eq_mul] using hm
  have hgeq : g =ᵐ[ρ] fun z => ‖jac c (f z)‖ * ‖F (b z)‖ := by
    filter_upwards [hleg] with z hz
    change ‖symmetrize u (f z) i‖ = _
    rw [← pairHard_invariant_symmetrize c u (f z) hz]
    simp only [invariant, norm_mul, Complex.norm_real, F, b]
  have hgmeas : AEStronglyMeasurable g ρ := by
    have hj : Measurable (fun z : Shell 2 × Shell 2 => ‖jac c (f z)‖) := by
      unfold jac
      fun_prop
    exact (hj.aestronglyMeasurable.mul hproj.aestronglyMeasurable.norm).congr hgeq.symm
  have hg_le : ∀ᵐ z ∂ρ, g z ≤ J * ‖F (b z)‖ := by
    filter_upwards [hgeq, hjac] with z he hz
    exact he.trans_le (mul_le_mul_of_nonneg_right hz (norm_nonneg _))
  have hg : MemLp g 2 ρ := by
    refine hproj.of_le_mul (c := J) hgmeas ?_
    filter_upwards [hg_le] with z hz
    exact (Real.norm_of_nonneg (norm_nonneg (symmetrize u (f z) i))).trans_le hz
  refine ⟨hg, ?_⟩
  have hi₁ := hg.integrable_norm_pow (p := 2) (by decide)
  have hi₁' : Integrable (fun z => g z^2) ρ := hi₁.congr (ae_of_all _ fun z =>
    congrArg (fun w : ℝ => w^2) (Real.norm_of_nonneg (norm_nonneg (symmetrize u (f z) i))))
  have hi₂ := (hproj.integrable_norm_pow (p := 2) (by decide)).const_mul (J^2)
  calc
    _ ≤ ∫ z, J^2 * ‖F (b z)‖^2 ∂ρ := by
      refine integral_mono_ae hi₁' hi₂ ?_
      filter_upwards [hg_le] with z hz
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hz 2
    _ ≤ J^2 * (L * (∫ k, ‖F k‖^2)) :=
      (integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left hpull (sq_nonneg _))
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (pairHard_symmetrize_sq p hu i) (by positivity)

theorem pairHard_contraction_bound {c : Constants} {x : Realized c} (p : Packets x)
    {P Q : Set (Shell 2)} (h : Hard P Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : KernelRS 2 2) (B : ℝ), 0 ≤ B →
      (∀ i j, Measurable (fun z : Shell 2 × Shell 2 => M z.1 z.2 i j)) →
      (∀ k ∈ permutedShellSet P, ∀ l ∈ permutedShellSet Q, total k = total l →
        ∀ i j, ‖M k l i j‖ ≤ B) →
      ∀ u v, supported P u → supported Q v →
        Integrable (contraction M (symmetrize u) (symmetrize v)) (p.measure 2 2) ∧
        ‖∫ z, contraction M (symmetrize u) (symmetrize v) z ∂p.measure 2 2‖ ≤
          C * B * normSector (cartesian c u) * normSector (cartesian c v) := by
  let μ := p.measure 2 2
  let S := permutedShellSet P ×ˢ permutedShellSet Q
  let ρ := μ.restrict S
  have hμ := p.coarea 2 2 (by decide) (by decide)
  have hmg := local_marginals hμ
  let hperm := hard_permutedShellSet h
  have hS : IsCompact S := hperm.1.prod hperm.2.1
  have hSm := hS.isClosed.measurableSet
  have hmass {K : Set (Shell 2)} {δ : ℝ} (hδ : 0 < δ)
      (hK : ∀ p ∈ K, (∀ i, δ ≤ ‖p i‖) ∧ δ ≤ invariantMass (total p)) :
      ∀ p ∈ K, massShell p := fun p hp =>
    ⟨fun i => norm_pos_iff.mp (hδ.trans_le ((hK p hp).1 i)), hδ.trans_le (hK p hp).2⟩
  obtain ⟨δ, hδ, hP, hQ, _⟩ := hperm.2.2
  obtain ⟨L, R, hleft, hright⟩ := hmg _ _ hperm.1 hperm.2.1 (hmass hδ hP) (hmass hδ hQ)
  have hL : ρ.map Prod.fst ≤ ENNReal.ofReal (max L 0) • volume :=
    hleft.trans (Measure.le_iff.mpr fun _ _ => by
      simp only [Measure.smul_apply, smul_eq_mul]
      gcongr; exact le_max_left _ _)
  have hR : ρ.map Prod.snd ≤ ENNReal.ofReal (max R 0) • volume :=
    hright.trans (Measure.le_iff.mpr fun _ _ => by
      simp only [Measure.smul_apply, smul_eq_mul]
      gcongr; exact le_max_left _ _)
  have hJ : Continuous (fun k : Shell 2 => ‖jac c k‖) := by
    unfold jac
    fun_prop
  obtain ⟨J₁, hJ₁⟩ := hperm.1.bddAbove_image hJ.continuousOn
  obtain ⟨J₂, hJ₂⟩ := hperm.2.1.bddAbove_image hJ.continuousOn
  let H := |(c.hbar⁻¹ ^ Module.finrank ℝ (Shell 2))⁻¹|
  let C₁ := (max J₁ 0)^2 * (max L 0 * H)
  let C₂ := (max J₂ 0)^2 * (max R 0 * H)
  let K := (Fintype.card (Spins 2) : ℝ)^2 * (Real.sqrt C₁ * Real.sqrt C₂)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro M B hB hm hbound u v hu hv
  obtain ⟨hou, hov⟩ := hard_cartesian c h hu hv
  have hprojL (i : Spins 2) := pairHard_project_sq p measurable_fst (le_max_right L 0)
    (le_max_right J₁ 0) hL
    ((ae_restrict_of_ae (s := S) hμ.1).mono fun z hz => hz.1.1)
    ((ae_restrict_mem hSm).mono fun z hz =>
      (hJ₁ (mem_image_of_mem _ hz.1)).trans (le_max_left _ _)) hou i
  have hprojR (j : Spins 2) := pairHard_project_sq p measurable_snd (le_max_right R 0)
    (le_max_right J₂ 0) hR
    ((ae_restrict_of_ae (s := S) hμ.1).mono fun z hz => hz.2.1.1)
    ((ae_restrict_mem hSm).mono fun z hz =>
      (hJ₂ (mem_image_of_mem _ hz.2)).trans (le_max_left _ _)) hov j
  let F (i : Spins 2) (z : Shell 2 × Shell 2) := ‖symmetrize u z.1 i‖
  let G (j : Spins 2) (z : Shell 2 × Shell 2) := ‖symmetrize v z.2 j‖
  let f (i j : Spins 2) (z : Shell 2 × Shell 2) :=
    conj (symmetrize v z.2 j) * M z.1 z.2 i j * symmetrize u z.1 i
  obtain ⟨hπ, hρ⟩ := ae_shell_projections hμ hmg
  have hterm (i j : Spins 2) : Integrable (f i j) ρ ∧
      ‖∫ z, f i j z ∂ρ‖ ≤ B * (Real.sqrt C₁ * normSector (cartesian c u)) *
        (Real.sqrt C₂ * normSector (cartesian c v)) := by
    have hf : AEStronglyMeasurable (f i j) ρ := by
      exact ((((ordered_symmetrize hv.1).1 j).aestronglyMeasurable.comp_quasiMeasurePreserving hρ).star.mul
        (hm i j).aestronglyMeasurable |>.mul
          (((ordered_symmetrize hu.1).1 i).aestronglyMeasurable.comp_quasiMeasurePreserving hπ)).mono_ac
        Measure.restrict_le_self.absolutelyContinuous
    have hfg : Integrable (fun z => F i z * G j z) ρ :=
      (memLp_one_iff_integrable).mp ((hprojL i).1.mul (hprojR j).1)
    have hb : ∀ᵐ z ∂ρ, ‖f i j z‖ ≤ B * (F i z * G j z) := by
      filter_upwards [ae_restrict_mem hSm, ae_restrict_of_ae (s := S) hμ.1] with z hz hreg
      simp only [f, F, G, norm_mul, Complex.norm_conj]
      calc
        _ = ‖M z.1 z.2 i j‖ * (‖symmetrize u z.1 i‖ * ‖symmetrize v z.2 j‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hbound z.1 hz.1 z.2 hz.2 hreg.2.2 i j) (by positivity)
    have hIf := (hfg.const_mul B).mono' hf hb
    refine ⟨hIf, ?_⟩
    have hcs := integral_mul_le_sqrt_integral_sq_mul (hprojL i).1 (hprojR j).1
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    have hleftsq : Real.sqrt (∫ z, F i z^2 ∂ρ) ≤ Real.sqrt C₁ * normSector (cartesian c u) := by
      refine (Real.sqrt_le_sqrt (hprojL i).2).trans_eq ?_
      change Real.sqrt (C₁ * normSector (cartesian c u)^2) = _
      rw [Real.sqrt_mul (by dsimp only [C₁, H]; positivity), Real.sqrt_sq (show 0 ≤ normSector (cartesian c u) from Real.sqrt_nonneg _)]
    have hrightsq : Real.sqrt (∫ z, G j z^2 ∂ρ) ≤ Real.sqrt C₂ * normSector (cartesian c v) := by
      refine (Real.sqrt_le_sqrt (hprojR j).2).trans_eq ?_
      change Real.sqrt (C₂ * normSector (cartesian c v)^2) = _
      rw [Real.sqrt_mul (by dsimp only [C₂, H]; positivity), Real.sqrt_sq (show 0 ≤ normSector (cartesian c v) from Real.sqrt_nonneg _)]
    calc
      _ ≤ ∫ z, ‖f i j z‖ ∂ρ := norm_integral_le_integral_norm _
      _ ≤ ∫ z, B * (F i z * G j z) ∂ρ := integral_mono_ae hIf.norm (hfg.const_mul _) hb
      _ = B * (∫ z, F i z * G j z ∂ρ) := integral_const_mul _ _
      _ ≤ B * (Real.sqrt (∫ z, F i z^2 ∂ρ) * Real.sqrt (∫ z, G j z^2 ∂ρ)) :=
        mul_le_mul_of_nonneg_left hcs hB
      _ ≤ _ := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left (mul_le_mul hleftsq hrightsq (Real.sqrt_nonneg _) ?_) hB
        exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  let g := contraction M (symmetrize u) (symmetrize v)
  have hg : Integrable g ρ := integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hterm i j).1
  have he : S.indicator g =ᵐ[μ] g := by
    filter_upwards [hπ.ae (symmetrize_support hu), hρ.ae (symmetrize_support hv)] with z h₁ h₂
    by_cases hs : z ∈ S
    · exact indicator_of_mem hs _
    rw [indicator_of_notMem hs]
    by_cases hu₀ : symmetrize u z.1 = 0
    · simp [g, contraction, hu₀]
    by_cases hv₀ : symmetrize v z.2 = 0
    · simp [g, contraction, hv₀]
    exact (hs ⟨h₁ hu₀, h₂ hv₀⟩).elim
  refine ⟨((integrable_indicator_iff hSm).mpr hg).congr he, ?_⟩
  change ‖∫ z, g z ∂μ‖ ≤ _
  rw [← integral_congr_ae he, integral_indicator hSm]
  change ‖∫ z, ∑ i, ∑ j, f i j z ∂ρ‖ ≤ _
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => (hterm i j).1)]
  simp_rw [integral_finsetSum _ (fun j _ => (hterm _ j).1)]
  calc
    _ ≤ ∑ i, ∑ j, ‖∫ z, f i j z ∂ρ‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    _ ≤ ∑ _i : Spins 2, ∑ _j : Spins 2,
      B * (Real.sqrt C₁ * normSector (cartesian c u)) * (Real.sqrt C₂ * normSector (cartesian c v)) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hterm i j).2
    _ = _ := by simp only [K, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

private theorem pairHard_symmetrize_rescale (a : ℝ) (u : Sector 2) (k : Shell 2) (i : Spins 2) :
    symmetrize (rescalePacket a u) k i =
      (((a⁻¹ : ℝ)^2 : ℝ) : ℂ) * symmetrize u (a⁻¹ • k) i := by
  simp only [symmetrize, rescalePacket, ← Finset.mul_sum, mul_div_assoc]
  rfl

theorem pairHard_contraction_rescale {c : Constants} {x : Realized c} (p : Packets x)
    (M : KernelRS 2 2) (a : ℝ) (ha : 0 < a) (u v : Sector 2) :
    (∫ z, contraction M (symmetrize (rescalePacket a u))
      (symmetrize (rescalePacket a v)) z ∂p.measure 2 2) =
      ∫ z, contraction (fun k l => M (a • k) (a • l)) (symmetrize u) (symmetrize v) z ∂p.measure 2 2 := by
  let μ := p.measure 2 2
  let h := contraction (fun k l => M (a • k) (a • l)) (symmetrize u) (symmetrize v)
  let e : (Shell 2 × Shell 2) ≃ₜ (Shell 2 × Shell 2) :=
    Homeomorph.smulOfNeZero a⁻¹ (inv_ne_zero ha.ne')
  have hpoint (z : Shell 2 × Shell 2) :
      contraction M (symmetrize (rescalePacket a u)) (symmetrize (rescalePacket a v)) z =
        (((a⁻¹ : ℝ)^4 : ℝ) : ℂ) * h (a⁻¹ • z) := by
    simp only [contraction, pairHard_symmetrize_rescale, map_mul, Complex.conj_ofReal, h,
      Prod.smul_fst, Prod.smul_snd, smul_inv_smul₀ ha.ne', Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by push_cast; ring
  have hI : (∫ z, h (a⁻¹ • z) ∂μ) = (a^4 : ℝ) • ∫ z, h z ∂μ := by
    change (∫ z, h (e z) ∂μ) = _
    rw [← e.measurableEmbedding.integral_map h]
    change (∫ z, h z ∂μ.map (fun z => a⁻¹ • z)) = _
    rw [conservation_dilate_map (p.coarea 2 2 (by decide) (by decide)) a ha,
      show a^(2*(2+2)) / a^4 = a^4 by norm_num; field_simp [ha.ne'], integral_smul_measure,
      ENNReal.toReal_ofReal (pow_nonneg ha.le _)]
  rw [integral_congr_ae (ae_of_all _ hpoint), integral_const_mul, hI, Complex.real_smul,
    ← mul_assoc, ← Complex.ofReal_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ ha.ne'),
    Complex.ofReal_one, one_mul]

end QG.Scalar.Scattering
