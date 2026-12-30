import QG.Scalar.Scattering.Radial.OccupationRestWave
import QG.Scalar.Scattering.LateTime.Groups.LogMassReconstruct

/-! The canonical rest wave maps every ordered Cartesian square-integrable
sector to the physical product L² space. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal
namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

private theorem jac_pos_of_legs (c : Constants) {n : ℕ} {p : Shell n}
    (hp : ∀ j, p j ≠ 0) : 0 < jac c p := by
  unfold jac
  refine Finset.prod_pos fun j _ => Real.sqrt_pos.2 ?_
  have hj := norm_pos_iff.mpr (hp j)
  exact div_pos (mul_pos (by positivity) hj) (pow_pos c.quantum _)

theorem ae_cartesian_invariant (c : Constants) {n : ℕ} (f : Sector n) :
    cartesian c (invariant c f) =ᵐ[volume] f := by
  filter_upwards [ae_shell_leg_ne_zero n] with k hk
  have hj : 0 < jac c (c.hbar • k) := jac_pos_of_legs c
    (fun j => smul_ne_zero c.quantum.ne' (hk j))
  funext i
  simp only [cartesian, invariant, inv_smul_smul₀ c.quantum.ne']
  exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hj.ne')

theorem ae_invariant_cartesian (c : Constants) (n : ℕ) (u : Sector (2+n)) :
    invariant c (cartesian c u) =ᵐ[occupationPacketMeasure n] u := by
  have h := (ae_shell_leg_ne_zero (2+n)).filter_mono
    (withDensity_absolutelyContinuous (volume : Measure (Shell (2+n)))
      (fun p => ENNReal.ofReal (onShell p))).ae_le
  filter_upwards [h] with p hp
  funext i
  have hj := Complex.ofReal_ne_zero.mpr (jac_pos_of_legs c hp).ne'
  simp only [invariant, cartesian, smul_smul, mul_inv_cancel₀ c.quantum.ne', one_smul]
  exact mul_div_cancel₀ _ hj

private theorem ae_invariant_congr (c : Constants) (n : ℕ) {f g : Sector (2+n)}
    (h : f =ᵐ[volume] g) :
    invariant c f =ᵐ[occupationPacketMeasure n] invariant c g := by
  have hp := (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell (2+n)))
    (inv_ne_zero c.quantum.ne')).ae h
  have hq := hp.filter_mono (withDensity_absolutelyContinuous (volume : Measure (Shell (2+n)))
    (fun p => ENNReal.ofReal (onShell p))).ae_le
  filter_upwards [hq] with p he
  funext i
  simp only [invariant, he]

private theorem ae_invariant_screen (c : Constants) (n : ℕ) {f : Sector (2+n)}
    (h : ∀ᵐ k ∂volume, SpinScreened k (f k)) :
    ∀ᵐ p ∂occupationPacketMeasure n, SpinScreened p (invariant c f p) := by
  have hp := (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell (2+n)))
    (inv_ne_zero c.quantum.ne')).ae h
  have hq := hp.filter_mono (withDensity_absolutelyContinuous (volume : Measure (Shell (2+n)))
    (fun p => ENNReal.ofReal (onShell p))).ae_le
  filter_upwards [hq] with p hps
  unfold invariant
  exact spinScreened_const_mul _ ((spinScreened_smul_momenta_iff
    (inv_ne_zero c.quantum.ne') (p := p) (v := f (c.hbar⁻¹ • p))).1 hps)

private theorem measurable_invariant_component (c : Constants) {n : ℕ} {f : Sector n}
    {i : Spins n} (hf : Measurable (fun p => f p i)) :
    Measurable (fun p => invariant c f p i) := by
  have hj : Measurable (fun p : Shell n => (jac c p : ℂ)) := by
    unfold jac
    fun_prop
  have hs : Measurable (fun p : Shell n => c.hbar⁻¹ • p) := measurable_const_smul _
  exact hj.mul (hf.comp hs)

theorem lintegral_occupationRestWave_invariant_norm_sq (c : Constants) (ϑ : Cutoff) (n : ℕ)
    {f : Sector (2+n)} (hf : ∀ i, Measurable (fun p => f p i))
    (hs : ∀ᵐ k ∂volume, SpinScreened k (f k)) :
    (∫⁻ z : OccupationLogMassSpace n, ENNReal.ofReal
        (∑ i : Spins (2+n), ‖restWave ϑ z.1.1 z.1.2 (invariant c f) z.2 i‖ ^ 2)
        ∂occupationLogMassProduct n) =
      ∫⁻ k, ENNReal.ofReal (∑ i : Spins (2+n), ‖f k i‖ ^ 2) := by
  rw [lintegral_occupationRestWave_norm_sq ϑ n (fun i => measurable_invariant_component c (hf i))
    (ae_invariant_screen c n hs)]
  let F : Shell (2+n) → ℝ≥0∞ := fun p => ENNReal.ofReal (∑ i : Spins (2+n), ‖f p i‖ ^ 2)
  have hF : Measurable F :=
    (Finset.measurable_sum _ fun i _ => (hf i).norm.pow_const _).ennreal_ofReal
  rw [← lintegral_occupationPacketMeasure_cartesian c n hF]
  refine lintegral_congr fun p => ?_
  simp only [invariant, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    ← Finset.mul_sum, ENNReal.ofReal_mul (sq_nonneg (jac c p)), F]

theorem memLp_two_iff_ofReal_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hf : Measurable f) :
    MemLp f 2 μ ↔ (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ) < ⊤ := by
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
    (by norm_num) (by norm_num) hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem ae_occupationRestWave_congr (ϑ : Cutoff) (n : ℕ) {u v : Sector (2+n)}
    (h : u =ᵐ[occupationPacketMeasure n] v) :
    ∀ᵐ z : OccupationLogMassSpace n ∂occupationLogMassProduct n,
      restWave ϑ z.1.1 z.1.2 u z.2 = restWave ϑ z.1.1 z.1.2 v z.2 := by
  filter_upwards [(quasiMeasurePreserving_occupationLogMassShell ϑ n).ae h] with z hz
  have he : u (shellAt z.1.2 (massAt ϑ z.2) (momentumAt ϑ z.1.1 z.2)) =
      v (shellAt z.1.2 (massAt ϑ z.2) (momentumAt ϑ z.1.1 z.2)) := hz
  funext i
  simp only [restWave, he]

private theorem measurable_sector_representative {n : ℕ} {f : Sector n}
    (hf : ∀ i, MemLp (fun p => f p i) 2 volume) :
    ∃ g : Sector n, (∀ i, Measurable (fun p => g p i)) ∧ f =ᵐ[volume] g := by
  let h (i : Spins n) := (hf i).aestronglyMeasurable.aemeasurable
  let g (p : Shell n) (i : Spins n) := (h i).mk (fun p => f p i) p
  have hm (i : Spins n) : Measurable (fun p => g p i) := (h i).measurable_mk
  have he : ∀ᵐ p ∂volume, ∀ i, f p i = g p i := by
    rw [ae_all_iff]
    exact fun i => (h i).ae_eq_mk
  exact ⟨g, hm, he.mono fun p hp => funext hp⟩

theorem memLp_occupationRestWave_of_ordered (c : Constants) (ϑ : Cutoff) (n : ℕ)
    {u : Sector (2+n)} (hu : Ordered (cartesian c u)) (i : Spins (2+n)) :
    MemLp (fun z : OccupationLogMassSpace n => restWave ϑ z.1.1 z.1.2 u z.2 i) 2
      (occupationLogMassProduct n) := by
  obtain ⟨f, hf, he⟩ := measurable_sector_representative hu.1
  have hs : ∀ᵐ k ∂volume, SpinScreened k (f k) := by
    filter_upwards [he, hu.2] with k hEq hk
    rw [← hEq]
    exact fun j i => hk i j
  have hμ : u =ᵐ[occupationPacketMeasure n] invariant c f :=
    (ae_invariant_cartesian c n u).symm.trans (ae_invariant_congr c n he)
  have hprod := (ae_occupationRestWave_congr ϑ n hμ).mono (fun _ h => congrFun h i)
  refine MemLp.ae_eq (Filter.EventuallyEq.symm hprod) ?_
  rw [memLp_two_iff_ofReal_sq (measurable_occupationRestWave ϑ
    (fun i => measurable_invariant_component c (hf i)) i)]
  calc
    _ ≤ ∫⁻ z : OccupationLogMassSpace n, ENNReal.ofReal
        (∑ j : Spins (2+n), ‖restWave ϑ z.1.1 z.1.2 (invariant c f) z.2 j‖ ^ 2)
        ∂occupationLogMassProduct n := by
      refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_
      exact Finset.single_le_sum (f := fun j : Spins (2+n) =>
        ‖restWave ϑ z.1.1 z.1.2 (invariant c f) z.2 j‖ ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    _ = ∫⁻ k, ENNReal.ofReal (∑ j : Spins (2+n), ‖f k j‖ ^ 2) :=
      lintegral_occupationRestWave_invariant_norm_sq c ϑ n hf hs
    _ < ⊤ := by
      simp_rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => sq_nonneg ‖f _ j‖)]
      rw [lintegral_finsetSum _ (fun j _ => ((hf j).norm.pow_const 2).ennreal_ofReal)]
      apply ENNReal.sum_lt_top.mpr
      intro j _
      exact (memLp_two_iff_ofReal_sq (hf j)).mp
        (MemLp.ae_eq (he.mono fun _ h => congrFun h j) (hu.1 j))

theorem lintegral_occupationRestWave_cartesian_norm_sq (c : Constants) (ϑ : Cutoff) (n : ℕ)
    {u : Sector (2+n)} (hu : Ordered (cartesian c u)) :
    (∫⁻ z : OccupationLogMassSpace n,
      ENNReal.ofReal (∑ i : Spins (2+n), ‖restWave ϑ z.1.1 z.1.2 u z.2 i‖ ^ 2)
        ∂occupationLogMassProduct n) =
      ∫⁻ k, ENNReal.ofReal (∑ i : Spins (2+n), ‖cartesian c u k i‖ ^ 2) := by
  obtain ⟨f, hf, he⟩ := measurable_sector_representative hu.1
  have hs : ∀ᵐ k ∂volume, SpinScreened k (f k) := by
    filter_upwards [he, hu.2] with k hEq hk
    rw [← hEq]
    exact fun j i => hk i j
  have hμ : u =ᵐ[occupationPacketMeasure n] invariant c f :=
    (ae_invariant_cartesian c n u).symm.trans (ae_invariant_congr c n he)
  calc
    _ = ∫⁻ z : OccupationLogMassSpace n,
        ENNReal.ofReal (∑ i : Spins (2+n), ‖restWave ϑ z.1.1 z.1.2 (invariant c f) z.2 i‖ ^ 2)
          ∂occupationLogMassProduct n := by
      apply lintegral_congr_ae
      filter_upwards [ae_occupationRestWave_congr ϑ n hμ] with z hz
      rw [hz]
    _ = ∫⁻ k, ENNReal.ofReal (∑ i : Spins (2+n), ‖f k i‖ ^ 2) :=
      lintegral_occupationRestWave_invariant_norm_sq c ϑ n hf hs
    _ = _ := lintegral_congr_ae (he.mono fun k hk => by rw [hk])

end QG.Scalar.Scattering
