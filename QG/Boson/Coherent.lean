import QG.Boson.Polarize

/-! Exponential vectors in the completed sectors of Volume I. Pairing gives the exponential
series, and its uniqueness separates the occupations. Within one occupation we then use
real polarization and spin tests. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace NNReal ENNReal
namespace QG.Boson
open ScalarModel

variable {H : Hilbert} {hbar : ℝ} {f g : Amp} {n : ℕ}

theorem product_screen {f : Fin n → Amp} (hf : ∀ j, Amplitude (f j)) :
    ∀ᵐ k ∂volume, ∀ i j, Screen (k j) fun a => productSector f k (Function.update i j a) := by
  have ha : ∀ᵐ k : Shell n ∂volume, ∀ j, Screen (k j) (f j (k j)) :=
    ae_all_iff.mpr fun j => (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin n => (volume : Measure Space3)) j).ae (hf j).2
  filter_upwards [ha] with k hk i j
  let c := ∏ l ∈ Finset.univ.erase j, f l (k l) (i l)
  have he : (fun a => productSector f k (Function.update i j a)) = c • f j (k j) := by
    funext a
    rw [productSector, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j),
      Function.update_self, Pi.smul_apply, smul_eq_mul]
    exact congrArg (· * f j (k j) a) (Finset.prod_congr rfl fun l hl => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)])
  rw [he]
  exact screen_smul _ (hk j)

theorem exponential_valid (hf : Amplitude f) (n : ℕ) : SymmetricSector (exponentialSector f n) := by
  have hp : ∀ _ : Fin n, Amplitude f := fun _ => hf
  refine ⟨fun i => ?_, fun σ => ae_of_all _ fun k i => ?_, ?_⟩
  · simpa only [productSector, exponentialSector, div_eq_mul_inv] using
      (product_mem (f := fun _ => f) hp i).mul_const (Real.sqrt n.factorial : ℂ)⁻¹
  · rw [exponentialSector, exponentialSector]
    exact congrArg (· / (Real.sqrt n.factorial : ℂ)) (Equiv.prod_comp σ fun j => f (k j) (i j))
  · filter_upwards [product_screen (f := fun _ => f) hp] with k hk i j
    simpa only [exponentialSector, productSector, Pi.smul_def, smul_eq_mul, div_eq_inv_mul] using
      screen_smul (Real.sqrt n.factorial : ℂ)⁻¹ (hk i j)

theorem sector_smul_left (z : ℂ) (v w : Sector n) :
    sectorInner (z • v) w = conj z * sectorInner v w := by
  simp only [sectorInner, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum,
    integral_const_mul]

theorem sector_smul_right (z : ℂ) (v w : Sector n) :
    sectorInner v (z • w) = z * sectorInner v w := by
  simp only [sectorInner, Pi.smul_apply, smul_eq_mul, mul_left_comm _ z, ← Finset.mul_sum,
    integral_const_mul]

theorem exponential_factor (f : Amp) (n : ℕ) :
    exponentialSector f n =
      (Real.sqrt n.factorial : ℂ)⁻¹ • productSector (fun _ : Fin n => f) := by
  funext k i
  simp only [exponentialSector, productSector, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]

theorem exponential_scale (z : ℂ) (f : Amp) (n : ℕ) :
    exponentialSector (z • f) n = z ^ n • exponentialSector f n := by
  funext k i
  simp only [exponentialSector, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_div_assoc]

theorem exponential_inner (f g : Amp) (n : ℕ) :
    sectorInner (exponentialSector f n) (exponentialSector g n) =
      pairAmp f g ^ n / n.factorial := by
  rw [exponential_factor, exponential_factor, sector_smul_left, sector_smul_right, product_inner]
  have he : (Real.sqrt n.factorial : ℂ) * (Real.sqrt n.factorial : ℂ) = n.factorial := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_natCast]
  rw [map_inv₀, Complex.conj_ofReal, ← mul_assoc, ← mul_inv, he, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, div_eq_inv_mul]

theorem exponential_sum (f g : Amp) :
    HasSum (fun n => sectorInner (exponentialSector f n) (exponentialSector g n))
      (Complex.exp (pairAmp f g)) := by
  simp_rw [exponential_inner, Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp _

/-- Uniqueness is used on scalar series of Hilbert pairings. -/
theorem power_coeff_zero {a : ℕ → ℂ} (h : ∀ z : ℂ, HasSum (fun n => a n * z ^ n) 0) (n : ℕ) :
    a n = 0 := by
  let p := FormalMultilinearSeries.ofScalars ℂ a
  have hs : Summable a := by simpa using (h 1).summable
  have hr : 1 ≤ p.radius := by
    have hnorm : Summable (fun j => ‖p j‖ * ((1 : ℝ≥0) : ℝ) ^ j) := by
      simpa only [p, FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one, one_pow, mul_one]
        using hs.norm
    simpa using p.le_radius_of_summable hnorm
  have hp : HasFPowerSeriesAt 0 p 0 := by
    refine ⟨1, hr, by norm_num, ?_⟩
    intro z _
    simpa only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, Pi.zero_apply]
      using h z
  simpa only [p, FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one]
    using hp.apply_eq_zero n 1

namespace Sectors

variable (S : Sectors H)

/-- Representatives outside the amplitude subspace are unused. -/
def expVec (f : Amp) : H.E := by
  classical
  exact if hf : Amplitude f then
    (S.full (exponentialSector f) (exponential_valid hf)
      (Complex.hasSum_re (exponential_sum f f)).summable).choose else 0

theorem exponential (hf : Amplitude f) (n : ℕ) :
    S.wave n (S.expVec f) =ᵐ[volume] exponentialSector f n := by
  rw [expVec, dite_eq_left hf]
  exact (S.full (exponentialSector f) (exponential_valid hf)
    (Complex.hasSum_re (exponential_sum f f)).summable).choose_spec n

theorem coherent_pair (hf : Amplitude f) (hg : Amplitude g) :
    ⟪S.expVec f, S.expVec g⟫_ℂ = Complex.exp (pairAmp f g) := by
  apply (S.inner _ _).unique
  exact (exponential_sum f g).congr_fun fun n =>
    sectorInner_congr (S.exponential hf n) (S.exponential hg n)

theorem ext {v w : H.E} (he : ∀ n, S.wave n v =ᵐ[volume] S.wave n w) : v = w := by
  apply ext_inner_left ℂ
  intro u
  apply (S.inner u v).unique
  exact (S.inner u w).congr_fun fun n => sectorInner_congr EventuallyEq.rfl (he n)

theorem zero_of_wave (v : H.E) (hz : ∀ n, S.wave n v =ᵐ[volume] 0) : v = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  apply (S.inner v v).unique
  apply hasSum_zero.congr_fun
  intro n
  apply integral_eq_zero_of_ae
  filter_upwards [hz n] with k hk
  simp [hk]

theorem sector_coeff_zero (v : H.E) (hf : Amplitude f)
    (hz : ∀ z : ℂ, ⟪S.expVec (z • f), v⟫_ℂ = 0) (n : ℕ) :
    sectorInner (productSector (fun _ : Fin n => f)) (S.wave n v) = 0 := by
  let a := fun m => sectorInner (exponentialSector f m) (S.wave m v)
  have h (z : ℂ) : HasSum (fun m => a m * z ^ m) 0 := by
    rw [← hz (conj z)]
    apply (S.inner _ _).congr_fun
    intro m
    rw [sectorInner_congr (S.exponential (amplitude_smul _ hf) m) EventuallyEq.rfl,
      exponential_scale, sector_smul_left, map_pow, starRingEnd_self_apply, mul_comm]
  have hn : sectorInner (exponentialSector f n) (S.wave n v) = 0 := power_coeff_zero h n
  rw [exponential_factor, sector_smul_left] at hn
  exact (mul_eq_zero.mp hn).resolve_left (by
    rw [map_inv₀, Complex.conj_ofReal]
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by positivity)).ne'))

theorem expVec_total : Dense (Submodule.span ℂ
    (S.expVec '' {f | Amplitude f}) : Set H.E) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_eq_bot_iff]
  apply (Submodule.eq_bot_iff _).mpr
  intro v hv
  apply S.zero_of_wave
  intro n
  refine sector_zero_of_powers (S.valid n v) fun f hf => S.sector_coeff_zero v hf ?_ n
  intro z
  apply (Submodule.mem_orthogonal _ _).mp hv
  exact Submodule.le_topologicalClosure _
    (Submodule.subset_span ⟨_, amplitude_smul z hf, rfl⟩)

end Sectors
end QG.Boson
