import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountContract
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountFockContact
import QG.Boson.Removal.Normal
import QG.Boson.Coordinates

/-! One-leg annihilation in a fixed physical occupation sector. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Removal

open private countContract_ae countContract_rows count_raw_memLp
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountContract

private theorem countSingleRaw_sq {n : ℕ} {u : Sector (1+n)} (hu : SymmetricSector u) :
    (∫ p : Modes 1 × Modes n, ‖raw u p.1 p.2‖ ^ 2 ∂(dm 1).prod (dm n)) =
      (n+1 : ℝ) * (sectorInner u u).re := by
  have hn : (((1+n).factorial : ℝ) / n.factorial) = n + 1 := by
    rw [Nat.add_comm 1 n, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      mul_div_cancel_right₀ _ (by positivity)]
  simp only [raw, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, hn, Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) + 1)]
  rw [integral_const_mul, ← sector_integral_sq hu]
  let g (p : Modes (1+n)) := ‖u p.1 p.2‖ ^ 2
  have h := join_preserving 1 n
  have hg : AEStronglyMeasurable g (dm (1+n)) :=
    (sector_memLp hu).aestronglyMeasurable.norm.pow 2
  rw [← h.map_eq] at hg
  exact congrArg ((n+1 : ℝ) * ·)
    ((integral_map h.measurable.aemeasurable hg).symm.trans (by rw [h.map_eq]))

private def countSingleWave (n : ℕ) (u : Sector n) (m : ℕ) : Sector m :=
  if h : m = n then h.symm ▸ u else 0

private theorem countSingleWave_same {n : ℕ} (u : Sector n) : countSingleWave n u n = u := by
  simp [countSingleWave]

private theorem countSingleWave_other {m n : ℕ} (h : m ≠ n) (u : Sector n) :
    countSingleWave n u m = 0 := dite_eq_right h

private theorem countSingleWave_valid {n : ℕ} {u : Sector n} (hu : SymmetricSector u) (m : ℕ) :
    SymmetricSector (countSingleWave n u m) := by
  by_cases h : m = n
  · subst m
    rwa [countSingleWave_same]
  · rw [countSingleWave_other h]
    refine ⟨fun _ => ?_, fun _ => ae_of_all _ fun _ _ => rfl,
      ae_of_all _ fun k _ j => screen_zero (k j)⟩
    change MemLp (0 : Shell m → ℂ) 2 volume
    exact MemLp.zero

private theorem countSingleWave_inner_zero {m n : ℕ} (h : m ≠ n) (u : Sector n) :
    sectorInner (countSingleWave n u m) (countSingleWave n u m) = 0 := by
  rw [countSingleWave_other h]
  simp [sectorInner]

variable {H : Hilbert} (S : Sectors H)

private theorem countSingleVector_exists {n : ℕ} {u : Sector n} (hu : SymmetricSector u) :
    ∃ v : H.E, ∀ m, S.wave m v =ᵐ[volume] countSingleWave n u m := by
  refine S.full _ (countSingleWave_valid hu) (summable_of_ne_finset_zero (s := {n}) fun m hm => ?_)
  rw [countSingleWave_inner_zero (by simpa only [Finset.mem_singleton] using hm),
    Complex.zero_re]

private def countSingleVector {n : ℕ} {u : Sector n} (hu : SymmetricSector u) : H.E :=
  (countSingleVector_exists S hu).choose

private theorem countSingleVector_wave {n : ℕ} {u : Sector n} (hu : SymmetricSector u) (m : ℕ) :
    S.wave m (countSingleVector S hu) =ᵐ[volume] countSingleWave n u m :=
  (countSingleVector_exists S hu).choose_spec m

private theorem countSingleVector_norm_sq {n : ℕ} {u : Sector n} (hu : SymmetricSector u) :
    ‖countSingleVector S hu‖ ^ 2 = (sectorInner u u).re := by
  have h := Complex.hasSum_re (S.inner (countSingleVector S hu) (countSingleVector S hu))
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, Complex.ofReal_re] at h
  rw [← h.tsum_eq]
  simp_rw [fun m => sectorInner_congr (countSingleVector_wave S hu m) (countSingleVector_wave S hu m)]
  rw [tsum_eq_single n, countSingleWave_same]
  intro m hm
  rw [countSingleWave_inner_zero hm, Complex.zero_re]

private def countAnnihilationVector (n : ℕ) {K : Modes 1 → ℂ} (hK : MemLp K 2 (dm 1))
    (v : H.E) : H.E :=
  countSingleVector S (relativeEntry_countContract_valid (S.valid (1+n) v) hK)

private theorem countAnnihilationVector_norm (n : ℕ) {K : Modes 1 → ℂ}
    (hK : MemLp K 2 (dm 1)) (v : H.E) :
    ‖countAnnihilationVector S n hK v‖ ≤
      Real.sqrt (∫ a, ‖K a‖ ^ 2 ∂dm 1) * Real.sqrt (n+1) * ‖v‖ := by
  have hu := S.valid (1+n) v
  have h := (relativeEntry_countContract_sq hu hK).2
  have hout := relativeEntry_countContract_valid hu hK
  change ‖countSingleVector S hout‖ ≤ _
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [countSingleVector_norm_sq, ← sector_integral_sq hout, mul_pow, mul_pow,
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _), Real.sq_sqrt (by positivity)]
  rw [countSingleRaw_sq hu] at h
  refine h.trans ?_
  rw [mul_assoc]
  gcongr
  exact ((Complex.hasSum_re (S.inner v v)).summable.le_tsum (1+n)
    (fun m _ => by rw [← sector_integral_sq (S.valid m v)]; positivity)).trans_eq
    (by simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, Complex.ofReal_re] using (Complex.hasSum_re (S.inner v v)).tsum_eq)

private theorem countContract_add {n : ℕ} {K : Modes 1 → ℂ}
    (hK : MemLp K 2 (dm 1)) (v w : H.E) :
    relativeEntry_countContract K (S.wave (1+n) (v+w)) =ᵐ[volume]
      relativeEntry_countContract K (S.wave (1+n) v) + relativeEntry_countContract K (S.wave (1+n) w) := by
  have hwave := countContract_ae (P := fun (a : Modes 1) (x : Modes n) =>
    S.wave (1+n) (v + w) (join a x).1 (join a x).2 =
      (S.wave (1+n) v + S.wave (1+n) w) (join a x).1 (join a x).2)
    (ae_join (d := 1) (n := n) (S.wave_add (1+n) v w))
  filter_upwards [hwave, countContract_rows (S.valid (1+n) v), countContract_rows (S.valid (1+n) w)]
    with q hq hv hw
  funext p
  change (∫ a, K a * raw (S.wave (1+n) (v+w)) a (q,p) ∂dm 1) =
    (∫ a, K a * raw (S.wave (1+n) v) a (q,p) ∂dm 1) +
      (∫ a, K a * raw (S.wave (1+n) w) a (q,p) ∂dm 1)
  have hvi : Integrable (fun a => K a * raw (S.wave (1+n) v) a (q,p)) (dm 1) :=
    hK.integrable_mul (hv p)
  have hwi : Integrable (fun a => K a * raw (S.wave (1+n) w) a (q,p)) (dm 1) :=
    hK.integrable_mul (hw p)
  rw [← integral_add hvi hwi]
  apply integral_congr_ae
  filter_upwards [hq p] with a ha
  dsimp only [Pi.add_apply] at ha
  simp only [raw, ha, mul_add]

private theorem countContract_smul {n : ℕ} {K : Modes 1 → ℂ} (z : ℂ) (v : H.E) :
    relativeEntry_countContract K (S.wave (1+n) (z • v)) =ᵐ[volume]
      z • relativeEntry_countContract K (S.wave (1+n) v) := by
  have hwave := countContract_ae (P := fun (a : Modes 1) (x : Modes n) =>
    S.wave (1+n) (z • v) (join a x).1 (join a x).2 =
      (z • S.wave (1+n) v) (join a x).1 (join a x).2)
    (ae_join (d := 1) (n := n) (S.wave_smul (1+n) z v))
  filter_upwards [hwave] with q hq
  funext p
  simp only [relativeEntry_countContract, Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hq p] with a ha
  simp only [Pi.smul_apply, smul_eq_mul] at ha
  rw [raw, ha, raw]
  ring

/-- A single occupation block of the physical annihilator, acting on the
original completed Fock carrier. The removed test is a covector kernel. -/
def relativeEntry_countAnnihilation (n : ℕ) {K : Modes 1 → ℂ} (hK : MemLp K 2 (dm 1)) : Op H := by
  let B : H.E →ₗ[ℂ] H.E := {
    toFun := countAnnihilationVector S n hK
    map_add' := fun v w => by
      apply S.ext
      intro m
      have hlin : countSingleWave n (relativeEntry_countContract K (S.wave (1+n) (v+w))) m =ᵐ[volume]
          countSingleWave n (relativeEntry_countContract K (S.wave (1+n) v)) m +
          countSingleWave n (relativeEntry_countContract K (S.wave (1+n) w)) m := by
        by_cases hm : m = n
        · subst m
          simpa only [countSingleWave_same] using countContract_add S hK v w
        · simp [countSingleWave_other hm]
      filter_upwards [countSingleVector_wave S
          (relativeEntry_countContract_valid (S.valid (1+n) (v+w)) hK) m,
        countSingleVector_wave S (relativeEntry_countContract_valid (S.valid (1+n) v) hK) m,
        countSingleVector_wave S (relativeEntry_countContract_valid (S.valid (1+n) w) hK) m,
        S.wave_add m (countAnnihilationVector S n hK v) (countAnnihilationVector S n hK w), hlin]
        with q h₁ h₂ h₃ h₄ h₅
      rw [h₄]
      rw [Pi.add_apply, show S.wave m (countAnnihilationVector S n hK (v+w)) q = _ from h₁,
        show S.wave m (countAnnihilationVector S n hK v) q = _ from h₂,
        show S.wave m (countAnnihilationVector S n hK w) q = _ from h₃]
      exact h₅
    map_smul' := fun z v => by
      apply S.ext
      intro m
      rw [RingHom.id_apply]
      have hlin : countSingleWave n (relativeEntry_countContract K (S.wave (1+n) (z • v))) m =ᵐ[volume]
          z • countSingleWave n (relativeEntry_countContract K (S.wave (1+n) v)) m := by
        by_cases hm : m = n
        · subst m
          simpa only [countSingleWave_same] using (countContract_smul S (n := n) (K := K) z v)
        · simp [countSingleWave_other hm]
      filter_upwards [countSingleVector_wave S (relativeEntry_countContract_valid (S.valid (1+n) (z • v)) hK) m,
        countSingleVector_wave S (relativeEntry_countContract_valid (S.valid (1+n) v) hK) m,
        S.wave_smul m z (countAnnihilationVector S n hK v), hlin] with q h₁ h₂ h₃ h₄
      rw [h₃, Pi.smul_apply, show S.wave m (countAnnihilationVector S n hK (z • v)) q = _ from h₁,
        show S.wave m (countAnnihilationVector S n hK v) q = _ from h₂]
      exact h₄ }
  exact B.mkContinuous _ (countAnnihilationVector_norm S n hK)

theorem relativeEntry_countAnnihilation_wave (n : ℕ) {K : Modes 1 → ℂ}
    (hK : MemLp K 2 (dm 1)) (v : H.E) :
    S.wave n (relativeEntry_countAnnihilation S n hK v) =ᵐ[volume]
      relativeEntry_countContract K (S.wave (1+n) v) :=
  (countSingleVector_wave S (relativeEntry_countContract_valid (S.valid (1+n) v) hK)
    n).trans (ae_of_all _ (congrFun (countSingleWave_same _)))

private theorem countAnnihilation_other (n m : ℕ) (hm : m ≠ n) {K : Modes 1 → ℂ}
    (hK : MemLp K 2 (dm 1)) (v : H.E) :
    S.wave m (relativeEntry_countAnnihilation S n hK v) =ᵐ[volume] 0 :=
  (countSingleVector_wave S (relativeEntry_countContract_valid (S.valid (1+n) v) hK)
    m).trans (ae_of_all _ (congrFun (countSingleWave_other hm _)))

/-- The conjugate of the translated one-particle mode, on the removed
momentum and spin coordinate. `b` is in physical momentum-dual units. -/
def relativeEntry_countProbe (f : Amp) (b : Space3) (a : Modes 1) : ℂ :=
  cis (-⟪a.1 0, b⟫_ℝ) * conj (f (a.1 0) (a.2 0))

theorem relativeEntry_countProbe_memLp {f : Amp} (hf : Amplitude f) (b : Space3) :
    MemLp (relativeEntry_countProbe f b) 2 (dm 1) := by
  have hk : Measurable (fun a : Modes 1 => a.1 0) :=
    (measurable_pi_apply 0).comp measurable_fst
  have hφ : Measurable (fun a : Modes 1 => cis (-⟪a.1 0, b⟫_ℝ)) :=
    Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (hk.inner measurable_const).neg))
  have h := (modeProd_memLp (d := 1) hf).star
  refine h.norm.mono' (hφ.aestronglyMeasurable.mul ?_) ?_
  · have he : star (modeProd (d := 1) f) = (fun a => conj (f (a.1 0) (a.2 0))) := by
      funext a
      simp only [modeProd, Fin.prod_univ_one, Pi.star_apply, Complex.star_def]
    rw [← he]
    exact h.aestronglyMeasurable
  · apply ae_of_all
    intro a
    simp only [relativeEntry_countProbe, norm_mul, cis, Complex.norm_exp_I_mul_ofReal, one_mul,
      modeProd, Fin.prod_univ_one, Pi.star_apply, Complex.star_def, le_refl]

private def countOneMode : Space3 × Spins 1 ≃ᵐ Modes 1 :=
  (MeasurableEquiv.funUnique (Fin 1) Space3).symm.prodCongr (MeasurableEquiv.refl (Spins 1))

private theorem countOneMode_preserving :
    MeasurePreserving countOneMode (volume.prod Measure.count) (dm 1) := by
  have h : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) Space3)
      (volume : Measure (Shell 1)) volume := volume_preserving_funUnique (Fin 1) Space3
  exact (h.symm _).prod (MeasurePreserving.id Measure.count)

/-- The pointwise physical annihilation row is the Fourier transform in
the removed leg. All survivor momenta and spins are kept. -/
theorem relativeEntry_countAnnihilation_translated (n : ℕ) {f : Amp} (hf : Amplitude f)
    (v : H.E) (b : Space3) :
    ∀ᵐ q : Shell n ∂volume, ∀ p : Spins n,
      S.wave n (relativeEntry_countAnnihilation S n (relativeEntry_countProbe_memLp hf b) v) q p =
        ∑ i : Spins 1, regularRemovedFourier (fun k => conj (f k (i 0)) *
          raw (S.wave (1+n) v) ((fun _ => k), i) (q,p)) b := by
  let K := relativeEntry_countProbe f b
  let hK := relativeEntry_countProbe_memLp hf b
  filter_upwards [relativeEntry_countAnnihilation_wave S n hK v,
    countContract_rows (S.valid (1+n) v)] with q hq hr
  intro p
  change S.wave n (relativeEntry_countAnnihilation S n hK v) q p = _
  rw [hq]
  let F (a : Modes 1) := K a * raw (S.wave (1+n) v) a (q,p)
  change (∫ a, F a ∂dm 1) = _
  rw [← countOneMode_preserving.integral_comp' F]
  have hInt : Integrable (fun x : Space3 × Spins 1 => F (countOneMode x))
      (volume.prod Measure.count) := by
    exact countOneMode_preserving.integrable_comp_of_integrable (hK.integrable_mul (hr p))
  rw [integral_prod_symm _ hInt, integral_count]
  apply Finset.sum_congr rfl
  intro a _
  apply integral_congr_ae
  exact ae_of_all _ fun k => by
    change (cis (-⟪k, b⟫_ℝ) * conj (f k (a 0))) *
      raw (S.wave (1+n) v) ((fun _ => k), a) (q,p) =
      cis (-⟪k, b⟫_ℝ) * (conj (f k (a 0)) * raw (S.wave (1+n) v) ((fun _ => k), a) (q,p))
    exact mul_assoc _ _ _

end QG.Scalar.Fields
