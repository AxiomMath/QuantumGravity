import QG.ScalarModel.BlackHoles.ReservedPairs
import QG.Scalar.BlackHoles.Binding.Vacancies.Reserve
import QG.Scalar.Scattering.Radial.FockRadialAssembly
import QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorNormalization
import QG.Boson.LegActions
import QG.Boson.Actions
import QG.Boson.Vacuum
import QG.Scalar.BlackHoles.Records.Memory.Tensor
import QG.Witness.MatrixEntries

/-! The reserved TT slots on the actual symmetric Fock representation. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open QG.Scalar.Scattering
open scoped Classical InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Binding.ReservedRegister

variable {c : Constants} {H : Harmonics} (a : Body.Reserve H)

theorem measurable_inSlot (j : ℕ) : MeasurableSet {r | Body.inSlot a j r} := by
  have he : {r | Body.inSlot a j r} =
      ⋃ k ∈ (↑(Body.neighbours j) : Set ℕ), Ioo (a.δ k/2) (a.δ k) := by
    ext r
    simp [Body.inSlot, and_left_comm]
  rw [he]
  exact MeasurableSet.biUnion (Body.neighbours j).countable_toSet fun _ _ => measurableSet_Ioo

theorem measurable_vacant (c : Constants) (j : ℕ) {n : ℕ} (σ : Spins n) :
    MeasurableSet {p : Shell n | Body.vacant a c j p σ} := by
  have he : {p : Shell n | Body.vacant a c j p σ} =
      ⋂ i : Fin n, {p | Body.inSlot a j (frequency c (p i)) → σ i = sc} := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter, Body.vacant]
  rw [he]
  apply MeasurableSet.iInter
  intro i
  by_cases hi : σ i = sc
  · simp [hi]
  · have hm : Measurable (fun p : Shell n => frequency c (p i)) := by
      unfold frequency
      fun_prop
    simp only [hi, imp_false]
    change MeasurableSet ((fun p : Shell n => frequency c (p i)) ⁻¹' {r | Body.inSlot a j r})ᶜ
    exact ((measurable_inSlot a j).preimage hm).compl

theorem vacant_perm (c : Constants) (j : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n))
    (p : Shell n) (σ : Spins n) :
    Body.vacant a c j (p ∘ π) (σ ∘ π) ↔ Body.vacant a c j p σ := by
  constructor
  · intro h i hi
    have hh : Body.inSlot a j (frequency c (p i)) → σ i = sc := by
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h (π.symm i)
    exact hh hi
  · intro h i hi
    exact h (π i) hi

private theorem vacant_update_tensor (c : Constants) (j : ℕ) {n : ℕ}
    (p : Shell n) (σ : Spins n) (i : Fin n) (l m l' m' : Axis) :
    Body.vacant a c j p (Function.update σ i (tt l m)) ↔
      Body.vacant a c j p (Function.update σ i (tt l' m')) := by
  have step (u v u' v' : Axis) :
      Body.vacant a c j p (Function.update σ i (tt u v)) →
        Body.vacant a c j p (Function.update σ i (tt u' v')) := by
    intro h k hk
    by_cases he : k = i
    · subst k
      have hbad : tt u v = sc := by simpa only [Function.update_self] using h i hk
      cases hbad
    · simpa only [Function.update_of_ne he] using h k hk
  exact ⟨step l m l' m', step l' m' l m⟩

private def masked (c : Constants) (j : ℕ) {n : ℕ} (g : Sector n) : Sector n :=
  fun p σ => if Body.vacant a c j p σ then g p σ else 0

private theorem masked_valid (c : Constants) (j : ℕ) {n : ℕ} {g : Sector n}
    (hg : SymmetricSector g) : SymmetricSector (masked a c j g) := by
  refine ⟨fun σ => ?_, fun π => ?_, ?_⟩
  · exact (hg.1 σ).indicator (measurable_vacant a c j σ).nullMeasurableSet
  · filter_upwards [hg.2.1 π] with p hp σ
    simp only [masked, vacant_perm, hp σ]
  · filter_upwards [hg.2.2] with p hp σ i
    have hv (l m : Axis) := vacant_update_tensor a c j p σ i l m 0 0
    by_cases he : Body.vacant a c j p (Function.update σ i (tt 0 0))
    · simpa only [Screen, masked, hv, ite_eq_left he] using hp σ i
    · simp [Screen, masked, hv, he]

private theorem masked_bound (c : Constants) (j : ℕ) {n : ℕ} {g : Sector n}
    (hg : SymmetricSector g) :
    (sectorInner (masked a c j g) (masked a c j g)).re ≤ (sectorInner g g).re := by
  simp only [sectorInner_diag_re]
  have hInt {f : Sector n} (hf : SymmetricSector f) :
      Integrable (fun p => ∑ σ, ‖f p σ‖^2) volume :=
    integrable_finsetSum _ fun σ _ => (hf.1 σ).integrable_norm_pow (by decide)
  apply integral_mono (hInt (masked_valid a c j hg)) (hInt hg)
  intro p
  exact Finset.sum_le_sum fun σ _ => by
    by_cases h : Body.vacant a c j p σ <;> simp [masked, h]

variable (x : Realized c)

private def sectors : QG.Boson.Sectors x.H :=
  ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩

private theorem masked_add (j n : ℕ) (u v : x.H.E) :
    masked a c j (x.F.wave n (u + v)) =ᵐ[volume]
      masked a c j (x.F.wave n u) + masked a c j (x.F.wave n v) := by
  have h : x.F.wave n (u + v) =ᵐ[volume] x.F.wave n u + x.F.wave n v :=
    (sectors x).wave_add n u v
  filter_upwards [h] with p hp
  funext σ
  by_cases hv : Body.vacant a c j p σ <;> simp [masked, hv, hp]

private theorem masked_smul (j n : ℕ) (z : ℂ) (v : x.H.E) :
    masked a c j (x.F.wave n (z • v)) =ᵐ[volume] z • masked a c j (x.F.wave n v) := by
  have h : x.F.wave n (z • v) =ᵐ[volume] z • x.F.wave n v := (sectors x).wave_smul n z v
  filter_upwards [h] with p hp
  funext σ
  by_cases hv : Body.vacant a c j p σ <;> simp [masked, hv, hp]

private theorem masked_norm (j n : ℕ) (v : x.H.E) :
    (sectorInner (masked a c j (x.F.wave n v)) (masked a c j (x.F.wave n v))).re ≤
      (1 : ℝ)^2 * (sectorInner (x.F.wave n v) (x.F.wave n v)).re := by
  simpa only [one_pow, one_mul] using masked_bound a c j (x.F.valid n v)

/-- The physical projection onto vectors with no TT quanta in any of the
reserved neighboring intervals. The same scalar modes survive in all slots. -/
def vacancy (j : ℕ) : Op x.H :=
  assembleFockOperator x.F (fun n v => masked a c j (x.F.wave n v))
    (fun n v => masked_valid a c j (x.F.valid n v)) (masked_norm a x j)
    (masked_add a x j) (masked_smul a x j) zero_le_one

theorem vacancy_wave (j n : ℕ) (v : x.H.E) :
    ∀ᵐ p ∂volume, ∀ σ, x.F.wave n (vacancy a x j v) p σ =
      if Body.vacant a c j p σ then x.F.wave n v p σ else 0 :=
  (assembleFockOperator_wave x.F _ _ _ _ _ zero_le_one n v).mono fun _ h => congrFun h

theorem vacancy_clean (j : ℕ) : Body.project (vacancy a x j) := by
  constructor
  · apply ContinuousLinearMap.isSelfAdjoint_iff'.mpr
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro u
    rw [ContinuousLinearMap.adjoint_inner_right]
    rw [← (x.F.inner _ _).tsum_eq, ← (x.F.inner _ _).tsum_eq]
    apply tsum_congr
    intro n
    apply integral_congr_ae
    filter_upwards [vacancy_wave a x j n u, vacancy_wave a x j n v] with p hu hv
    apply Finset.sum_congr rfl
    intro σ _
    by_cases hs : Body.vacant a c j p σ <;> simp [hu σ, hv σ, hs]
  · ext v
    change vacancy a x j (vacancy a x j v) = vacancy a x j v
    apply wave_extensionality x.F
    intro n
    filter_upwards [vacancy_wave a x j n (vacancy a x j v), vacancy_wave a x j n v] with p hv h
    funext σ
    by_cases hs : Body.vacant a c j p σ <;> simp [hv σ, h σ, hs]

section Singlet

open QG.Geometry Matrix QG.Boson QG.Scalar.Barriers

private theorem odd_angular_continuous (H : Harmonics) (m : Fin 5) (s : Component) :
    ContinuousOn (fun p => angularFiber H (angularIndex m) p s) {(0 : Space3)}ᶜ := by
  intro p hp
  apply ContinuousAt.continuousWithinAt
  have hp0 : p ≠ 0 := hp
  have hpn : ‖p‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hp0)
  let j := angularIndex m
  have hess (i l : Axis) : ContinuousAt (fun q => partialD (partialD (H.atMode j) i) l q) p :=
    (partialD_smooth (m := 0) (partialD_smooth (m := 1) (H.smooth _ _ 2) i) l).continuous.continuousAt
  have hP (i l : Axis) : ContinuousAt (fun q => Project q i l) p := by
    unfold Project
    fun_prop
  have hS (i l : Axis) : ContinuousAt (fun q => sphereHess (H.atMode j) q i l) p := by
    simp only [sphereHess, TTproject, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.trace, Matrix.diag_apply, smul_eq_mul]
    fun_prop
  have hC (i l : Axis) : ContinuousAt (fun q => crossMatrix q i l) p := by
    fin_cases i <;> fin_cases l <;> simp only [crossMatrix] <;> fun_prop
  rcases s with ⟨i, l⟩ | ⟨⟩
  · change ContinuousAt (fun q => tensorHarmonic H j q i l) p
    simp only [tensorHarmonic, j, angularIndex, reduceCtorEq, ite_false, Matrix.transpose_apply,
      Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  · change ContinuousAt (fun _ : Space3 => (0 : ℝ)) p
    exact continuousAt_const

open private tensorHarmonic_of_rotated tensorScale from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorNormalization
open private trace_mul_crossMatrix_eq_zero from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra

private theorem oddAngular_screen (H : Harmonics) (m : Fin 5) (n : Angle) :
    Screen n.val (fun s => (angularFiber H (angularIndex m) n.val s : ℂ)) := by
  let j := angularIndex m
  let A := cartesianHessian (H.atMode j) n.val
  let E := crossMatrix n.val * TTproject n.val A
  have hn : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  have hA : Aᵀ = A := cartesianHessian_symm (H.smooth _ _ 2) _
  have he : Eᵀ = E := crossMatrix_ttproject_symm _ hn _ hA
  have htrace : E.trace = 0 := by
    unfold E
    rw [trace_mul_comm]
    exact trace_mul_crossMatrix_eq_zero _ _ (ttproject_transpose _ hn A hA)
  have hnormal : E *ᵥ (fun i => n.val i) = 0 := by
    unfold E
    rw [← Matrix.mulVec_mulVec, ttproject_mul_normal _ hn, Matrix.mulVec_zero]
  have hT : tensorHarmonic H j n.val = tensorScale j • E :=
    tensorHarmonic_of_rotated H j (by simp [j, angularIndex]) n
  have ht (i l : Axis) : (angularFiber H j n.val (tt i l) : ℂ) = (tensorScale j * E i l : ℝ) := by
    change (tensorHarmonic H j n.val i l : ℂ) = _
    rw [hT]
    rfl
  change Screen n.val (fun s => (angularFiber H j n.val s : ℂ))
  refine ⟨fun i l => ?_, ?_, fun l => ?_⟩
  · change (angularFiber H j n.val (tt i l) : ℂ) = (angularFiber H j n.val (tt l i) : ℂ)
    rw [ht, ht, show E i l = E l i from (congrArg (fun M : Mat3 => M i l) he).symm]
  · simp_rw [ht, Complex.ofReal_mul, ← Finset.mul_sum, ← Complex.ofReal_sum]
    rw [show (∑ i, E i i) = 0 from htrace, Complex.ofReal_zero, mul_zero]
  · have hcoord : ∑ i, n.val i * E i l = 0 := by
      have hs (i : Axis) : E i l = E l i := (congrArg (fun M : Mat3 => M i l) he).symm
      simp_rw [hs, mul_comm (n.val _)]
      exact congrFun hnormal l
    simp_rw [ht, Complex.ofReal_mul, mul_left_comm (_ : ℂ) (tensorScale j : ℂ),
      ← Finset.mul_sum, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    rw [hcoord, Complex.ofReal_zero, mul_zero]

private theorem reserve_mode_zero (k i : ℕ) (m : Fin 5) (p : Space3) (s : Component)
    (hp : ‖p‖ ∉ tsupport (a.g k i)) :
    mode H (angularIndex m) (a.g k i) p s = 0 := by
  have hg : a.g k i ‖p‖ = 0 := by
    by_contra hn
    exact hp (subset_tsupport _ hn)
  simp [mode, hg]

private theorem reserve_mode_continuous (k i : ℕ) (m : Fin 5) (s : Component) :
    Continuous (fun p => mode H (angularIndex m) (a.g k i) p s) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hp : p = 0
  · subst p
    have hzero : (fun _ : Space3 => (0 : ℂ)) =ᶠ[𝓝 0] fun z => mode H (angularIndex m) (a.g k i) z s := by
      have hδ : 0 < a.δ k/2 := by have h := (a.small k).1.1; positivity
      filter_upwards [Metric.ball_mem_nhds (0 : Space3) hδ] with z hz
      symm
      apply reserve_mode_zero a k i m z s
      have hz' : ‖z‖ < a.δ k/2 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
      exact fun h => (not_lt_of_ge hz'.le) ((a.profiles k i).2.1 h).1
    exact continuousAt_const.congr hzero
  · have hk : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
    have hNorm : ContinuousAt (fun z : Space3 => ‖z‖⁻¹ • z) p :=
      (continuous_norm.continuousAt.inv₀ hk).smul continuousAt_id
    have hn : ‖p‖⁻¹ • p ∈ ({0} : Set Space3)ᶜ := by
      exact smul_ne_zero (inv_ne_zero hk) hp
    have hAng : ContinuousAt (fun q => angularFiber H (angularIndex m) q s) (‖p‖⁻¹ • p) :=
      (odd_angular_continuous H m s).continuousAt
        (isOpen_compl_singleton.mem_nhds hn)
    have hAngC : ContinuousAt (fun q => (angularFiber H (angularIndex m) q s : ℂ))
        (‖p‖⁻¹ • p) := Complex.continuous_ofReal.continuousAt.comp hAng
    have hAngular : ContinuousAt (fun q => (angularFiber H (angularIndex m) (‖q‖⁻¹ • q) s : ℂ)) p :=
      hAngC.comp_of_eq (f := fun q : Space3 => ‖q‖⁻¹ • q) hNorm rfl
    have hProfile : ContinuousAt (fun q : Space3 => a.g k i ‖q‖) p :=
      ((a.profiles k i).1 0).continuous.continuousAt.comp continuous_norm.continuousAt
    have hRadius : ContinuousAt (fun q : Space3 => (‖q‖ : ℂ)) p :=
      Complex.continuous_ofReal.continuousAt.comp continuous_norm.continuousAt
    unfold mode
    exact (hProfile.mul hAngular).div hRadius (Complex.ofReal_ne_zero.mpr hk)

private theorem reserve_mode_amplitude (k i : ℕ) (m : Fin 5) :
    Amplitude (mode H (angularIndex m) (a.g k i)) := by
  refine ⟨fun s => (reserve_mode_continuous a k i m s).memLp_of_hasCompactSupport ?_, ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (K := Metric.closedBall 0 (a.δ k))
      (isCompact_closedBall _ _)
    intro p hp
    have hm : ‖p‖ ∈ tsupport (a.g k i) := by
      by_contra hn
      exact hp (reserve_mode_zero a k i m p s hn)
    simpa only [Metric.mem_closedBall, dist_zero_right] using ((a.profiles k i).2.1 hm).2.le
  · refine Eventually.of_forall fun p => ?_
    by_cases hp : p = 0
    · subst p
      have hz : mode H (angularIndex m) (a.g k i) (0 : Space3) = 0 := by
        funext s
        simp [mode]
      rw [hz]
      exact Boson.screen_zero _
    · have hr : 0 < ‖p‖ := norm_pos_iff.mpr hp
      let n : Angle := ⟨‖p‖⁻¹ • p, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne'])⟩
      have hpn : ‖p‖ • n.val = p := by
        simp only [n, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      have hS := Boson.screen_smul (a.g k i ‖p‖ / (‖p‖ : ℂ)) (oddAngular_screen H m n)
      have he : mode H (angularIndex m) (a.g k i) p =
          (a.g k i ‖p‖ / (‖p‖ : ℂ)) • (fun s => (angularFiber H (angularIndex m) n.val s : ℂ)) := by
        funext s
        simp only [mode, n, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div]
      rw [he]
      refine ⟨hS.1, hS.2.1, fun l => ?_⟩
      calc
        _ = ∑ j, ((‖p‖ • n.val) j : ℂ) *
            ((a.g k i ‖p‖ / (‖p‖ : ℂ)) •
              (fun s => (angularFiber H (angularIndex m) n.val s : ℂ))) (tt j l) := by rw [hpn]
        _ = 0 := by
          simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum]
          change (‖p‖ : ℂ) * (∑ j, (n.val j : ℂ) * _) = 0
          rw [hS.2.2 l, mul_zero]

private theorem mode_angular_gram (k i : ℕ) (m l : Fin 5) (p : Space3) :
    (∑ s, conj (mode H (angularIndex m) (a.g k i) p s) *
      mode H (angularIndex l) (a.g k i) p s) =
      ((‖a.g k i ‖p‖‖ ^ 2 / ‖p‖^2 *
        dot3 (tensorHarmonic H (angularIndex m) (‖p‖⁻¹ • p))
          (tensorHarmonic H (angularIndex l) (‖p‖⁻¹ • p)) : ℝ) : ℂ) := by
  let r := ‖p‖
  let n := r⁻¹ • p
  let z := a.g k i r
  have hcoef : conj (z / (r : ℂ)) * (z / (r : ℂ)) = ((‖z‖ ^ 2 / r^2 : ℝ) : ℂ) := by
    rw [map_div₀, Complex.conj_ofReal, div_mul_div_comm, Complex.conj_mul', ← pow_two,
      Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_pow]
  have hmode (j : Fin 5) (s : Component) :
      mode H (angularIndex j) (a.g k i) p s =
        (z / (r : ℂ)) * (angularFiber H (angularIndex j) n s : ℂ) := by
    simp only [mode, r, n, z, div_mul_eq_mul_div]
  simp only [hmode, map_mul, Complex.conj_ofReal, Fintype.sum_sum_type]
  have hs (j : Fin 5) (u : Unit) : angularFiber H (angularIndex j) n (Sum.inr u) = 0 := rfl
  simp only [hs, Complex.ofReal_zero, mul_zero, Finset.sum_const_zero, add_zero]
  change (∑ s : Axis × Axis, (conj (z / (r : ℂ)) *
      (tensorHarmonic H (angularIndex m) n s.1 s.2 : ℂ)) *
        (z / (r : ℂ) * (tensorHarmonic H (angularIndex l) n s.1 s.2 : ℂ))) = _
  rw [Fintype.sum_prod_type, Complex.ofReal_mul, dot3]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro s _
  rw [← hcoef]
  dsimp only [n, r]
  ring_nf

private theorem reserve_mode_pair (k i : ℕ) (m l : Fin 5) :
    pairAmp (mode H (angularIndex m) (a.g k i)) (mode H (angularIndex l) (a.g k i)) =
      if m = l then 1 else 0 := by
  let f (p : Space3) := ‖a.g k i ‖p‖‖ ^ 2 / ‖p‖^2 *
    dot3 (tensorHarmonic H (angularIndex m) (‖p‖⁻¹ • p))
      (tensorHarmonic H (angularIndex l) (‖p‖⁻¹ • p))
  have hInt : Integrable f volume := by
    have h := (amplitude_integrable (reserve_mode_amplitude a k i m)
      (reserve_mode_amplitude a k i l)).re
    exact h.congr (Eventually.of_forall fun p => by
      change (∑ s, conj (mode H (angularIndex m) (a.g k i) p s) *
        mode H (angularIndex l) (a.g k i) p s).re = f p
      rw [mode_angular_gram, Complex.ofReal_re])
  have hAngular : (∫ n : Angle, dot3 (tensorHarmonic H (angularIndex m) n.val)
      (tensorHarmonic H (angularIndex l) n.val) ∂solid) = if m = l then 1 else 0 := by
    simpa only [angularIndex, true_and, Fin.val_fin_le, Fin.val_inj] using
      (tensorHarmonic_orthogonal H (angularIndex m) (angularIndex l) (by simp [angularIndex]) (by simp [angularIndex]))
  have hPolar (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
      r^2 * (∫ n : Angle, f (r • n.val) ∂solid) =
        ‖a.g k i r‖^2 * (if m = l then 1 else 0) := by
    have hr' : 0 < r := hr
    have hn (n : Angle) : ‖r • n.val‖ = r := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hr',
        mem_sphere_zero_iff_norm.mp n.property, mul_one]
    simp_rw [f, hn, smul_smul, inv_mul_cancel₀ hr'.ne', one_smul, integral_const_mul, hAngular]
    field_simp
  have hG (r : ℝ) (hr : r ∉ Ioi (0 : ℝ)) : a.g k i r = 0 := by
    by_contra hn
    have h := (a.profiles k i).2.1 (subset_tsupport _ hn)
    exact hr ((show 0 < a.δ k/2 from by have hδ := (a.small k).1.1; positivity).trans h.1)
  have hR : (∫ r in Ioi (0 : ℝ), ‖a.g k i r‖^2) = 1 := by
    rw [← integral_indicator measurableSet_Ioi]
    exact (integral_congr_ae (Eventually.of_forall fun r => by
      by_cases hr : r ∈ Ioi (0 : ℝ) <;> simp [hr, hG r])).trans (a.profiles k i).2.2.1
  have hReal : (∫ p, f p) = if m = l then 1 else 0 := by
    rw [polar_integral hInt]
    change (∫ r in Ioi (0 : ℝ), r^2 * ∫ n : Angle, f (r • n.val) ∂solid) = _
    rw [setIntegral_congr_fun measurableSet_Ioi hPolar, integral_mul_const, hR, one_mul]
  calc
    pairAmp (mode H (angularIndex m) (a.g k i)) (mode H (angularIndex l) (a.g k i)) =
        ∫ p, Complex.ofReal (f p) :=
      integral_congr_ae (Eventually.of_forall (mode_angular_gram a k i m l))
    _ = Complex.ofReal (∫ p, f p) := integral_complex_ofReal
    _ = _ := by rw [hReal]; split_ifs <;> simp

private theorem length_pos (c : Constants) : 0 < c.length :=
  Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)

/-- The actual five normalized odd modes of a reserved radial profile. -/
def reservedMode (c : Constants) (k i : ℕ) (m : Fin 5) : Amp :=
  dilate c.length (mode H (angularIndex m) (a.g k i))

theorem reservedMode_amplitude (c : Constants) (k i : ℕ) (m : Fin 5) :
    Amplitude (reservedMode a c k i m) :=
  dilate_valid (length_pos c) (reserve_mode_amplitude a k i m)

theorem reservedMode_orthonormal (c : Constants) (k i : ℕ) (m l : Fin 5) :
    pairAmp (reservedMode a c k i m) (reservedMode a c k i l) = if m = l then 1 else 0 :=
  (dilate_pair (length_pos c) _ _).trans (reserve_mode_pair a k i m l)

theorem reservedMode_support (c : Constants) (k i : ℕ) (m : Fin 5) (p : Space3) (s : Component)
    (hp : reservedMode a c k i m p s ≠ 0) :
    frequency c p ∈ tsupport (a.g k i) ∧ s ≠ sc := by
  have hlen : ‖c.length • p‖ = frequency c p := by
    simp [frequency, norm_smul, abs_of_pos (length_pos c)]
  refine ⟨?_, ?_⟩
  · by_contra hn
    rw [reservedMode, dilate, reserve_mode_zero a k i m (c.length • p) s (hlen ▸ hn), mul_zero] at hp
    exact hp rfl
  · rintro rfl
    apply hp
    simp [reservedMode, dilate, mode, angularFiber, angularIndex, sc]

private theorem reservedMode_pair_zero (c : Constants) {k i k' i' : ℕ}
    (hne : (k, i) ≠ (k', i')) (m l : Fin 5) :
    pairAmp (reservedMode a c k i m) (reservedMode a c k' i' l) = 0 := by
  unfold pairAmp
  apply integral_eq_zero_of_ae
  refine Eventually.of_forall fun p => Finset.sum_eq_zero fun s _ => ?_
  by_cases hm : reservedMode a c k i m p s = 0
  · simp [hm]
  · have hz : reservedMode a c k' i' l p s = 0 := by
      by_contra hl
      exact Set.disjoint_left.mp (reserveProfiles_disjoint a hne)
        (reservedMode_support a c k i m p s hm).1 (reservedMode_support a c k' i' l p s hl).1
    simp [hz]

private def repeatedMode (c : Constants) (k i : ℕ) (m : Fin 5) : Sector 2 :=
  productSector (fun _ : Fin 2 => reservedMode a c k i m)

private def pairWave (c : Constants) (k i : ℕ) : Sector 2 :=
  (Real.sqrt 5 : ℂ)⁻¹ • ∑ m : Fin 5, repeatedMode a c k i m

private theorem pairWave_read (c : Constants) (k i : ℕ) (p : Shell 2) (σ : Spins 2) :
    pairWave a c k i p σ = (c.length^3:ℝ) *
      Body.spinTwo a k i (c.length • p 0) (c.length • p 1) (σ 0) (σ 1) := by
  have hL : c.length ^ (3 / 2 : ℝ) * c.length ^ (3 / 2 : ℝ) = c.length ^ (3 : ℕ) := by
    rw [← Real.rpow_add (length_pos c), show (3 / 2 : ℝ) + 3 / 2 = (3 : ℕ) by norm_num,
      Real.rpow_natCast]
  simp only [pairWave, repeatedMode, productSector, Body.spinTwo, Fin.prod_univ_two, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, reservedMode, dilate, div_eq_mul_inv, mul_assoc, Finset.mul_sum]
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [← hL, Complex.ofReal_mul]
  ring_nf

private theorem repeatedMode_valid (c : Constants) (k i : ℕ) (m : Fin 5) :
    SymmetricSector (repeatedMode a c k i m) := by
  let f := reservedMode a c k i m
  have hf : Amplitude f := reservedMode_amplitude a c k i m
  refine ⟨product_mem (fun _ => hf), fun π => Eventually.of_forall fun p σ => ?_,
    product_screen (fun _ => hf)⟩
  exact Equiv.prod_comp π fun s => f (p s) (σ s)

private theorem pairWave_valid (c : Constants) (k i : ℕ) : SymmetricSector (pairWave a c k i) := by
  let d : ℂ := (Real.sqrt 5 : ℂ)⁻¹
  refine ⟨fun σ => ?_, fun π => ?_, ?_⟩
  · have h := memLp_finsetSum Finset.univ fun m _ => (repeatedMode_valid a c k i m).1 σ
    change MemLp (d • fun p => ∑ m, repeatedMode a c k i m p σ) 2 volume
    exact h.const_smul d
  · filter_upwards [ae_all_iff.mpr fun m : Fin 5 => (repeatedMode_valid a c k i m).2.1 π] with p hp σ
    simp only [pairWave, Pi.smul_apply, Finset.sum_apply, hp]
  · filter_upwards [ae_all_iff.mpr fun m : Fin 5 => (repeatedMode_valid a c k i m).2.2] with p hp σ j
    let b (m : Fin 5) (s : Component) := repeatedMode a c k i m p (Function.update σ j s)
    have hsum : Screen (p j) (∑ m, b m) :=
      Finset.sum_induction b (Screen (p j)) (fun _ _ => screen_add)
        (screen_zero _) (fun m _ => hp m σ j)
    have hs := screen_smul d hsum
    change Screen (p j) (fun s => d • (∑ m, b m) s) at hs
    simpa only [pairWave, Pi.smul_apply, Finset.sum_apply, b, d] using hs

private theorem pairWave_inner (c : Constants) (k i k' i' : ℕ) :
    sectorInner (pairWave a c k i) (pairWave a c k' i') =
      if (k, i) = (k', i') then 1 else 0 := by
  have hRamp (m l : Fin 5) :
      pairAmp (reservedMode a c k i m) (reservedMode a c k' i' l) =
        if (k, i) = (k', i') ∧ m = l then 1 else 0 := by
    by_cases h : (k, i) = (k', i')
    · injection h with hk hi
      subst k'
      subst i'
      simpa using reservedMode_orthonormal a c k i m l
    · simpa only [h, false_and, ite_false] using reservedMode_pair_zero a c h m l
  have hProd (m l : Fin 5) :
      sectorInner (repeatedMode a c k i m) (repeatedMode a c k' i' l) =
        if (k, i) = (k', i') ∧ m = l then 1 else 0 := by
    rw [repeatedMode, repeatedMode, product_inner, Fin.prod_univ_two, hRamp]
    split_ifs <;> simp
  have hSum :
      sectorInner (∑ m : Fin 5, repeatedMode a c k i m) (∑ l : Fin 5, repeatedMode a c k' i' l) =
        ∑ m : Fin 5, ∑ l : Fin 5, sectorInner (repeatedMode a c k i m) (repeatedMode a c k' i' l) := by
    let I (m l : Fin 5) (p : Shell 2) (σ : Spins 2) :=
      conj (repeatedMode a c k i m p σ) * repeatedMode a c k' i' l p σ
    have hI (m l : Fin 5) : Integrable (fun p => ∑ σ, I m l p σ) volume :=
      sector_integrable (repeatedMode_valid a c k i m).1 (repeatedMode_valid a c k' i' l).1
    have hOuter (m : Fin 5) :
        (∫ p, ∑ l, ∑ σ, I m l p σ) = ∑ l, ∫ p, ∑ σ, I m l p σ :=
      integral_finsetSum _ fun l _ => hI m l
    calc
      _ = ∫ p, ∑ m, ∑ l, ∑ σ, I m l p σ := by
        apply integral_congr_ae
        refine Eventually.of_forall fun p => ?_
        simp only [Finset.sum_apply, map_sum, Finset.sum_mul, Finset.mul_sum]
        change (∑ σ, ∑ l, ∑ m, I m l p σ) = _
        calc
          _ = ∑ l, ∑ σ, ∑ m, I m l p σ := Finset.sum_comm
          _ = ∑ l, ∑ m, ∑ σ, I m l p σ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      _ = ∑ m, ∫ p, ∑ l, ∑ σ, I m l p σ :=
        integral_finsetSum _ fun m _ => integrable_finsetSum _ fun l _ => hI m l
      _ = _ := Finset.sum_congr rfl fun m _ => hOuter m
  rw [pairWave, pairWave, sector_smul_left, sector_smul_right, hSum]
  simp_rw [hProd]
  by_cases h : (k, i) = (k', i')
  · have hroot : (Real.sqrt 5 : ℂ) * (Real.sqrt 5 : ℂ) = 5 := by
      exact_mod_cast Real.mul_self_sqrt (show 0 ≤ (5 : ℝ) by norm_num)
    have hs : (∑ m : Fin 5, ∑ l : Fin 5, if m = l then (1 : ℂ) else 0) = 5 := by
      norm_num [Fin.sum_univ_succ]
    simp only [h, true_and, ↓reduceIte, hs, map_inv₀, Complex.conj_ofReal]
    rw [← mul_assoc, ← mul_inv, hroot]
    norm_num
  · simp [h]

open private exists_singleOccupation from QG.Scalar.Scattering.Radial.Injections

private theorem singlet_exists (k i : ℕ) :
    ∃ v : x.H.E, x.F.wave 2 v =ᵐ[volume] pairWave a c k i ∧
      ∀ n, n ≠ 2 → x.F.wave n v =ᵐ[volume] 0 := by
  obtain ⟨v, hv, hn⟩ := exists_singleOccupation x (pairWave_valid a c k i)
  exact ⟨v, hv, fun n h => hn n h.symm⟩

/-- A two-quantum letter in the actual Fock representation. -/
def singlet (k i : ℕ) : x.H.E := (singlet_exists a x k i).choose

theorem singlet_other (k i n : ℕ) (hn : n ≠ 2) :
    x.F.wave n (singlet a x k i) =ᵐ[volume] 0 :=
  (singlet_exists a x k i).choose_spec.2 n hn

theorem singlet_inner (k i k' i' : ℕ) :
    ⟪singlet a x k i, singlet a x k' i'⟫_ℂ = if (k, i) = (k', i') then 1 else 0 := by
  rw [← (x.F.inner _ _).tsum_eq, tsum_eq_single 2]
  · exact (Boson.sectorInner_congr (singlet_exists a x k i).choose_spec.1
      (singlet_exists a x k' i').choose_spec.1).trans (pairWave_inner a c k i k' i')
  · intro n hn
    rw [Boson.sectorInner_congr EventuallyEq.rfl (singlet_other a x k' i' n hn)]
    simp [sectorInner]

/-- The chosen normalized letter has precisely the canonical singlet wave. -/
theorem singlet_spec (k i : ℕ) : Body.singletPair a x k i (singlet a x k i) := by
  have hnorm : ‖singlet a x k i‖ = 1 := by
    have h := congrArg Complex.re (singlet_inner a x k i k i)
    have hsq : ‖singlet a x k i‖^2 = 1 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
      simpa using h
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  refine ⟨hnorm, singlet_other a x k i, ?_⟩
  filter_upwards [(singlet_exists a x k i).choose_spec.1] with p hp σ
  exact (congrFun hp σ).trans (pairWave_read a c k i p σ)

end Singlet

section CoherentSplit

open QG.Boson QG.Recognition QG.Witness QG.Scalar.Records

private theorem coherent_inner {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    ⟪x.F.expVec f, x.F.expVec g⟫_ℂ = Complex.exp (pairAmp f g) := by
  apply (x.F.inner _ _).unique
  exact (exponential_sum f g).congr_fun fun n =>
    sectorInner_congr (x.F.exponential f hf n) (x.F.exponential g hg n)

private theorem coherent_ext {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (he : f =ᵐ[volume] g) : x.F.expVec f = x.F.expVec g := by
  apply wave_extensionality x.F
  intro n
  have hp : ∀ᵐ p : Shell n ∂volume, ∀ i, f (p i) = g (p i) :=
    ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin n => (volume : Measure Space3)) i).ae he
  filter_upwards [x.F.exponential f hf n, x.F.exponential g hg n, hp] with p h₁ h₂ h
  funext σ
  simp [h₁, h₂, exponentialSector, h]

private theorem coherent_total : Total (fun f : ValidAmp => x.F.expVec f) := by
  rw [totalSpan, coherent_range]
  exact x.F.total

/-- A measurable region of dimensionless frequencies. -/
abbrev FrequencyRegion := {V : Set ℝ // MeasurableSet V}

/-- The physical frequencies in one reserved interval. -/
def reservedInterval (k : ℕ) : FrequencyRegion :=
  ⟨Ioo (a.δ k / 2) (a.δ k), measurableSet_Ioo⟩

/-- The neighbouring reserved intervals used simultaneously at dyad `j`. -/
def reservedIntervals (j : ℕ) : FrequencyRegion :=
  ⟨{r | Body.inSlot a j r}, measurable_inSlot a j⟩

private def onLeg (c : Constants) (V : FrequencyRegion) (p : Space3) (s : Component) : Prop :=
  frequency c p ∈ V.val ∧ s ≠ sc

def legMask (c : Constants) (V : FrequencyRegion) (inside : Bool) (f : Amp) : Amp :=
  fun p s => if (onLeg c V p s ↔ inside = true) then f p s else 0

private theorem legMask_valid (V : FrequencyRegion) (inside : Bool) {f : Amp} (hf : Amplitude f) :
    Amplitude (legMask c V inside f) := by
  constructor
  · intro s
    have hm : Measurable (frequency c) := by unfold frequency; fun_prop
    have hs : MeasurableSet {p : Space3 | onLeg c V p s} := by
      change MeasurableSet ((frequency c) ⁻¹' V.val ∩ {p | s ≠ sc})
      exact (V.property.preimage hm).inter (MeasurableSet.const _)
    have hset : MeasurableSet {p : Space3 | onLeg c V p s ↔ inside = true} := by
      cases inside
      · have he : {p : Space3 | onLeg c V p s ↔ false = true} =
            {p : Space3 | onLeg c V p s}ᶜ := by ext p; simp
        rw [he]
        exact hs.compl
      · simpa using hs
    have h := (hf.1 s).indicator hset.nullMeasurableSet
    refine MemLp.ae_eq ?_ h
    exact Eventually.of_forall fun p => by
      by_cases hp : onLeg c V p s ↔ inside = true <;> simp [Set.indicator, legMask, hp]
  · filter_upwards [hf.2] with p hp
    have ht (u v : Axis) : legMask c V inside f p (tt u v) =
        if frequency c p ∈ V.val ↔ inside = true then f p (tt u v) else 0 := by
      have hne : tt u v ≠ sc := by intro he; cases he
      have he : (onLeg c V p (tt u v) ↔ inside = true) ↔
          (frequency c p ∈ V.val ↔ inside = true) := by
        constructor
        · intro h
          exact ⟨fun hp => h.mp ⟨hp, hne⟩, fun hb => (h.mpr hb).1⟩
        · intro h
          exact ⟨fun hp => h.mp hp.1, fun hb => ⟨h.mpr hb, hne⟩⟩
      exact if_congr he rfl rfl
    by_cases h : frequency c p ∈ V.val ↔ inside = true
    · simpa only [Screen, ht, ite_eq_left h] using hp
    · simp only [Screen, ht, ite_eq_right h, Finset.sum_const_zero, mul_zero, implies_true, and_self]

private theorem legMask_sum (c : Constants) (V : FrequencyRegion) (f : Amp) :
    legMask c V false f + legMask c V true f = f := by
  ext p s
  by_cases h : onLeg c V p s <;> simp [legMask, h]

private theorem legMask_pair (c : Constants) (V : FrequencyRegion) (b : Bool) (f g : Amp) :
    pairAmp (legMask c V b f) (legMask c V (!b) g) = 0 := by
  apply integral_eq_zero_of_ae
  exact Eventually.of_forall fun p => Finset.sum_eq_zero fun s _ => by
    cases b <;> by_cases h : onLeg c V p s <;> simp [legMask, h]

def legSpace (V : FrequencyRegion) (b : Bool) : Submodule ℂ x.H.E :=
  (Submodule.span ℂ (range fun f : ValidAmp =>
    x.F.expVec (legMask c V b f))).topologicalClosure

private instance legSpace_complete (V : FrequencyRegion) (b : Bool) : CompleteSpace (legSpace x V b) :=
  have hc : IsClosed (legSpace x V b : Set x.H.E) := Submodule.isClosed_topologicalClosure _
  hc.isComplete.completeSpace_coe

abbrev legHilbert (V : FrequencyRegion) (b : Bool) : Hilbert where
  E := legSpace x V b

def legCoherent (V : FrequencyRegion) (b : Bool) (f : ValidAmp) : (legHilbert x V b).E :=
  ⟨x.F.expVec (legMask c V b f),
    Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self f))⟩

private theorem legCoherent_total (V : FrequencyRegion) (b : Bool) : Total (legCoherent x V b) := by
  rw [totalSpan]
  intro v
  change v ∈ closure (↑(Submodule.span ℂ (range (legCoherent x V b))) : Set (legHilbert x V b).E)
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  have he : (Subtype.val : legSpace x V b → x.H.E) ''
      (↑(Submodule.span ℂ (range (legCoherent x V b))) : Set (legHilbert x V b).E) =
      (Submodule.span ℂ (range fun f : ValidAmp => x.F.expVec (legMask c V b f)) : Set x.H.E) := by
    change ((Submodule.span ℂ (range (legCoherent x V b))).map (legSpace x V b).subtype : Set x.H.E) = _
    rw [Submodule.map_span, ← range_comp]
    rfl
  exact show (v : x.H.E) ∈ closure _ from he.symm ▸ v.property

private theorem map_mem_of_total {K L : Hilbert} {ι : Type} {u : ι → K.E}
    (hu : Total u) (T : Between K L) (P : Submodule ℂ L.E)
    (hP : IsClosed (P : Set L.E)) (h : ∀ i, T (u i) ∈ P) (v : K.E) : T v ∈ P := by
  have hs : Submodule.span ℂ (range u) ≤ P.comap T.toLinearMap :=
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact h i)
  exact closure_minimal hs (hP.preimage T.continuous) ((totalSpan _).mp hu v)

private theorem legPair_total (V : FrequencyRegion) {L : Hilbert}
    (S : Split (legHilbert x V false) (legHilbert x V true) L) :
    Total (fun p : ValidAmp × ValidAmp =>
      S.pair (legCoherent x V false p.1) (legCoherent x V true p.2)) := by
  rw [totalSpan]
  let P := Submodule.span ℂ (range fun p : ValidAmp × ValidAmp =>
    S.pair (legCoherent x V false p.1) (legCoherent x V true p.2))
  have hP : Submodule.span ℂ {v | ∃ u w, v = S.pair u w} ≤ P.topologicalClosure := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, w, rfl⟩
    refine map_mem_of_total (legCoherent_total x V true) (pairWith (swapLegs S) u)
      P.topologicalClosure P.isClosed_topologicalClosure (fun g => ?_) w
    exact map_mem_of_total (legCoherent_total x V false) (pairWith S (legCoherent x V true g))
      P.topologicalClosure P.isClosed_topologicalClosure (fun f =>
        P.le_topologicalClosure (Submodule.subset_span (mem_range_self (f, g)))) u
  intro v
  exact closure_minimal hP P.isClosed_topologicalClosure (S.full v)

private def pairedAmp (c : Constants) (V : FrequencyRegion) (p : ValidAmp × ValidAmp) : Amp :=
  legMask c V false p.1 + legMask c V true p.2

private theorem pairedAmp_valid (c : Constants) (V : FrequencyRegion) (p : ValidAmp × ValidAmp) :
    Amplitude (pairedAmp c V p) :=
  amplitude_add (legMask_valid V false p.1.property) (legMask_valid V true p.2.property)

private theorem paired_coherent_total (V : FrequencyRegion) :
    Total (fun p : ValidAmp × ValidAmp => x.F.expVec (pairedAmp c V p)) := by
  rw [totalSpan]
  apply ((totalSpan _).mp (coherent_total x)).mono
  apply Submodule.span_mono
  rintro _ ⟨f, rfl⟩
  exact ⟨(f, f), congrArg x.F.expVec (legMask_sum c V f)⟩

private theorem split_exists (V : FrequencyRegion) :
    ∃ S : Split (legHilbert x V false) (legHilbert x V true) x.H,
      ∀ f g : ValidAmp,
        S.pair (legCoherent x V false f) (legCoherent x V true g) =
          x.F.expVec (pairedAmp c V (f, g)) := by
  obtain ⟨L, ⟨S⟩⟩ := hasSplit (legHilbert x V false) (legHilbert x V true)
  obtain ⟨U, hU⟩ := totalEquiv (paired_coherent_total x V) (legPair_total x V S)
    (Matrix.ext fun p q => by
      rw [Matrix.gram_apply, Matrix.gram_apply, S.inner, coherent_inner x
        (pairedAmp_valid c V p) (pairedAmp_valid c V q)]
      change _ = ⟪x.F.expVec _, x.F.expVec _⟫_ℂ * ⟪x.F.expVec _, x.F.expVec _⟫_ℂ
      rw [coherent_inner x (legMask_valid V false p.1.property) (legMask_valid V false q.1.property),
        coherent_inner x (legMask_valid V true p.2.property) (legMask_valid V true q.2.property),
        ← Complex.exp_add]
      congr 1
      change pairAmp (legMask c V false p.1 + legMask c V true p.2) (pairedAmp c V q) = _
      rw [pair_add_left (legMask_valid V false p.1.property) (legMask_valid V true p.2.property)
        (pairedAmp_valid c V q)]
      unfold pairedAmp
      rw [pair_add_right (legMask_valid V false q.1.property)
        (legMask_valid V true q.2.property) (legMask_valid V false p.1.property),
        pair_add_right (legMask_valid V false q.1.property)
        (legMask_valid V true q.2.property) (legMask_valid V true p.2.property)]
      simp only [show pairAmp (legMask c V false p.1) (legMask c V true q.2) = 0 from
        legMask_pair c V false _ _,
        show pairAmp (legMask c V true p.2) (legMask c V false q.1) = 0 from
          legMask_pair c V true _ _, add_zero, zero_add])
  exact ⟨transportSplit S U, fun f g => U.symm_apply_eq.mpr (hU (f, g)).symm⟩

/-- Split the actual symmetric Fock space into its complementary modes and
the TT modes with frequency in `V`. All scalar modes lie in the first leg. -/
def frequencySplit (V : FrequencyRegion) : Split (legHilbert x V false) (legHilbert x V true) x.H :=
  (split_exists x V).choose

/-- The physical split joins exponential vectors by addition of their two
disjoint amplitude components. -/
theorem frequencySplit_coherent (V : FrequencyRegion) (f g : ValidAmp) :
    (frequencySplit x V).pair (legCoherent x V false f) (legCoherent x V true g) =
      x.F.expVec (legMask c V false f + legMask c V true g) :=
  (split_exists x V).choose_spec f g

private theorem legMask_pair_left (c : Constants) (V : FrequencyRegion) (b : Bool) (f g : Amp) :
    pairAmp f (legMask c V b g) = pairAmp (legMask c V b f) (legMask c V b g) := by
  apply integral_congr_ae
  exact Eventually.of_forall fun p => Finset.sum_congr rfl fun s _ => by
    by_cases h : onLeg c V p s ↔ b = true <;> simp [legMask, h]

private instance legSpace_hasProjection (V : FrequencyRegion) (b : Bool) :
    (legSpace x V b).HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace _

private theorem legProjection_coherent (V : FrequencyRegion) (b : Bool) {f : Amp} (hf : Amplitude f) :
    (legSpace x V b).starProjection (x.F.expVec f) = x.F.expVec (legMask c V b f) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (legCoherent x V b ⟨f, hf⟩).property
  let T := innerSL ℂ (x.F.expVec f - x.F.expVec (legMask c V b f))
  have he : legSpace x V b ≤ T.ker := by
    apply Submodule.topologicalClosure_minimal _ _ T.isClosed_ker
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    change ⟪x.F.expVec f - x.F.expVec (legMask c V b f),
      x.F.expVec (legMask c V b g)⟫_ℂ = 0
    rw [inner_sub_left, coherent_inner x hf (legMask_valid V b g.property),
      coherent_inner x (legMask_valid V b hf) (legMask_valid V b g.property),
      legMask_pair_left, sub_self]
  exact fun w hw => he hw

private theorem mem_legSpace_of_wave (V : FrequencyRegion) (b : Bool) {v : x.H.E}
    (hv : ∀ n, ∀ᵐ p ∂volume, ∀ σ, x.F.wave n v p σ ≠ 0 →
      ∀ i, onLeg c V (p i) (σ i) ↔ b = true) : v ∈ legSpace x V b := by
  apply (Submodule.starProjection_eq_self_iff).mp
  apply eqByTotal (coherent_total x)
  intro f
  rw [← (legSpace x V b).inner_starProjection_left_eq_right, legProjection_coherent x V b f.property,
    ← (x.F.inner _ v).tsum_eq, ← (x.F.inner _ v).tsum_eq]
  apply tsum_congr
  intro n
  apply integral_congr_ae
  filter_upwards [x.F.exponential _ (legMask_valid V b f.property) n,
    x.F.exponential _ f.property n, hv n] with p h₁ h₂ hs
  rw [h₁, h₂]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : x.F.wave n v p σ = 0
  · simp [h]
  · congr 2
    unfold exponentialSector
    congr 1
    exact Finset.prod_congr rfl fun i _ => by simp [legMask, hs σ h i]

private theorem vacancy_coherent (j : ℕ) {f : Amp} (hf : Amplitude f) :
    vacancy a x j (x.F.expVec f) = x.F.expVec (legMask c (reservedIntervals a j) false f) := by
  apply wave_extensionality x.F
  intro n
  filter_upwards [vacancy_wave a x j n (x.F.expVec f), x.F.exponential f hf n,
    x.F.exponential _ (legMask_valid (reservedIntervals a j) false hf) n] with p hQ hp hM
  funext σ
  rw [hQ, hp, hM]
  by_cases hv : Body.vacant a c j p σ
  · rw [ite_eq_left hv]
    unfold exponentialSector
    congr 1
    exact Finset.prod_congr rfl fun i _ => by
      have hi : ¬onLeg c (reservedIntervals a j) (p i) (σ i) := fun h => h.2 (hv i h.1)
      simp [legMask, hi]
  · have he : ∃ i, onLeg c (reservedIntervals a j) (p i) (σ i) := by
      unfold Body.vacant at hv
      push Not at hv
      exact hv
    obtain ⟨i, hi⟩ := he
    rw [ite_eq_right hv, exponentialSector, Finset.prod_eq_zero (Finset.mem_univ i)
      (show legMask c (reservedIntervals a j) false f (p i) (σ i) = 0 by simp [legMask, hi]), zero_div]

private def slotSplit (j : ℕ) : Split (legHilbert x (reservedIntervals a j) false) (legHilbert x (reservedIntervals a j) true) x.H :=
  frequencySplit x (reservedIntervals a j)

private theorem slotSplit_coherent (j : ℕ) (f g : ValidAmp) :
    (slotSplit a x j).pair (legCoherent x (reservedIntervals a j) false f) (legCoherent x (reservedIntervals a j) true g) =
      x.F.expVec (pairedAmp c (reservedIntervals a j) (f, g)) :=
  frequencySplit_coherent x (reservedIntervals a j) f g

private theorem singlet_mem (V : FrequencyRegion) (k l : ℕ)
    (hV : Ioo (a.δ k / 2) (a.δ k) ⊆ V.val) :
    singlet a x k l ∈ legSpace x V true := by
  apply mem_legSpace_of_wave x V true
  intro n
  by_cases hn : n = 2
  · subst n
    filter_upwards [(singlet_exists a x k l).choose_spec.1] with p hp σ h i
    have hi : onLeg c V (p i) (σ i) := by
      by_contra hbad
      apply h
      rw [singlet, hp]
      simp only [pairWave, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      apply mul_eq_zero_of_right
      apply Finset.sum_eq_zero
      intro m _
      unfold repeatedMode productSector
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      by_contra hm
      obtain ⟨hs, hc⟩ := reservedMode_support a c k l m (p i) (σ i) hm
      exact hbad ⟨hV ((a.profiles k l).2.1 hs), hc⟩
    simpa using hi
  · filter_upwards [singlet_other a x k l n hn] with p hp σ h
    exact (h (congrFun hp σ)).elim

/-- Every digit in interval `k` is a vector of the TT leg of that physical
interval alone. -/
theorem singlet_mem_reservedInterval (k l : ℕ) :
    singlet a x k l ∈ legSpace x (reservedInterval a k) true :=
  singlet_mem a x (reservedInterval a k) k l Subset.rfl

private def zeroLabel : ValidAmp := ⟨0, zero_amplitude⟩

private theorem legMask_zero (c : Constants) (V : FrequencyRegion) (b : Bool) :
    legMask c V b (0 : Amp) = 0 := by ext p s; simp [legMask]

private def zeroVector (j : ℕ) : (legHilbert x (reservedIntervals a j) true).E := legCoherent x (reservedIntervals a j) true zeroLabel

private def insertVector (j k : ℕ) (hk : k ∈ Body.neighbours j) :
    ℕ → (legHilbert x (reservedIntervals a j) true).E
  | 0 => zeroVector a x j
  | l + 1 => ⟨singlet a x k l, singlet_mem a x (reservedIntervals a j) k l (fun _ hr => ⟨k, hk, hr⟩)⟩

private theorem zeroVector_coe (j : ℕ) :
    ((zeroVector a x j : legSpace x (reservedIntervals a j) true) : x.H.E) = x.F.o := by
  change x.F.expVec (legMask c (reservedIntervals a j) true 0) = x.F.expVec 0
  rw [legMask_zero]

private theorem inner_zero_singlet (k l : ℕ) : ⟪x.F.o, singlet a x k l⟫_ℂ = 0 := by
  rw [← inner_conj_symm, inner_empty x.F _ _ (fun _ => vacuum_positive x.F), vacuum_empty]
  have h := singlet_other a x k l 0 (by decide)
  rw [Measure.volume_pi_eq_dirac (0 : Shell 0), ae_dirac_eq] at h
  rw [h]
  simp

private theorem insertVector_inner (j k : ℕ) (hk : k ∈ Body.neighbours j) (m l : ℕ) :
    ⟪insertVector a x j k hk m, insertVector a x j k hk l⟫_ℂ = if m = l then 1 else 0 := by
  cases m <;> cases l
  · change ⟪((zeroVector a x j : legSpace x (reservedIntervals a j) true) : x.H.E),
      ((zeroVector a x j : legSpace x (reservedIntervals a j) true) : x.H.E)⟫_ℂ = _
    rw [zeroVector_coe, vacuum_unit, ite_eq_left rfl]
  · change ⟪((zeroVector a x j : legSpace x (reservedIntervals a j) true) : x.H.E), singlet a x k _⟫_ℂ = _
    simp [zeroVector_coe, inner_zero_singlet]
  · change ⟪singlet a x k _, ((zeroVector a x j : legSpace x (reservedIntervals a j) true) : x.H.E)⟫_ℂ = _
    rw [zeroVector_coe, ← inner_conj_symm, inner_zero_singlet]
    simp
  · change ⟪singlet a x k _, singlet a x k _⟫_ℂ = _
    simp [singlet_inner]

private theorem slotSplit_vacuum (j : ℕ) (f : ValidAmp) :
    (slotSplit a x j).pair (legCoherent x (reservedIntervals a j) false f) (zeroVector a x j) =
      x.F.expVec (legMask c (reservedIntervals a j) false f) := by
  rw [zeroVector, slotSplit_coherent]
  congr 1
  simp [pairedAmp, zeroLabel, legMask_zero]

private theorem vacancy_eq_pull (j : ℕ) :
    vacancy a x j = (slotSplit a x j).right.pull (outer (zeroVector a x j) (zeroVector a x j)) := by
  apply onTotal (coherent_total x)
  intro f
  have hjoin := slotSplit_coherent a x j f f
  rw [show pairedAmp c (reservedIntervals a j) (f, f) = f.val from legMask_sum c (reservedIntervals a j) f] at hjoin
  have hv : ⟪zeroVector a x j, legCoherent x (reservedIntervals a j) true f⟫_ℂ = 1 := by
    change ⟪((zeroVector a x j : legSpace x (reservedIntervals a j) true) : x.H.E),
      x.F.expVec (legMask c (reservedIntervals a j) true f)⟫_ℂ = _
    rw [zeroVector_coe, Fock.o, coherent_inner x zero_amplitude (legMask_valid (reservedIntervals a j) true f.property)]
    simp [pairAmp]
  rw [vacancy_coherent a x j f.property, ← hjoin, (slotSplit a x j).second,
    ScalarModel.outer, InnerProductSpace.rankOne_apply, hv, one_smul, slotSplit_vacuum]

private theorem legMask_false_ae (j : ℕ) {f : Amp}
    (hf : ∀ᵐ p ∂volume, Body.inSlot a j (frequency c p) → ∀ u v, f p (tt u v) = 0) :
    legMask c (reservedIntervals a j) false f =ᵐ[volume] f := by
  filter_upwards [hf] with p hp
  funext s
  by_cases h : onLeg c (reservedIntervals a j) p s
  · have hz : f p s = 0 := by
      rcases s with ⟨u, v⟩ | ⟨⟩
      · exact hp h.1 u v
      · exact (h.2 rfl).elim
    simp [legMask, h, hz]
  · simp [legMask, h]

private theorem displacement_on_leg (j : ℕ) (f : ValidAmp)
    (hf : legMask c (reservedIntervals a j) false f =ᵐ[volume] f) (v : (legHilbert x (reservedIntervals a j) true).E) :
    x.F.D f (v : x.H.E) =
      Complex.exp (-pairAmp f f / 2) • (slotSplit a x j).pair (legCoherent x (reservedIntervals a j) false f) v := by
  let L : Between (legHilbert x (reservedIntervals a j) true) x.H := (x.F.D f).toLinearIsometry.toContinuousLinearMap.comp
    (legSpace x (reservedIntervals a j) true).subtypeL
  let R := Complex.exp (-pairAmp f f / 2) •
    pairWith (swapLegs (slotSplit a x j)) (legCoherent x (reservedIntervals a j) false f)
  have he : L = R := by
    apply onTotal (legCoherent_total x (reservedIntervals a j) true)
    intro g
    change x.F.D f (x.F.expVec (legMask c (reservedIntervals a j) true g)) =
      Complex.exp (-pairAmp f f / 2) • (slotSplit a x j).pair
        (legCoherent x (reservedIntervals a j) false f) (legCoherent x (reservedIntervals a j) true g)
    have hz : pairAmp f (legMask c (reservedIntervals a j) true g) = 0 := by
      rw [← legMask_pair c (reservedIntervals a j) false f g]
      apply integral_congr_ae
      filter_upwards [hf] with p hp
      rw [hp]
      rfl
    rw [x.F.ordinary _ _ f.property (legMask_valid (reservedIntervals a j) true g.property), hz, sub_zero,
      slotSplit_coherent]
    congr 1
    apply coherent_ext x (amplitude_add f.property (legMask_valid (reservedIntervals a j) true g.property))
      (pairedAmp_valid c (reservedIntervals a j) (f, g))
    exact hf.symm.add EventuallyEq.rfl
  exact DFunLike.congr_fun he v

private def slotInsert (j k : ℕ) (m : ℕ) : Op x.H :=
  if hk : k ∈ Body.neighbours j then
    (slotSplit a x j).right.pull (outer (insertVector a x j k hk m) (zeroVector a x j))
  else if m = 0 then vacancy a x j else 0

private theorem slotInsert_zero (j k : ℕ) : slotInsert a x j k 0 = vacancy a x j := by
  by_cases hk : k ∈ Body.neighbours j
  · rw [slotInsert, dite_eq_left hk, insertVector, vacancy_eq_pull]
  · simp [slotInsert, hk]

private theorem slotInsert_joint (j k : ℕ) (hk : k ∈ Body.neighbours j) (m l : ℕ) :
    (slotInsert a x j k m).adjoint * slotInsert a x j k l =
      if m = l then vacancy a x j else 0 := by
  let S := slotSplit a x j
  have hmul (P Q : Op (legHilbert x (reservedIntervals a j) true)) : S.right.pull (P * Q) =
      S.right.pull P * S.right.pull Q := by
    apply onTotal (pairTotal S)
    rintro ⟨u, v⟩
    simp only [mul_apply_eq_comp, S.second]
  simp only [slotInsert, dite_eq_left hk, vacancy_eq_pull, ScalarModel.outer]
  rw [← pullAdjoint, ← hmul, InnerProductSpace.adjoint_rankOne]
  change S.right.pull ((InnerProductSpace.rankOne ℂ (zeroVector a x j) (insertVector a x j k hk m)).comp
    (InnerProductSpace.rankOne ℂ (insertVector a x j k hk l) (zeroVector a x j))) = _
  rw [InnerProductSpace.rankOne_comp_rankOne, insertVector_inner]
  split_ifs <;> simp [S]

private theorem slotInsert_action (j k l : ℕ) (hk : k ∈ Body.neighbours j) (f : Amp)
    (hf : Amplitude f) (hV : ∀ᵐ p ∂volume, Body.inSlot a j (frequency c p) →
      ∀ u v, f p (tt u v) = 0) :
    slotInsert a x j k (l + 1) (x.F.D f x.F.o) = x.F.D f (singlet a x k l) := by
  let u : ValidAmp := ⟨f, hf⟩
  have hm := legMask_false_ae a j hV
  have h₀ := displacement_on_leg a x j u hm (zeroVector a x j)
  have h₁ := displacement_on_leg a x j u hm (insertVector a x j k hk (l + 1))
  rw [zeroVector_coe] at h₀
  change x.F.D f (singlet a x k l) = _ at h₁
  change slotInsert a x j k (l + 1) (x.F.D u x.F.o) = _
  rw [h₀, h₁, map_smul, slotInsert, dite_eq_left hk, (slotSplit a x j).second, ScalarModel.outer,
    InnerProductSpace.rankOne_apply, ← show insertVector a x j k hk 0 = zeroVector a x j from rfl,
    insertVector_inner, ite_eq_left rfl, one_smul]

/-- The physical register on every canonical reserve. The complement keeps
all scalar modes and all TT modes outside the assigned bands. -/
def registerMap : Body.RegisterMap x a where
  Q := vacancy a x
  clean j := ⟨vacancy_clean a x j, vacancy_wave a x j⟩
  insert := slotInsert a x
  zero := slotInsert_zero a x
  joint j k hk m l := slotInsert_joint a x j k hk m l
  action j k hk l := ⟨singlet a x k l, singlet_spec a x k l, by
    rw [show x.o = x.F.o from x.Q.vacuum]
    exact slotInsert_action a x j k l hk⟩

end CoherentSplit

end QG.Scalar.Binding.ReservedRegister
