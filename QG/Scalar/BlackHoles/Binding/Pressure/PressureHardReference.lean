import QG.Scalar.BlackHoles.Binding.Pressure.PressureHardPhase
import QG.Scalar.BlackHoles.Binding.Pressure.PressureReferenceSplit
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceFubini
import QG.Canonical.BlackHoles.ReferenceShell

/-! The hard-phase exterior estimate on complete Cartesian spectator fibres. -/

noncomputable section

open Filter MeasureTheory NormedSpace
open scoped Classical ComplexOrder ENNReal InnerProductSpace Laplacian LineDeriv SchwartzMap Topology
open QG.ScalarModel QG.Witness QG.Recognition QG.Scalar.Records QG.Scalar.Geometry
open QG.Scalar.Binding.PressureHardExterior QG.Scalar.Binding.PressureExteriorReference
open QG.Scalar.Binding.PressureHardPhase QG.Scalar.Binding.PressureSymmetricCounts
open QG.Scalar.Binding.PressureFourierThreshold (ambientSpace)

namespace QG.Scalar.Binding.PressureHardReference

open private pull_left_exp pull_left_nonneg from QG.Scalar.BlackHoles.Binding.Pressure.PressureHardExterior
open private tensorGenerator_nonneg from QG.Scalar.BlackHoles.Binding.Pressure.PressureExteriorReference
open private orderedProduct_total from QG.Scalar.BlackHoles.Binding.Pressure.PressureSymmetricCounts

variable {X : Type} [MeasurableSpace X] {m : Measure X}
variable {G K : Hilbert}

/-- The real quadratic form of a bounded operator acting on the complete
Bochner fibre, with the original measure on the spectator variable. -/
theorem fibre_moment (A : FourierLp →L[ℂ] FourierLp) (v : Lp FourierLp 2 m) :
    (⟪v, A.compLpL 2 m v⟫_ℂ).re = ∫ s, (⟪v s, A (v s)⟫_ℂ).re ∂m := by
  rw [L2.inner_def (𝕜 := ℂ) v (A.compLpL 2 m v)]
  simp only [← RCLike.re_eq_complex_re]
  rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) v (A.compLpL 2 m v))]
  exact integral_congr_ae ((A.coeFn_compLpL v).mono fun s hs => by dsimp only; rw [hs])

private theorem integral_sq_eq_lpNorm_sq {a : X → ℝ} (ha : MemLp a 2 m) :
    (∫ s, a s ^ 2 ∂m) = lpNorm a 2 m ^ 2 := by
  let v := ha.toLp a
  have h : (∫ s, a s ^ 2 ∂m) = ⟪v, v⟫_ℝ := by
    rw [L2.inner_def]
    exact integral_congr_ae (ha.coeFn_toLp.mono fun s hs => by
      change v s = a s at hs
      dsimp only
      rw [real_inner_self_eq_norm_sq, hs, Real.norm_eq_abs, sq_abs])
  rw [h, real_inner_self_eq_norm_sq]
  congr 1
  exact Lp.norm_toLp a ha

/-- The Schwartz section and its derivative majorants on the whole spectator
space. Each bound is in the comoving Cartesian momentum coordinate. -/
structure PhaseSections (v : Lp FourierLp 2 m) (b R μ ε D : ℝ) where
  energy : X → ℝ
  zeroth : X → ℝ
  first : X → ℝ
  second : X → ℝ
  zeroth_mem : MemLp zeroth 2 m
  first_mem : MemLp first 2 m
  second_mem : MemLp second 2 m
  sections : ∀ᵐ s ∂m, ∃ u f : Wave,
    v s = f.toLp 2 ∧
    (∀ k, f k = hardPhase b (energy s) R k * u k) ∧
    tsupport (⇑f) ⊆ hardBand R ∧
    (∀ k ∈ tsupport (⇑f), |(energy s + ‖k‖ / R) / R - μ| ≤ ε) ∧
    (∀ k ∈ tsupport (⇑f), |(energy s + ‖k‖ / R) / R| ≤ D) ∧
    ‖u.toLp 2‖ ≤ zeroth s ∧
    (∑ i : Axis, ‖(∂_{axis i} u).toLp 2‖) ≤ first s ∧
    ‖(Δ u).toLp 2‖ ≤ second s

/-- Supply the unphased Schwartz section and the scalar coefficient of the
actual phased vector. The supported phased Schwartz representative is
constructed separately on each spectator fibre. -/
def PhaseSections.of_unphased {v : Lp FourierLp 2 m} {b R μ ε D : ℝ} (hR : 0 < R)
    (energy zeroth first second : X → ℝ)
    (h0 : MemLp zeroth 2 m) (h1 : MemLp first 2 m) (h2 : MemLp second 2 m)
    (h : ∀ᵐ s ∂m, ∃ u : Wave,
      (⇑(v s) =ᵐ[volume] fun k => hardPhase b (energy s) R k * u k) ∧
      tsupport (⇑u) ⊆ hardBand R ∧
      (∀ k ∈ tsupport (⇑u), |(energy s + ‖k‖ / R) / R - μ| ≤ ε) ∧
      (∀ k ∈ tsupport (⇑u), |(energy s + ‖k‖ / R) / R| ≤ D) ∧
      ‖u.toLp 2‖ ≤ zeroth s ∧
      (∑ i : Axis, ‖(∂_{axis i} u).toLp 2‖) ≤ first s ∧
      ‖(Δ u).toLp 2‖ ≤ second s) :
    PhaseSections v b R μ ε D where
  energy := energy
  zeroth := zeroth
  first := first
  second := second
  zeroth_mem := h0
  first_mem := h1
  second_mem := h2
  sections := by
    filter_upwards [h] with s hs
    obtain ⟨u, hv, hb, hshell, henergy, hzeroth, hfirst, hsecond⟩ := hs
    obtain ⟨f, hf, hs⟩ := exists_hardPhase_wave b (energy s) R hR u hb
    have hvf : v s = f.toLp 2 := by
      apply Lp.ext
      filter_upwards [hv, f.coeFn_toLp 2 volume] with k hk hl
      exact hk.trans ((hf k).symm.trans hl.symm)
    exact ⟨u, f, hvf, hf, hs.trans hb, fun k hk => hshell k (hs hk),
      fun k hk => henergy k (hs hk), hzeroth, hfirst, hsecond⟩

/-- The bound after integration. Derivative ratios are allowed to vary
across the spectators. -/
def PhaseSections.amplitudeBound {v : Lp FourierLp 2 m} {b R μ ε D : ℝ}
    (P : PhaseSections v b R μ ε D) : ℝ :=
  (lpNorm P.second 2 m + 2 * (|b| * D) * lpNorm P.first 2 m +
    shellMomentError b R μ ε D * lpNorm P.zeroth 2 m) / (16 - (b * μ) ^ 2)

private theorem lpNorm_nonneg_smul (a : ℝ) (ha : 0 ≤ a) (f : X → ℝ) :
    lpNorm (a • f) 2 m = a * lpNorm f 2 m := by
  rw [lpNorm_const_smul]
  simp [Real.norm_eq_abs, abs_of_nonneg ha]

set_option maxHeartbeats 800000 in
theorem PhaseSections.moment_le {v : Lp FourierLp 2 m} {b R μ ε D : ℝ}
    (P : PhaseSections v b R μ ε D) (hR : 0 < R) (hε : 0 ≤ ε) (hD : 0 ≤ D)
    (hB : (b * μ) ^ 2 < 16) :
    (⟪v, (oneBodyExterior R).compLpL 2 m v⟫_ℂ).re ≤ P.amplitudeBound ^ 2 := by
  let A : FourierLp →L[ℂ] FourierLp := oneBodyExterior R
  change (⟪v, A.compLpL 2 m v⟫_ℂ).re ≤ P.amplitudeBound ^ 2
  let L := 2 * (|b| * D)
  let E := shellMomentError b R μ ε D
  let gap := 16 - (b * μ) ^ 2
  let a := gap⁻¹ • (P.second + L • P.first + E • P.zeroth)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hE : 0 ≤ E := by dsimp [E, shellMomentError]; positivity
  have hgap : 0 < gap := sub_pos.mpr hB
  have ha : MemLp a 2 m :=
    ((P.second_mem.add (P.first_mem.const_smul L)).add
      (P.zeroth_mem.const_smul E)).const_smul gap⁻¹
  have hPoint : ∀ᵐ s ∂m, (⟪v s, oneBodyExterior R (v s)⟫_ℂ).re ≤ a s ^ 2 := by
    filter_upwards [P.sections] with s hs
    obtain ⟨u, f, hv, hf, hBand, hShell, hEnergy, h0, h1, h2⟩ := hs
    rw [hv, oneBodyExterior_quadratic_of_support hR f hBand, Complex.ofReal_re]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    apply (hardPhase_exterior_bound b (P.energy s) R μ ε D hR hε hD hB u f
      hf hBand hShell hEnergy).trans
    change (_ + L * _ + E * _) / gap ≤ gap⁻¹ * (P.second s + L * P.first s + E * P.zeroth s)
    rw [← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right
      (add_le_add (add_le_add h2 (mul_le_mul_of_nonneg_left h1 hL))
        (mul_le_mul_of_nonneg_left h0 hE)) hgap.le
  have hi : Integrable (fun s => (⟪v s, oneBodyExterior R (v s)⟫_ℂ).re) m := by
    apply (L2.integrable_inner (𝕜 := ℂ) v (A.compLpL 2 m v)).re.congr
    exact (A.coeFn_compLpL v).mono fun s hs => by
      change (⟪v s, A.compLpL 2 m v s⟫_ℂ).re = (⟪v s, A (v s)⟫_ℂ).re
      rw [hs]
  have hLp : lpNorm a 2 m ≤ P.amplitudeBound := by
    rw [show a = gap⁻¹ • (P.second + L • P.first + E • P.zeroth) from rfl,
      lpNorm_nonneg_smul _ (inv_nonneg.mpr hgap.le), PhaseSections.amplitudeBound,
      div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hgap.le)
    have hTwo : (1 : ℝ≥0∞) ≤ 2 := one_le_two
    have hFirst : lpNorm (P.second + L • P.first) 2 m ≤
        lpNorm P.second 2 m + lpNorm (L • P.first) 2 m :=
      lpNorm_add_le (g := L • P.first) P.second_mem hTwo
    calc
      _ ≤ lpNorm (P.second + L • P.first) 2 m + lpNorm (E • P.zeroth) 2 m :=
        lpNorm_add_le (g := E • P.zeroth) (P.second_mem.add (P.first_mem.const_smul L)) hTwo
      _ ≤ (lpNorm P.second 2 m + lpNorm (L • P.first) 2 m) + lpNorm (E • P.zeroth) 2 m :=
        add_le_add_left hFirst _
      _ = _ := by rw [lpNorm_nonneg_smul (m := m) _ hL, lpNorm_nonneg_smul (m := m) _ hE]
  rw [fibre_moment]
  have ha2 : Integrable (fun s => a s ^ 2) m := by
    simpa only [Real.norm_eq_abs, sq_abs] using ha.integrable_norm_pow (p := 2) (by decide)
  exact (integral_mono_ae hi ha2 hPoint).trans
    (by rw [integral_sq_eq_lpNorm_sq ha]; exact pow_le_pow_left₀ lpNorm_nonneg hLp 2)

section Count

variable (T : TensorModel ambientSpace)

/-- The ordered action of a one-body operator on the specified hard leg. -/
def orderedLeg (A : Op ambientSpace) : (n : ℕ) → Fin n → Op (T.carrier n)
  | 0, i => Fin.elim0 i
  | n + 1, i => Fin.cases ((T.split n).left.pull A)
    (fun j => (T.split n).right.pull (orderedLeg A n j)) i

theorem tensorGenerator_eq_sum_orderedLeg (A : Op ambientSpace) (n : ℕ) :
    tensorGenerator T A n = ∑ i : Fin n, orderedLeg T A n i := by
  induction n with
  | zero => simp [tensorGenerator]
  | succ n ih =>
    rw [tensorGenerator, Fin.sum_univ_succ, ih, map_sum]
    simp only [orderedLeg, Fin.cases_zero, Fin.cases_succ]

theorem orderedLeg_product (A : Op ambientSpace) (n : ℕ) (i : Fin n)
    (f : Fin n → ambientSpace.E) (z : (T.carrier 0).E) :
    orderedLeg T A n i (orderedProduct T n f z) =
      orderedProduct T n (Function.update f i (A (f i))) z := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [orderedLeg, Fin.cases_zero, orderedProduct, (T.split n).first,
        Function.update_self]
      have h : Function.update f 0 (A (f 0)) ∘ Fin.succ = f ∘ Fin.succ := by
        funext j
        exact Function.update_of_ne (Fin.succ_ne_zero j) _ _
      rw [h]
    · simp only [orderedLeg, Fin.cases_succ, orderedProduct, (T.split n).second, ih,
        Function.update_of_ne (Fin.succ_ne_zero j).symm]
      have h : Function.update f j.succ (A (f j.succ)) ∘ Fin.succ =
          Function.update (f ∘ Fin.succ) j (A (f j.succ)) :=
        Fin.tail_update_succ f j (A (f j.succ))
      rw [h]
      rfl

/-- For any fixed count the operator sum on the entangled reference is the
sum of its individual leg moments on the same joint vector. -/
theorem split_count_loss_of_leg_moments (n : ℕ) (S : Split (T.carrier n) K G)
    {R l : ℝ} (hl : 0 ≤ l) (v : G.E) (cost : Fin n → ℝ)
    (hcost : ∀ i, (⟪v, S.left.pull (orderedLeg T (oneBodyExterior R) n i) v⟫_ℂ).re ≤ cost i) :
    let D := tensorGenerator T (oneBodyExterior R) n
    0 ≤ (⟪v, (1 - S.left.pull (exp ((-l) • D))) v⟫_ℂ).re ∧
      (⟪v, (1 - S.left.pull (exp ((-l) • D))) v⟫_ℂ).re ≤ l * ∑ i, cost i := by
  let D := tensorGenerator T (oneBodyExterior R) n
  have hExp := exponential_loss_le (S.left.pull D)
    (pull_left_nonneg S (tensorGenerator_nonneg T (oneBodyExterior_contraction R).1 n)) hl v
  dsimp only
  rw [pull_left_exp, ContinuousLinearMap.map_smul_of_tower]
  refine ⟨hExp.1, hExp.2.trans (mul_le_mul_of_nonneg_left ?_ hl)⟩
  dsimp only [D]
  simp only [tensorGenerator_eq_sum_orderedLeg, map_sum, sum_apply,
    inner_sum, Complex.re_sum]
  exact Finset.sum_le_sum fun i _ => hcost i

/-- Apply the phase bound through the reference split. The chart hypotheses
assert that each ordered leg acts on its own fibre in the full spectator
measure for an arbitrary joint reference vector. -/
theorem split_count_loss_of_phase_sections (n : ℕ) (S : Split (T.carrier n) K G)
    {b R μ ε D l : ℝ} (hR : 0 < R) (hε : 0 ≤ ε) (hD : 0 ≤ D)
    (hB : (b * μ) ^ 2 < 16) (hl : 0 ≤ l) (v : G.E)
    (J : Fin n → G.E →ₗᵢ[ℂ] Lp FourierLp 2 m)
    (hJ : ∀ i, J i (S.left.pull (orderedLeg T (oneBodyExterior R) n i) v) =
      (oneBodyExterior R).compLpL 2 m (J i v))
    (P : ∀ i, PhaseSections (J i v) b R μ ε D) :
    let A := tensorGenerator T (oneBodyExterior R) n
    0 ≤ (⟪v, (1 - S.left.pull (exp ((-l) • A))) v⟫_ℂ).re ∧
      (⟪v, (1 - S.left.pull (exp ((-l) • A))) v⟫_ℂ).re ≤
        l * ∑ i, (P i).amplitudeBound ^ 2 := by
  apply split_count_loss_of_leg_moments T n S hl v (fun i => (P i).amplitudeBound ^ 2)
  intro i
  rw [← (J i).inner_map_map, hJ]
  exact (P i).moment_le hR hε hD hB

end Count

section Cartesian

open QG.Scalar.Binding.BindingSourceFubini (productFubini ae_productFubini_coe)
open QG.Scalar.Binding.PressureFockCounts (orderedChart orderedChart_ae ShellLp vacuumCoordinate)

variable (T : TensorModel ambientSpace)

private def insertLeg {n : ℕ} (i : Fin (n + 1)) :
    Shell n × Space3 ≃ᵐ Shell (n + 1) :=
  MeasurableEquiv.prodComm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ => Space3) i).symm

private theorem insertLeg_measurePreserving {n : ℕ} (i : Fin (n + 1)) :
    MeasurePreserving (insertLeg i) ((volume : Measure (Shell n)).prod volume) volume :=
  ((volume_preserving_piFinSuccAbove (fun _ => Space3) i).symm _).comp Measure.measurePreserving_swap

private theorem shellArgument_mem_map {n : ℕ} {a : ℝ} (ha : a ≠ 0) (f : ShellLp n) :
    MemLp (⇑f) 2 (Measure.map (fun k : Shell n => a • k) volume) := by
  rw [Measure.map_addHaar_smul volume ha]
  exact (Lp.memLp f).smul_measure ENNReal.ofReal_ne_top

private theorem shellArgument_mem {n : ℕ} {a : ℝ} (ha : a ≠ 0) (f : ShellLp n) :
    MemLp (fun k : Shell n => f (a • k)) 2 volume :=
  (shellArgument_mem_map ha f).comp_of_map (measurable_const_smul a).aemeasurable

private def shellArgument {n : ℕ} {a : ℝ} (ha : a ≠ 0) (f : ShellLp n) : ShellLp n :=
  (shellArgument_mem ha f).toLp _

private theorem shellArgument_ae {n : ℕ} {a : ℝ} (ha : a ≠ 0) (f : ShellLp n) :
    ⇑(shellArgument ha f) =ᵐ[volume] fun k : Shell n => f (a • k) :=
  (shellArgument_mem ha f).coeFn_toLp

private def shellArgumentCLM {n : ℕ} {a : ℝ} (ha : a ≠ 0) :
    ShellLp n →L[ℂ] ShellLp n := by
  let q := Measure.quasiMeasurePreserving_smul (volume : Measure (Shell n)) ha
  let L : ShellLp n →ₗ[ℂ] ShellLp n :=
    { toFun := shellArgument ha
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [shellArgument_ae ha (f + g), shellArgument_ae ha f, shellArgument_ae ha g,
          Lp.coeFn_add (shellArgument ha f) (shellArgument ha g),
          q.ae (Lp.coeFn_add f g)] with k hfg hf hg hL hR
        change shellArgument ha (f + g) k = (shellArgument ha f + shellArgument ha g) k
        rw [hfg, hL]
        exact hR.trans (congrArg₂ (· + ·) hf.symm hg.symm)
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [shellArgument_ae ha (c • f), shellArgument_ae ha f,
          Lp.coeFn_smul c (shellArgument ha f), q.ae (Lp.coeFn_smul c f)] with k hcf hf hL hR
        change shellArgument ha (c • f) k = (c • shellArgument ha f) k
        rw [hcf, hL]
        exact hR.trans (congrArg (c • ·) hf.symm) }
  let C : ℝ≥0∞ := ENNReal.ofReal |(a ^ Module.finrank ℝ (Shell n))⁻¹|
  refine L.mkContinuous (C ^ (1 / (2 : ℝ≥0∞)).toReal).toReal (fun f => ?_)
  change ‖shellArgument ha f‖ ≤ _ * ‖f‖
  rw [shellArgument, Lp.norm_toLp]
  change (eLpNorm (⇑f ∘ (fun k : Shell n => a • k)) 2 volume).toReal ≤ _
  rw [← eLpNorm_map_measure (p := 2) (shellArgument_mem_map ha f).aestronglyMeasurable
      (measurable_const_smul a).aemeasurable, Measure.map_addHaar_smul volume ha]
  change (eLpNorm (⇑f) 2 (C • volume)).toReal ≤ _
  rw [eLpNorm_smul_measure_of_ne_top ENNReal.ofNat_ne_top _ C (Lp.aestronglyMeasurable f),
    smul_eq_mul, ENNReal.toReal_mul, Lp.norm_def]

private theorem shellArgumentCLM_apply {n : ℕ} {a : ℝ} (ha : a ≠ 0) (f : ShellLp n) :
    shellArgumentCLM ha f = shellArgument ha f := rfl

/-- The physical ordered Fock coefficient, evaluated at `k/R`, equals the
comoving coefficient times the standard product dilation factor. -/
theorem orderedChart_physical_comoving {R : ℝ} (hR : 0 < R) (n : ℕ) (v : (T.carrier n).E) :
    ∀ᵐ k : Shell n ∂volume, orderedChart hR T n v (R⁻¹ • k) =
      (((R ^ (3 / 2 : ℝ) : ℝ) : ℂ) ^ n) * orderedChart (R := 1) (by norm_num) T n v k := by
  let c : ℂ := ((R ^ (3 / 2 : ℝ) : ℝ) : ℂ) ^ n
  let J := (shellArgumentCLM (n := n) (inv_ne_zero hR.ne')).comp
    (orderedChart hR T n).toContinuousLinearMap
  let K := c • (orderedChart (R := 1) (by norm_num) T n).toContinuousLinearMap
  have h : J = K := by
    apply onTotal (orderedProduct_total T n)
    rintro ⟨f,z⟩
    let f₀ : Fin n → FourierLp := f
    let u := orderedProduct T n f z
    let q := Measure.quasiMeasurePreserving_smul (volume : Measure (Shell n)) (inv_ne_zero hR.ne')
    simp only [J, K, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      smul_apply, shellArgumentCLM_apply]
    change shellArgument (inv_ne_zero hR.ne') (orderedChart hR T n u) =
      c • orderedChart (R := 1) (by norm_num) T n u
    apply Lp.ext
    filter_upwards [shellArgument_ae (inv_ne_zero hR.ne') (orderedChart hR T n u),
      Lp.coeFn_smul c (orderedChart (R := 1) (by norm_num) T n u),
      q.ae (orderedChart_ae hR T n f z), orderedChart_ae (R := 1) (by norm_num) T n f z]
      with k h₁ h₂ h₃ h₄
    rw [h₁, h₂]
    change orderedChart hR T n u (R⁻¹ • k) = c * orderedChart (R := 1) (by norm_num) T n u k
    change orderedChart hR T n u (R⁻¹ • k) =
      vacuumCoordinate T z * ∏ j, ((R ^ (3 / 2 : ℝ) : ℝ) : ℂ) * f₀ j (R • (R⁻¹ • k) j) at h₃
    change orderedChart (R := 1) (by norm_num) T n u k =
      vacuumCoordinate T z * ∏ j, ((1 ^ (3 / 2 : ℝ) : ℝ) : ℂ) * f₀ j ((1 : ℝ) • k j) at h₄
    rw [h₃, h₄]
    simp only [Pi.smul_apply, smul_smul, mul_inv_cancel₀ hR.ne', one_smul, Real.one_rpow,
      Complex.ofReal_one, one_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, c]
    ring
  have hw : shellArgument (inv_ne_zero hR.ne') (orderedChart hR T n v) =
      c • orderedChart (R := 1) (by norm_num) T n v := by
    simpa only [J, K, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      smul_apply, shellArgumentCLM_apply] using DFunLike.congr_fun h v
  filter_upwards [shellArgument_ae (inv_ne_zero hR.ne') (orderedChart hR T n v),
    Lp.coeFn_smul c (orderedChart (R := 1) (by norm_num) T n v)] with k h₁ h₂
  exact h₁.symm.trans ((congrArg (fun a : ShellLp n => a k) hw).trans h₂)

/-- The untransformed coefficients of the ordered hard count, read along leg
`i` with Lebesgue measure on every remaining comoving momentum. -/
def cartesianChart {n : ℕ} (i : Fin (n + 1)) :
    (T.carrier (n + 1)).E →ₗᵢ[ℂ] Lp FourierLp 2 (volume : Measure (Shell n)) :=
  (productFubini (volume : Measure (Shell n)) volume).toLinearIsometry.comp
    ((Lp.compMeasurePreservingₗᵢ ℂ (insertLeg i) (insertLeg_measurePreserving i)).comp
      (orderedChart (R := 1) (by norm_num) T (n + 1)))

theorem cartesianChart_ae {n : ℕ} (i : Fin (n + 1)) (v : (T.carrier (n + 1)).E) :
    ∀ᵐ s : Shell n ∂volume, ⇑(cartesianChart T i v s) =ᵐ[volume]
      fun k => orderedChart (R := 1) (by norm_num) T (n + 1) v (i.insertNth k s) := by
  let a := orderedChart (R := 1) (by norm_num) T (n + 1) v
  let hp := insertLeg_measurePreserving i
  let w := Lp.compMeasurePreservingₗᵢ ℂ (insertLeg i) hp a
  change ∀ᵐ s : Shell n ∂volume, ⇑(productFubini volume volume w s) =ᵐ[volume] _
  filter_upwards [ae_productFubini_coe w,
    Measure.ae_ae_eq_curry_of_prod (Lp.coeFn_compMeasurePreserving a hp)] with s h₁ h₂
  exact h₁.trans h₂

private theorem cartesianChart_product {n : ℕ} (i : Fin (n + 1))
    (f : Fin (n + 1) → FourierLp) (z : (T.carrier 0).E) :
    cartesianChart T i (orderedProduct T (n + 1) f z) =ᵐ[volume]
      fun s => (vacuumCoordinate T z * ∏ j, f (i.succAbove j) (s j)) • f i := by
  let v := orderedProduct T (n + 1) f z
  have ha := orderedChart_ae (R := 1) (by norm_num) T (n + 1) f z
  simp only [Real.one_rpow, Complex.ofReal_one, one_mul, one_smul] at ha
  have hProd : ∀ᵐ p : Shell n × Space3 ∂(volume : Measure (Shell n)).prod volume,
      orderedChart (R := 1) (by norm_num) T (n + 1) v (insertLeg i p) =
        vacuumCoordinate T z * ∏ j, f j (insertLeg i p j) :=
    (insertLeg_measurePreserving i).quasiMeasurePreserving.ae
      (p := fun p => orderedChart (R := 1) (by norm_num) T (n + 1) v p =
        vacuumCoordinate T z * ∏ j, f j (p j)) ha
  filter_upwards [cartesianChart_ae T i v, Measure.ae_ae_eq_curry_of_prod hProd]
    with s h₁ h₂
  change cartesianChart T i v s = (_ : ℂ) • f i
  apply Lp.ext
  filter_upwards [h₁, h₂, Lp.coeFn_smul
    (vacuumCoordinate T z * ∏ j, f (i.succAbove j) (s j)) (f i)] with k hk₁ hk₂ hk₃
  change cartesianChart T i v s k = _ at hk₁
  change orderedChart (R := 1) (by norm_num) T (n + 1) v (i.insertNth k s) =
    vacuumCoordinate T z * ∏ j, f j (i.insertNth (α := fun _ => Space3) k s j) at hk₂
  rw [hk₁, hk₂, hk₃, i.prod_univ_succAbove]
  simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, mul_left_comm, mul_comm]

set_option maxHeartbeats 1000000 in
/-- The ordered one-leg operator acts by its ordinary pointwise lift in the
literal Cartesian Fubini coordinates. -/
theorem cartesianChart_orderedLeg {n : ℕ} (i : Fin (n + 1))
    (A : Op ambientSpace) (v : (T.carrier (n + 1)).E) :
    cartesianChart T i (orderedLeg T A (n + 1) i v) =
      A.compLpL 2 volume (cartesianChart T i v) := by
  let B : FourierLp →L[ℂ] FourierLp := A
  let J := (cartesianChart T i).toContinuousLinearMap
  let L := orderedLeg T A (n + 1) i
  have h : J.comp L = (B.compLpL 2 volume).comp J := by
    apply onTotal (orderedProduct_total T (n + 1))
    rintro ⟨f,z⟩
    change cartesianChart T i (orderedLeg T A (n + 1) i (orderedProduct T (n + 1) f z)) =
      B.compLpL 2 volume (cartesianChart T i (orderedProduct T (n + 1) f z))
    rw [orderedLeg_product T A (n + 1) i f z]
    apply Lp.ext
    filter_upwards [cartesianChart_product T i (Function.update f i (A (f i))) z,
      cartesianChart_product T i f z,
      B.coeFn_compLpL (cartesianChart T i (orderedProduct T (n + 1) f z))]
      with s h₁ h₂ h₃
    let f₀ : Fin (n + 1) → FourierLp := f
    let g := Function.update f₀ i (B (f₀ i))
    let a := vacuumCoordinate T z * ∏ j, f₀ (i.succAbove j) (s j)
    have hg : (vacuumCoordinate T z * ∏ j, g (i.succAbove j) (s j)) • g i =
        a • B (f₀ i) := by
      simp only [g, a, Function.update_self, Function.update_of_ne (Fin.succAbove_ne _ _)]
    exact h₁.trans (hg.trans ((B.map_smul a (f i)).symm.trans
      ((congrArg B h₂.symm).trans h₃.symm)))
  exact DFunLike.congr_fun h v

end Cartesian

section ReferenceShell

open QG.ScalarModel.BH QG.ScalarModel.BH.Body
open QG.Canonical.ReferenceShell (Packet)

/-- Freezing all other Cartesian legs and rescaling to comoving momentum
costs `R⁻ʲ` in an order-`j` derivative. The full derivative is evaluated at
the same physical configuration, before freezing. -/
theorem frozen_derivative_le {n j : ℕ} {R : ℝ} (hR : 0 < R)
    (g : Shell (n + 1) → ℂ) (hg : ContDiff ℝ j g)
    (i : Fin (n + 1)) (s : Shell n) (k : Space3) :
    ‖iteratedFDeriv ℝ j (fun x : Space3 => g (R⁻¹ • i.insertNth x s)) k‖ ≤
      (R⁻¹) ^ j * ‖iteratedFDeriv ℝ j g (R⁻¹ • i.insertNth k s)‖ := by
  let L : Space3 →L[ℝ] Shell (n + 1) :=
    R⁻¹ • ContinuousLinearMap.single ℝ (fun _ : Fin (n + 1) => Space3) i
  let a : Shell (n + 1) := R⁻¹ • i.insertNth 0 s
  have hAffine (x : Space3) : L x + a = R⁻¹ • i.insertNth x s := by
    funext p
    refine (Fin.forall_iff_succAbove (P := fun p => (L x + a) p = (R⁻¹ • i.insertNth x s : Shell (n + 1)) p) i).mpr
      ⟨?_, ?_⟩ p
    · simp [L, a, Fin.insertNth_apply_same]
    · intro q
      simp [L, a, Fin.insertNth_apply_succAbove, Fin.succAbove_ne]
  have hL : ‖L‖ ≤ R⁻¹ := by
    dsimp only [L]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hR.le) (ContinuousLinearMap.norm_single_le_one _ _ _)
  have hFun : (fun x : Space3 => g (R⁻¹ • i.insertNth x s)) = (fun x => g (x + a)) ∘ L :=
    funext fun x => congrArg g (hAffine x).symm
  have hShift : ContDiff ℝ j (fun x : Shell (n + 1) => g (x + a)) :=
    hg.comp (contDiff_id.add contDiff_const)
  rw [hFun, L.iteratedFDeriv_comp_right hShift k le_rfl, iteratedFDeriv_comp_add_right,
    hAffine, mul_comm]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hL j) (norm_nonneg _)

/-- The physical energy of the frozen hard momenta in comoving coordinates. -/
def frozenEnergy {n : ℕ} (R : ℝ) (s : Shell n) : ℝ := ∑ j, ‖s j‖ / R

/-- The sharp band alone supplies a uniform bound on the normalized total
energy, with `D = 0.17 n` for an ordered `n`-leg hard coefficient. -/
theorem normalized_energy_le_of_hardBand {n : ℕ} {R : ℝ} (hR : 0 < R)
    (s : Shell n) (h : ∀ j, s j ∈ PressureExteriorReference.hardBand R) :
    |frozenEnergy R s / R| ≤ 0.17 * n := by
  have hNonneg : 0 ≤ frozenEnergy R s :=
    Finset.sum_nonneg fun j _ => div_nonneg (norm_nonneg _) hR.le
  rw [abs_of_nonneg (div_nonneg hNonneg hR.le), frozenEnergy, Finset.sum_div]
  calc
    _ ≤ ∑ _ : Fin n, (0.17 : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      have hj := (h j).2
      apply (div_le_iff₀ hR).2
      apply (div_le_iff₀ hR).2
      convert hj using 1
      ring
    _ = _ := by simp [mul_comm]

/-- The argument of the canonical coefficient before normalizing Planck
length and applying the comoving dilation. -/
def nativeMomentum {n : ℕ} (c : Constants) (R : ℝ) (k : Shell n) : Shell n :=
  fun j => (c.length * R)⁻¹ • k j

theorem nativeMomentum_energy {n : ℕ} (c : Constants) {R : ℝ} (hR : 0 < R)
    (i : Fin (n + 1)) (s : Shell n) (k : Space3) :
    energy c (nativeMomentum c R (i.insertNth k s)) = frozenEnergy R s + ‖k‖ / R := by
  have hL : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  unfold energy nativeMomentum frozenEnergy
  simp only [frequency, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (mul_pos hL hR))]
  have hScale (x : Space3) : c.length * ((c.length * R)⁻¹ * ‖x‖) = ‖x‖ / R := by
    field_simp
  simp_rw [hScale]
  rw [i.sum_univ_succAbove]
  simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, add_comm]

/-- Freezing every other leg of the installed isolated scalar coefficient
gives the literal phase used by the pressure estimate. Any constant
normalization of the dilated coefficient can multiply both sides. -/
theorem canonical_coefficient_frozen (c : Constants) (b : Radius) {R : ℝ} (hR : 0 < R)
    (g : Shell 8 → ℝ) (i : Fin 8) (s : Shell 7) (k : Space3) :
    QG.Canonical.ReferenceShell.coefficient c b g (nativeMomentum c R (i.insertNth k s)) =
      hardPhase b.b (frozenEnergy R s) R k * g (nativeMomentum c R (i.insertNth k s)) := by
  unfold QG.Canonical.ReferenceShell.coefficient cis hardPhase
  rw [nativeMomentum_energy c hR]

theorem canonical_relative_shell {c : Constants} {x : Realized c} {b : Radius} {z : Narrow}
    {M C : ℝ} {v : x.H.E} {g : Shell 8 → ℝ} (P : Packet x b z M C v g)
    {R : ℝ} (hR : 0 < R) (i : Fin 8) (s : Shell 7) (k : Space3)
    (hk : nativeMomentum c R (i.insertNth k s) ∈ tsupport g) :
    |(frozenEnergy R s + ‖k‖ / R) / R - M / R| ≤ C * M ^ (-1 + z.τ) / R := by
  rw [← nativeMomentum_energy c hR i s k, ← sub_div, abs_div, abs_of_pos hR]
  apply div_le_div_of_nonneg_right _ hR.le
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans (P.support _ hk).2

end ReferenceShell

/-- A norm approximation to the reference suffices when the generator is
uniformly bounded. The error estimate compares the two quadratic forms
before applying the positive-operator exponential bound. -/
theorem loss_of_approx_moment (A : Op G) (hA : 0 ≤ A) {l c : ℝ} (hl : 0 ≤ l)
    (v w : G.E) (hc : (⟪w, A w⟫_ℂ).re ≤ c) :
    0 ≤ (⟪v, (1 - exp ((-l) • A)) v⟫_ℂ).re ∧
      (⟪v, (1 - exp ((-l) • A)) v⟫_ℂ).re ≤
        l * (c + ‖A‖ * ‖v - w‖ * (‖v‖ + ‖w‖)) := by
  have h₁ := (re_inner_le_norm (𝕜 := ℂ) (v - w) (A v)).trans
    (mul_le_mul_of_nonneg_left (A.le_opNorm v) (norm_nonneg _))
  have h₂ := (re_inner_le_norm (𝕜 := ℂ) w (A (v - w))).trans
    (mul_le_mul_of_nonneg_left (A.le_opNorm (v - w)) (norm_nonneg _))
  have hMoment : (⟪v, A v⟫_ℂ).re =
      (⟪w, A w⟫_ℂ).re + (⟪v - w, A v⟫_ℂ).re + (⟪w, A (v - w)⟫_ℂ).re := by
    simp only [map_sub, inner_sub_left, inner_sub_right, Complex.sub_re]
    ring
  have he := exponential_loss_le A hA hl v
  refine ⟨he.1, he.2.trans (mul_le_mul_of_nonneg_left ?_ hl)⟩
  rw [hMoment]
  simp only [RCLike.re_eq_complex_re] at h₁ h₂
  linarith only [hc, h₁, h₂,
    show ‖A‖ * ‖v - w‖ * (‖v‖ + ‖w‖) =
      ‖v - w‖ * (‖A‖ * ‖v‖) + ‖w‖ * (‖A‖ * ‖v - w‖) by ring]

section TwoCounts

open QG.Scalar.Binding.PressureFockCounts (twoCountGenerator twoCountGenerator_eight
  twoCountGenerator_nine)

variable (T : TensorModel ambientSpace)

theorem cartesian_count_moment_le {n : ℕ} {b R μ ε D : ℝ}
    (hR : 0 < R) (hε : 0 ≤ ε) (hD : 0 ≤ D) (hB : (b * μ) ^ 2 < 16)
    (v : (T.carrier (n + 1)).E)
    (P : ∀ i : Fin (n + 1), PhaseSections (cartesianChart T i v) b R μ ε D) :
    (⟪v, tensorGenerator T (oneBodyExterior R) (n + 1) v⟫_ℂ).re ≤
      ∑ i, (P i).amplitudeBound ^ 2 := by
  simp only [tensorGenerator_eq_sum_orderedLeg, sum_apply,
    inner_sum, Complex.re_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← (cartesianChart T i).inner_map_map, cartesianChart_orderedLeg T i (oneBodyExterior R) v]
  exact (P i).moment_le hR hε hD hB

theorem twoCount_moment (F : CountEmbeddings T G) (B : Op ambientSpace)
    (u₈ : (symmetricHilbert T 8).E) (u₉ : (symmetricHilbert T 9).E) :
    let v := F.eight u₈ + F.nine u₉
    ⟪v, twoCountGenerator T F B v⟫_ℂ =
      ⟪symmetricInclusion T 8 u₈, tensorGenerator T B 8 (symmetricInclusion T 8 u₈)⟫_ℂ +
      ⟪symmetricInclusion T 9 u₉, tensorGenerator T B 9 (symmetricInclusion T 9 u₉)⟫_ℂ := by
  have hReverse (a : (symmetricHilbert T 9).E) (b : (symmetricHilbert T 8).E) :
      ⟪F.nine a, F.eight b⟫_ℂ = 0 := by
    rw [← inner_conj_symm, F.orthogonal, map_zero]
  simp only [map_add, twoCountGenerator_eight, twoCountGenerator_nine, inner_add_left,
    inner_add_right, F.orthogonal, hReverse, LinearIsometry.inner_map_map, add_zero, zero_add,
    onSymmetric, sandwichEntry]
  rfl

/-- The fixed-parameter exterior loss on the two orthogonal installed count embeddings,
given the sharp-band phase sections of the two coefficients. -/
theorem reference_loss_of_cartesian_sections (F : CountEmbeddings T G)
    {b R μ ε D l : ℝ} (hR : 0 < R) (hε : 0 ≤ ε) (hD : 0 ≤ D)
    (hB : (b * μ) ^ 2 < 16) (hl : 0 ≤ l)
    (u₈ : (symmetricHilbert T 8).E) (u₉ : (symmetricHilbert T 9).E)
    (P₈ : ∀ i : Fin 8, PhaseSections
      (cartesianChart T (n := 7) i (symmetricInclusion T 8 u₈)) b R μ ε D)
    (P₉ : ∀ i : Fin 9, PhaseSections
      (cartesianChart T (n := 8) i (symmetricInclusion T 9 u₉)) b R μ ε D) :
    let v := F.eight u₈ + F.nine u₉
    let E := exp ((-l) • twoCountGenerator T F (oneBodyExterior R))
    0 ≤ (⟪v, (1 - E) v⟫_ℂ).re ∧
      (⟪v, (1 - E) v⟫_ℂ).re ≤ l *
        ((∑ i, (P₈ i).amplitudeBound ^ 2) + (∑ i, (P₉ i).amplitudeBound ^ 2)) := by
  let v := F.eight u₈ + F.nine u₉
  let A := twoCountGenerator T F (oneBodyExterior R)
  have h := exponential_loss_le A (twoCountGenerator_nonneg T F R) hl v
  refine ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_left ?_ hl)⟩
  rw [twoCount_moment T F (oneBodyExterior R) u₈ u₉, Complex.add_re]
  exact add_le_add (cartesian_count_moment_le T hR hε hD hB _ P₈)
    (cartesian_count_moment_le T hR hε hD hB _ P₉)

end TwoCounts

end QG.Scalar.Binding.PressureHardReference
