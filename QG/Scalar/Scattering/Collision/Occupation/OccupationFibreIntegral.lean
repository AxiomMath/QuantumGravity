import QG.Scalar.Scattering.PhaseSpace.ThreeBodySpectral
import QG.Scalar.Scattering.PhaseSpace.Timelike

/-! Conditional momentum integrals at every occupation with at least two legs. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

local instance occupationPhaseTwoFiniteMeasure : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

/-- The canonical positive null-leg measure in spatial momentum coordinates. -/
def occupationLegMeasure : Measure Space3 :=
  volume.withDensity (fun k => ENNReal.ofReal (legMeasure k))

instance : SFinite occupationLegMeasure := by unfold occupationLegMeasure; infer_instance

theorem measurable_occupationLegWeight :
    Measurable (fun k : Space3 => ENNReal.ofReal (legMeasure k)) := by
  unfold legMeasure
  fun_prop

theorem shell_snoc_volume_preserving (m : ℕ) :
    MeasurePreserving (fun z : Shell m × Space3 => Fin.snoc z.1 z.2)
      ((volume : Measure (Shell m)).prod (volume : Measure Space3))
      (volume : Measure (Shell (m+1))) := by
  let e := MeasurableEquiv.funUnique (Fin 1) Space3
  have he := (volume_preserving_funUnique (Fin 1) Space3).symm e
  have h := (fin_append_volume_preserving (V := Space3) m 1).comp
    ((MeasurePreserving.id (volume : Measure (Shell m))).prod he)
  convert h using 1
  funext z
  rw [Function.comp_apply, Prod.map_apply, Fin.append_right_eq_snoc]
  rfl

theorem measurable_shell_snoc (m : ℕ) :
    Measurable (fun z : Shell m × Space3 => (Fin.snoc z.1 z.2 : Shell (m+1))) :=
  (shell_snoc_volume_preserving m).measurable

@[simp] theorem total_shell_snoc {m : ℕ} (p : Shell m) (k : Space3) :
    total (Fin.snoc p k) = total p + nullVec k := by
  simp only [total, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

@[simp] theorem onShell_shell_snoc {m : ℕ} (p : Shell m) (k : Space3) :
    onShell (Fin.snoc p k) = onShell p * legMeasure k := by
  simp only [onShell, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

/-- The two-body base is the boosted rest sphere. Each additional leg removes
its null momentum from the total for the preceding conditional integral. -/
def occupationFibreIntegral : (n : ℕ) → Four → (Shell (2+n) → ℝ≥0∞) → ℝ≥0∞
  | 0, P, F =>
    if P ∈ futureCone then ∫⁻ u : Angle, F (boostedRestPair P u) ∂phaseTwo else 0
  | n+1, P, F =>
    ∫⁻ k : Space3, occupationFibreIntegral n (P - nullVec k)
      (fun p => F (Fin.snoc p k)) ∂occupationLegMeasure

theorem occupationFibreIntegral_zero (n : ℕ) (P : Four) :
    occupationFibreIntegral n P (fun _ => 0) = 0 := by
  induction n generalizing P with
  | zero => simp [occupationFibreIntegral]
  | succ n ih => simp [occupationFibreIntegral, ih]

theorem occupationFibreIntegral_const_mul (n : ℕ) (P : Four) (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (F : Shell (2+n) → ℝ≥0∞) :
    occupationFibreIntegral n P (fun p => C * F p) = C * occupationFibreIntegral n P F := by
  induction n generalizing P with
  | zero =>
    by_cases hP : P ∈ futureCone
    · simp only [occupationFibreIntegral, hP, ite_true]
      exact lintegral_const_mul' C _ hC
    · simp [occupationFibreIntegral, hP]
  | succ n ih =>
    simp only [occupationFibreIntegral, ih]
    exact lintegral_const_mul' C _ hC

/-- Simultaneous measurability in the total and in an external parameter of the integrand. -/
theorem measurable_occupationFibreIntegral_param {X : Type*} [MeasurableSpace X]
    (n : ℕ) {Q : X → Four} (hQ : Measurable Q) {F : X × Shell (2+n) → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun x => occupationFibreIntegral n (Q x) (fun p => F (x, p))) := by
  induction n generalizing X with
  | zero =>
    have hQAngle : Measurable (fun z : X × Angle => (Q z.1, z.2)) :=
      (hQ.comp measurable_fst).prodMk measurable_snd
    have hpair := measurable_boostedRestPair.comp hQAngle
    have hfun : Measurable (fun z : X × Angle => F (z.1, boostedRestPair (Q z.1) z.2)) :=
      hF.comp (measurable_fst.prodMk hpair)
    simp only [occupationFibreIntegral]
    exact hfun.lintegral_prod_right'.indicator (hQ isOpen_futureCone.measurableSet)
  | succ n ih =>
    have hsub : Measurable (fun z : X × Space3 => Q z.1 - nullVec z.2) := by
      apply (hQ.comp measurable_fst).sub
      unfold nullVec
      fun_prop
    have hsnoc : Measurable (fun z : (X × Space3) × Shell (2+n) => (Fin.snoc z.2 z.1.2 : Shell (2+n+1))) :=
      (measurable_shell_snoc (2+n)).comp (measurable_snd.prodMk measurable_fst.snd)
    have htest : Measurable (fun z : (X × Space3) × Shell (2+n) => F (z.1.1, Fin.snoc z.2 z.1.2)) :=
      hF.comp (measurable_fst.fst.prodMk hsnoc)
    exact (ih hsub htest).lintegral_prod_right'

theorem measurable_occupationFibreIntegral (n : ℕ) {F : Shell (2+n) → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun P => occupationFibreIntegral n P F) :=
  measurable_occupationFibreIntegral_param n measurable_id (hF.comp measurable_snd)

private theorem futureCone_add_null {P : Four} (hP : P ∈ futureCone) (k : Space3) :
    P + nullVec k ∈ futureCone := by
  change ‖P.2 + k‖ < P.1 + ‖k‖
  exact (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le hP le_rfl)

/-- The fixed-total conditional integral vanishes outside the future timelike cone. -/
theorem occupationFibreIntegral_eq_zero_outside (n : ℕ) {P : Four} (hP : P ∉ futureCone)
    (F : Shell (2+n) → ℝ≥0∞) :
    occupationFibreIntegral n P F = 0 := by
  induction n generalizing P with
  | zero => simp [occupationFibreIntegral, hP]
  | succ n ih =>
    have hsub (k : Space3) : P - nullVec k ∉ futureCone := fun hk =>
      hP (by simpa only [sub_add_cancel] using futureCone_add_null hk k)
    simp [occupationFibreIntegral, fun k => ih (hsub k)]

/-- The conditional integral only sees configurations with exactly the specified total. -/
theorem occupationFibreIntegral_congr_total (n : ℕ) (P : Four) {F G : Shell (2+n) → ℝ≥0∞}
    (h : ∀ p, total p = P → F p = G p) :
    occupationFibreIntegral n P F = occupationFibreIntegral n P G := by
  induction n generalizing P with
  | zero =>
    by_cases hP : P ∈ futureCone
    · simp only [occupationFibreIntegral, hP, ite_true]
      exact lintegral_congr fun θ => h _ (total_boostedRestPair P hP θ)
    · simp [occupationFibreIntegral, hP]
  | succ n ih =>
    simp only [occupationFibreIntegral]
    apply lintegral_congr
    intro k
    refine ih _ fun p hp => h _ ?_
    rw [total_shell_snoc, hp, sub_add_cancel]

theorem occupationFibreIntegral_eq_zero_of_eq_zero_on_total (n : ℕ) (P : Four)
    {F : Shell (2+n) → ℝ≥0∞} (h : ∀ p, total p = P → F p = 0) :
    occupationFibreIntegral n P F = 0 :=
  (occupationFibreIntegral_congr_total n P (G := 0) h).trans (occupationFibreIntegral_zero n P)

end QG.Scalar.Scattering
