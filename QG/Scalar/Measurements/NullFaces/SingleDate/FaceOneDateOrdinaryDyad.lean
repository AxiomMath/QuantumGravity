import QG.Scalar.Measurements.NullFaces.Operators.FaceTaggedCovariance
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDatePassiveSupport

/-! The original ordinary-shell price and exceptional cuts for the one-date
good and bad dyads. The bounded first intervals use the same guard. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Boson QG.Recognition QG.Witness

structure OneDateOrdinaryGuard where
  κ : ℝ
  κ_pos : 0 < κ
  bounded : ℝ
  bounded_pos : 0 < bounded
  quiet : ℝ
  quiet_nonneg : 0 ≤ quiet

namespace OneDateOrdinaryGuard

variable (G : OneDateOrdinaryGuard)

def size {n : ℕ} (k : Shell n) : ℝ := ∑ i, ‖k i‖

def scale (d : ℝ) : ℝ := G.κ ^ (8/5 : ℝ) * d ^ (3/5 : ℝ)

def exceptional (d x : ℝ) : ℝ := if d < x then 1 else 0

theorem exceptional_measurable {X : Type} [MeasurableSpace X] {d x : X → ℝ}
    (hd : Measurable d) (hx : Measurable x) : Measurable (fun k => exceptional (d k) (x k)) :=
  measurable_const.indicator (measurableSet_lt hd hx)

theorem exceptional_nonneg (d x : ℝ) : 0 ≤ exceptional d x := by
  by_cases h : d < x <;> simp [exceptional, h]

theorem exceptional_le (d d' x x' : ℝ) (h : d' ≤ d) (hx : x ≤ x') :
    exceptional d x ≤ exceptional d' x' := by
  by_cases hd : d < x
  · simp [exceptional, hd, h.trans_lt (hd.trans_le hx)]
  · rw [exceptional, ite_eq_right hd]
    exact exceptional_nonneg _ _

private theorem measurable_size (n : ℕ) : Measurable (size : Shell n → ℝ) :=
  Finset.measurable_sum _ fun i _ => continuous_norm.measurable.comp (measurable_pi_apply i)

private theorem measurable_scale : Measurable G.scale := by
  unfold scale
  fun_prop

private theorem measurable_quiet (n : ℕ) :
    Measurable (fun k : Shell n => G.quiet * G.scale (size k) ^ (-1/4 : ℝ)) := by
  have hm : Measurable (fun k : Shell n => G.scale (size k)) :=
    G.measurable_scale.comp (measurable_size n)
  fun_prop

def count {n : ℕ} (k : Shell n) : ℝ :=
  ∑ i, exceptional (G.quiet * G.scale (size k) ^ (-1/4 : ℝ)) ‖k i‖

/-- The two coordinates used by the book's ordinary multiplication test. -/
def observable : ShellObservable (ℝ × ℝ) where
  value _ k := (size k, G.count k)
  measurable n := by
    refine (measurable_size n).prodMk ?_
    apply Finset.measurable_sum
    intro i _
    exact exceptional_measurable (G.measurable_quiet n)
      (continuous_norm.measurable.comp (measurable_pi_apply i))
  perm n σ k := by
    have hd : size (k ∘ σ) = size k := Equiv.sum_comp σ fun i => ‖k i‖
    refine Prod.ext hd ?_
    change G.count (k ∘ σ) = G.count k
    unfold count
    rw [hd]
    exact Equiv.sum_comp σ fun i => exceptional (G.quiet * G.scale (size k) ^ (-1/4 : ℝ)) ‖k i‖

def good : Set (ℝ × ℝ) :=
  G.scale ∘ Prod.fst ⁻¹' Iic G.bounded ∪ Prod.snd ⁻¹' Iic 32

private theorem measurable_good : MeasurableSet G.good :=
  ((G.measurable_scale.comp measurable_fst) measurableSet_Iic).union
    (measurable_snd measurableSet_Iic)

def band (first : Bool) (cap t : ℝ) : Set ℝ :=
  if first then Iio cap else Ico t (2*t)

theorem measurable_band (first : Bool) (cap t : ℝ) : MeasurableSet (band first cap t) := by
  cases first <;> simp [band, measurableSet_Ico, measurableSet_Iio]

/-- Ordinary size indexes bad dyads and the nonlinear scale indexes good
dyads. A bounded first interval is aggregated at label one. -/
def event (good first : Bool) (cap t : ℝ) : Set (ℝ × ℝ) :=
  if good then G.good ∩ (G.scale ∘ Prod.fst) ⁻¹' band first cap t
  else G.goodᶜ ∩ Prod.fst ⁻¹' band first cap t

theorem measurable_event (good first : Bool) (cap t : ℝ) :
    MeasurableSet (G.event good first cap t) := by
  have hm := measurable_band first cap t
  cases good
  · exact G.measurable_good.compl.inter (measurable_fst hm)
  · exact G.measurable_good.inter ((G.measurable_scale.comp measurable_fst) hm)

def dyad {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
    (good first : Bool) (cap t : ℝ) : Op H :=
  (G.observable.spectral (faceFockSectors F)).P (G.event good first cap t)

theorem dyad_projection {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
    (good first : Bool) (cap t : ℝ) :
    IsStarProjection (G.dyad F good first cap t) := by
  let A := G.observable.spectral (faceFockSectors F)
  let s := G.event good first cap t
  have hs := G.measurable_event good first cap t
  refine ⟨?_, A.symm s hs⟩
  exact (A.inter s s hs hs).symm.trans (congrArg A.P (inter_self s))

private theorem size_nonneg {n : ℕ} (k : Shell n) : 0 ≤ size k :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

private theorem leg_le_size {n : ℕ} (k : Shell n) (i : Fin n) : ‖k i‖ ≤ size k :=
  Finset.single_le_sum (fun j _ => norm_nonneg (k j)) (Finset.mem_univ i)

private theorem scale_nonneg {d : ℝ} (hd : 0 ≤ d) : 0 ≤ G.scale d :=
  mul_nonneg (Real.rpow_nonneg G.κ_pos.le _) (Real.rpow_nonneg hd _)

private theorem pow_scale {d : ℝ} (hd : 0 ≤ d) :
    G.scale d ^ (5/3 : ℝ) = G.κ ^ (8/3 : ℝ) * d := by
  unfold scale
  rw [Real.mul_rpow (Real.rpow_nonneg G.κ_pos.le _) (Real.rpow_nonneg hd _),
    ← Real.rpow_mul G.κ_pos.le, ← Real.rpow_mul hd]
  norm_num

private theorem size_le_of_scale_le {d m w : ℝ} (hd : 0 ≤ d) (h : G.scale d ≤ m)
    (hw : m ^ (5/3 : ℝ) ≤ G.κ ^ (8/3 : ℝ) * w) : d ≤ w := by
  have h' := (Real.rpow_le_rpow (G.scale_nonneg hd) h (by norm_num : (0 : ℝ) ≤ 5/3)).trans hw
  rwa [G.pow_scale hd, mul_le_mul_iff_of_pos_left (Real.rpow_pos_of_pos G.κ_pos _)] at h'

private theorem band_le {first : Bool} {cap t x : ℝ} (hcap : 2 ≤ cap) (ht : 1 ≤ t)
    (hx : x ∈ band first cap t) : x ≤ cap * t := by
  cases first
  · exact (show x < 2*t from hx.2).le.trans (mul_le_mul_of_nonneg_right hcap (by linarith))
  · exact (show x < cap from hx).le.trans (le_mul_of_one_le_right (by linarith) ht)

/-- Cube prices use the same frequency units, divided by the fixed
positive constant used to put shell floors at (2^j). -/
def inputPrice (B cF : ℝ) (k : Space3) : ℝ := (B / cF) * ‖k‖

theorem measurable_inputPrice (B cF : ℝ) : Measurable (inputPrice B cF) := by
  unfold inputPrice
  fun_prop

theorem inputPrice_nonneg {B cF : ℝ} (hB : 0 ≤ B) (hF : 0 ≤ cF) (k : Space3) :
    0 ≤ inputPrice B cF k :=
  mul_nonneg (div_nonneg hB hF) (norm_nonneg k)

def inputException (B cF cD t : ℝ) (k : Space3) : ℝ :=
  exceptional (oneDatePassiveCheapCutoff cD B t) (inputPrice B cF k)

theorem measurable_inputException (B cF cD t : ℝ) : Measurable (inputException B cF cD t) :=
  exceptional_measurable measurable_const (measurable_inputPrice B cF)

theorem inputException_nonneg (B cF cD t : ℝ) (k : Space3) : 0 ≤ inputException B cF cD t k :=
  exceptional_nonneg _ _

theorem price_ceiling_shell {B cF cU cap t : ℝ} (good first : Bool)
    (hB : 0 < B) (hF : 0 < cF) (hcap : 2 ≤ cap) (ht : 1 ≤ t)
    (hUg : cap ^ (5/3 : ℝ) ≤ G.κ ^ (8/3 : ℝ) * (cF*cU))
    (hUb : cap ≤ cF*cU) (n : ℕ) (k : Shell n)
    (hk : G.observable.value n k ∈ G.event good first cap t) :
    (∑ i, inputPrice B cF (k i)) ≤ oneDatePassiveCeiling cU B t good := by
  have ht0 : 0 ≤ t := by linarith
  have hc0 : 0 ≤ cap := by linarith
  simp only [inputPrice, ← Finset.mul_sum]
  change (B/cF) * size k ≤ _
  cases good
  · have h : size k ≤ cap*t := band_le hcap ht hk.2
    have hn : size k ≤ cF*cU*t := h.trans (mul_le_mul_of_nonneg_right hUb ht0)
    simp only [oneDatePassiveCeiling, Bool.false_eq_true, ite_false]
    calc
      _ ≤ (B/cF) * (cF*cU*t) := mul_le_mul_of_nonneg_left hn (div_nonneg hB.le hF.le)
      _ = _ := by field_simp
  · have h : G.scale (size k) ≤ cap*t := band_le hcap ht hk.2
    have hn : size k ≤ cF*cU*t^(5/3 : ℝ) := by
      apply G.size_le_of_scale_le (size_nonneg k) h
      rw [Real.mul_rpow hc0 ht0]
      exact (mul_le_mul_of_nonneg_right hUg (Real.rpow_nonneg ht0 _)).trans_eq (by ring)
    simp only [oneDatePassiveCeiling, ite_true]
    calc
      _ ≤ (B/cF) * (cF*cU*t^(5/3 : ℝ)) := mul_le_mul_of_nonneg_left hn (div_nonneg hB.le hF.le)
      _ = _ := by field_simp

private theorem threshold_scaled {B cF cD t x : ℝ} (hB : 0 < B) (hF : 0 < cF) :
    oneDatePassiveCheapCutoff cD B t < (B/cF) * x ↔ cF*cD*t^(-1/4 : ℝ) < x := by
  have he : oneDatePassiveCheapCutoff cD B t = (B/cF) * (cF*cD*t^(-1/4 : ℝ)) := by
    unfold oneDatePassiveCheapCutoff
    field_simp
  rw [he, mul_lt_mul_iff_of_pos_left (div_pos hB hF)]

/-- The upper-good branch can only use an ordinary good dyad. Above
the bounded guard, its original count dominates the fixed cutoff.
Inside the bounded guard, the fixed cutoff excludes every leg. -/
theorem exception_ceiling_shell {B cF cD cap t : ℝ} (first : Bool)
    (hB : 1 ≤ B) (hF : 0 < cF) (ht : 1 ≤ t) (hfirst : first = true → t = 1)
    (hD : G.quiet ≤ cF*cD)
    (hSmall : G.bounded ^ (5/3 : ℝ) ≤
      G.κ ^ (8/3 : ℝ) * (cF*cD*G.bounded ^ (-1/4 : ℝ)))
    (hUpper : oneDateCrossover B < t) (n : ℕ) (k : Shell n)
    (hk : G.observable.value n k ∈ G.event true first cap t) :
    (∑ i, inputException B cF cD t (k i)) ≤ 32 := by
  have ht0 : 0 < t := by linarith
  have hB0 : 0 < B := by linarith
  have hReg : first = false := by
    by_contra! hf
    have hcross : 1 ≤ oneDateCrossover B := by
      unfold oneDateCrossover
      exact Real.one_le_rpow hB (by norm_num)
    rw [hfirst (Bool.eq_true_of_not_eq_false hf)] at hUpper
    exact (not_lt_of_ge hcross hUpper)
  have hLower : t ≤ G.scale (size k) := by
    have h : G.scale (size k) ∈ band first cap t := hk.2
    rw [hReg, band, ite_eq_right Bool.false_ne_true] at h
    exact h.1
  have hg : G.scale (size k) ≤ G.bounded ∨ G.count k ≤ 32 := hk.1
  have heq (i : Fin n) :
      inputException B cF cD t (k i) = exceptional (cF*cD*t^(-1/4 : ℝ)) ‖k i‖ := by
    unfold inputException exceptional inputPrice
    simp only [threshold_scaled hB0 hF]
  simp_rw [heq]
  rcases hg with hsmall | hcount
  · have hD0 : 0 ≤ cF*cD := G.quiet_nonneg.trans hD
    have hlow : size k ≤ cF*cD*G.bounded ^ (-1/4 : ℝ) :=
      G.size_le_of_scale_le (size_nonneg k) hsmall hSmall
    have hstep : cF*cD*G.bounded ^ (-1/4 : ℝ) ≤ cF*cD*t ^ (-1/4 : ℝ) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos ht0 (hLower.trans hsmall) (by norm_num)) hD0
    have hzero (i : Fin n) : exceptional (cF*cD*t^(-1/4 : ℝ)) ‖k i‖ = 0 :=
      ite_eq_right (not_lt_of_ge ((leg_le_size k i).trans (hlow.trans hstep)))
    simp [hzero]
  · refine (Finset.sum_le_sum fun i _ => exceptional_le _ _ _ _ ?_ le_rfl).trans hcount
    calc
      _ ≤ G.quiet * t ^ (-1/4 : ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos ht0 hLower (by norm_num)) G.quiet_nonneg
      _ ≤ _ := mul_le_mul_of_nonneg_right hD (Real.rpow_nonneg ht0.le _)

theorem price_cut {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
    {B cF cU cap t : ℝ} (good first : Bool)
    (hB : 0 < B) (hF : 0 < cF) (hcap : 2 ≤ cap) (ht : 1 ≤ t)
    (hUg : cap ^ (5/3 : ℝ) ≤ G.κ ^ (8/3 : ℝ) * (cF*cU))
    (hUb : cap ≤ cF*cU) (v : H.E) :
    (faceStepEnergy F (measurable_inputPrice B cF)).P (Iic (oneDatePassiveCeiling cU B t good))
      (G.dyad F good first cap t v) = G.dyad F good first cap t v :=
  oneDateShellCut_step_fixed F G.observable (G.measurable_event good first cap t)
    (measurable_inputPrice B cF) _ (G.price_ceiling_shell good first hB hF hcap ht hUg hUb) v

theorem exception_cut {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
    {B cF cD cap t : ℝ} (first : Bool)
    (hB : 1 ≤ B) (hF : 0 < cF) (ht : 1 ≤ t) (hfirst : first = true → t = 1)
    (hD : G.quiet ≤ cF*cD)
    (hSmall : G.bounded ^ (5/3 : ℝ) ≤
      G.κ ^ (8/3 : ℝ) * (cF*cD*G.bounded ^ (-1/4 : ℝ)))
    (hUpper : oneDateCrossover B < t) (v : H.E) :
    (faceStepEnergy F (measurable_inputException B cF cD t)).P (Iic 32)
      (G.dyad F true first cap t v) = G.dyad F true first cap t v :=
  oneDateShellCut_step_fixed F G.observable (G.measurable_event true first cap t)
    (measurable_inputException B cF cD t) _
    (G.exception_ceiling_shell first hB hF ht hfirst hD hSmall hUpper) v

end OneDateOrdinaryGuard
end QG.Scalar.Laboratory
