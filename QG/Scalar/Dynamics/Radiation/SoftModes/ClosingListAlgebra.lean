import QG.Scalar.Fields.Returns.Laws.ReturnWaveDensity
import QG.Scalar.Fields.Returns.Laws.RareFilters

/-! The signed-date algebra of peeling a two-kick pulse from a freely closed list. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson QG.Scalar.Fields

/-- After a closing pulse, subtract its compensating kick from the next label. -/
def closingRest (c : Constants) (T : ℝ) (z : Label)
    (hz : Annular (amplitude c.hbar z)) (u : Label) (t : ℝ) (tail : History) : History :=
  (u - cancelPulse c T z hz, t) :: tail

theorem closingRest_duration (c : Constants) (T : ℝ) (z : Label)
    (hz : Annular (amplitude c.hbar z)) (u : Label) (t : ℝ) (tail : History) :
    duration (closingRest c T z hz u t tail) = t + duration tail := rfl

private theorem freeFlight_add_amp (t : ℝ) (f g : Amp) :
    freeFlight t (f + g) = freeFlight t f + freeFlight t g := by
  funext k i
  simp only [freeFlight, Pi.add_apply, mul_add]

theorem closingRest_closing {c : Constants} {T t : ℝ} {z u : Label} {tail : History}
    (hz : Annular (amplitude c.hbar z)) (hd : closing c ((z, T) :: (u, t) :: tail)) :
    closing c (closingRest c T z hz u t tail) := by
  constructor
  · intro a ha
    change a ∈ (u - cancelPulse c T z hz, t) :: tail at ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact closingPulse_sub_annular (hd.1 (u, t) (by simp))
        ((closingPulse_closing c T z hz).1 (cancelPulse c T z hz, 0) (by simp [closingPulse]))
    · exact hd.1 a (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha))
  · have h := hd.2
    simp only [dated, List.map_cons, List.sum_cons, duration, freeFlight_add_time] at h
    simp only [closingRest, dated, List.map_cons, List.sum_cons, amplitude_sub_label,
      cancelPulse_amplitude, sub_neg_eq_add, freeFlight_add_amp, freeFlight_add_time,
      duration, add_assoc]
    rw [add_left_comm]
    exact h

theorem closingRest_scalar {c : Constants} {T t : ℝ} {z u : Label} {tail : History}
    (hz : Annular (amplitude c.hbar z)) (hd : scalarList c ((z, T) :: (u, t) :: tail)) :
    scalarList c (closingRest c T z hz u t tail) := by
  intro a ha
  change a ∈ (u - cancelPulse c T z hz, t) :: tail at ha
  rcases List.mem_cons.mp ha with rfl | ha
  · have hu := hd (u, t) (by simp)
    have hc := (closingPulse_scalarList c T z hz (hd (z, T) (by simp)))
      (cancelPulse c T z hz, 0) (by simp [closingPulse])
    rw [amplitude_sub_label]
    filter_upwards [hu, hc] with k hu hc i j
    simp only [Pi.sub_apply, hu i j, hc i j, sub_zero]
  · exact hd a (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha))

theorem closingRest_forward {c : Constants} {T t : ℝ} {z u : Label} {tail : History}
    (hz : Annular (amplitude c.hbar z)) (hd : Forward ((z, T) :: (u, t) :: tail)) :
    Forward (closingRest c T z hz u t tail) := by
  intro a ha
  change a ∈ (u - cancelPulse c T z hz, t) :: tail at ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact hd (u, t) (by simp)
  · exact hd a (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha))

/-- A freely closed terminal kick has zero amplitude everywhere, including at zero momentum. -/
theorem closing_singleton_amplitude_zero {c : Constants} {z : Label} {t : ℝ}
    (hd : closing c [(z, t)]) : amplitude c.hbar z = 0 := by
  have hz := hd.1 (z, t) (by simp)
  apply Measure.eq_of_ae_eq (μ := volume) _ (continuous_pi fun i => (hz.2.1 i 0).continuous) continuous_zero
  have h : freeFlight t (amplitude c.hbar z) =ᵐ[volume] 0 := by
    simpa only [dated, duration, List.map_nil, List.sum_nil, add_zero, List.map_cons,
      List.sum_cons] using hd.2
  filter_upwards [h] with k hk
  funext i
  have he := congrFun hk i
  change Complex.exp (-Complex.I * ((t * ‖k‖ : ℝ) : ℂ)) *
    amplitude c.hbar z k i = 0 at he
  exact (mul_eq_zero.mp he).resolve_left (Complex.exp_ne_zero _)

private theorem cis_add_date (s t A : ℝ) :
    cis (-(s + t) * A) = cis (-t * A) * cis (-s * A) := by
  unfold cis
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

private def signedLabel (c : Constants) (l : Space3) (neg : Bool) (z : Label) : ℂ :=
  if neg then conj (amplitude c.hbar z (-l) sc) else amplitude c.hbar z l sc

private theorem signedLabel_sub (c : Constants) (l : Space3) (neg : Bool) (z u : Label) :
    signedLabel c l neg (z - u) = signedLabel c l neg z - signedLabel c l neg u := by
  cases neg <;> simp [signedLabel, amplitude_sub_label]

private theorem openLeg_eq (c : Constants) (d : History) (l : Space3) (A : ℝ) (neg : Bool) :
    openLeg c d l A neg =
      ((dated d).map fun a => cis (-a.2 * A) * signedLabel c l neg a.1).sum := rfl

/-- Both signed open legs add pointwise with the actual suffix date. -/
theorem closingList_openLeg (c : Constants) (T : ℝ) (z : Label)
    (hz : Annular (amplitude c.hbar z)) (u : Label) (t : ℝ) (tail : History)
    (l : Space3) (A : ℝ) (neg : Bool) :
    let rest := closingRest c T z hz u t tail
    openLeg c ((z, T) :: (u, t) :: tail) l A neg =
      cis (-duration rest * A) * openLeg c (closingPulse c T z hz) l A neg +
        openLeg c rest l A neg := by
  change openLeg c ((z, T) :: (u, t) :: tail) l A neg = _
  simp only [openLeg_eq, dated, closingPulse_dated, closingRest,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [show duration ((u, t) :: tail) = t + duration tail from rfl,
    show duration ((u - cancelPulse c T z hz, t) :: tail) = t + duration tail from rfl,
    cis_add_date, signedLabel_sub, neg_zero, zero_mul, show cis 0 = 1 by simp [cis], one_mul]
  ring

theorem closingList_rarePair (c : Constants) (T : ℝ) (z : Label)
    (hz : Annular (amplitude c.hbar z)) (u : Label) (t : ℝ) (tail : History)
    (k : Space3 × Space3) (i j : Axis) :
    let rest := closingRest c T z hz u t tail
    rarePair c ((z, T) :: (u, t) :: tail) k i j =
      cis (-duration rest * (‖k.1‖ + ‖k.2‖)) * rarePair c (closingPulse c T z hz) k i j +
        rarePair c rest k i j := by
  dsimp only [rarePair]
  rw [closingList_openLeg c T z hz u t tail _ _ false,
    closingList_openLeg c T z hz u t tail _ _ true]
  simp only [div_eq_mul_inv]
  ring

theorem closingList_filteredRarePair (c : Constants) (T : ℝ) (z : Label)
    (hz : Annular (amplitude c.hbar z)) (u : Label) (t : ℝ) (tail : History)
    (A G : Space3 × Space3 → ℝ) (k : Space3 × Space3) (i j : Axis) :
    let rest := closingRest c T z hz u t tail
    filteredRarePair c ((z, T) :: (u, t) :: tail) A G k i j =
      cis (-duration rest * (‖k.1‖ + ‖k.2‖)) *
        filteredRarePair c (closingPulse c T z hz) A G k i j +
        filteredRarePair c rest A G k i j := by
  dsimp only [filteredRarePair]
  rw [closingList_openLeg c T z hz u t tail _ _ false,
    closingList_openLeg c T z hz u t tail _ _ true]
  simp only [div_eq_mul_inv]
  ring

theorem closingList_nil_openLeg (c : Constants) (l : Space3) (A : ℝ) (neg : Bool) :
    openLeg c [] l A neg = 0 := rfl

theorem closingList_singleton_openLeg {c : Constants} {z : Label} {t : ℝ}
    (hd : closing c [(z, t)]) (l : Space3) (A : ℝ) (neg : Bool) :
    openLeg c [(z, t)] l A neg = 0 := by
  simp [openLeg, dated, duration, closing_singleton_amplitude_zero hd]

end QG.Scalar.Dynamics.Radiation
