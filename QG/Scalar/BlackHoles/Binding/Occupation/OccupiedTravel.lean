import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingPhysicalSupport
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingNeutralFilter

/-! The travelling shell screen on the working Fourier coordinates. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Boson
open QG.Canonical.MovingProduct (Cell)
open QG.Canonical.ReserveFibre (Occupation occupationMeasure)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.OccupiedTravel

open private measurable_enlarged from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingPhysicalSupport
open private measurable_sigmaBranch ae_occupation_iff from QG.Scalar.BlackHoles.Binding.MovingFibres.OccupationRead
open private shellIndicator from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingNeutralFilter

variable {c : Constants} (x : Realized c) (a : Cell) (d : ℝ) (P : Space3)

private def event (c : Constants) (a : Cell) (d : ℝ) (P : Space3) (n : ℕ) : Set (Shell n) :=
  {k | a.enlarged d P n k c}

private theorem measurable_event (n : ℕ) : MeasurableSet (event c a d P n) := by
  let σ : Spins n := fun _ => sc
  have hm : Measurable (fun k : Shell n => (⟨n,k,σ⟩ : Occupation)) :=
    (measurable_sigmaBranch n).comp (measurable_id.prodMk measurable_const)
  exact (measurable_enlarged c a).preimage
    ((measurable_const (a := (d, P))).prodMk hm)

private theorem perm_event (n : ℕ) (π : Equiv.Perm (Fin n)) (k : Shell n) :
    k ∘ π ∈ event c a d P n ↔ k ∈ event c a d P n := by
  have hm : Body.momentum c (k ∘ π) = Body.momentum c k :=
    congrArg (c.length • ·) (Equiv.sum_comp π k)
  have he : Body.energy c (k ∘ π) = Body.energy c k :=
    Equiv.sum_comp π (fun i => frequency c (k i))
  simp only [event, mem_ofPred_eq, Cell.enlarged, hm, he, Function.comp_apply]
  exact and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right'
    (and_congr_right' (and_congr_right' ⟨fun h i => by
      simpa only [π.apply_symm_apply] using h (π.symm i), fun h i => h (π i)⟩)))))

private def spectral : Spectrum x.H :=
  (shellIndicator (event c a d P) (measurable_event a d P) (perm_event a d P)).spectral
    (RowTableSpectrum.sectors x)

/-- The full travelling projection, with the recoil test at the
independent centre momentum before subtracting digits or markers. -/
def cut : Op x.H := (spectral x a d P).P {1}

theorem project : IsStarProjection (cut x a d P) := by
  let S := spectral x a d P
  have h : MeasurableSet ({1} : Set ℝ) := measurableSet_singleton _
  refine ⟨?_, S.symm _ h⟩
  change S.P {1} * S.P {1} = S.P {1}
  rw [← S.inter _ _ h h, inter_self]

/-- The literal wave equality required by the working release. -/
theorem wave (n : ℕ) (v : x.H.E) : ∀ᵐ k ∂volume,
    x.F.wave n (cut x a d P v) k = if a.enlarged d P n k c then x.F.wave n v k else 0 := by
  let O := shellIndicator (event c a d P) (measurable_event a d P) (perm_event a d P)
  filter_upwards [O.spectral_event (RowTableSpectrum.sectors x) {1}
    (measurableSet_singleton _) n v] with k hk
  have h : O.value n k ∈ ({1} : Set ℝ) ↔ a.enlarged d P n k c := by
    by_cases hk : a.enlarged d P n k c <;> simp [O, shellIndicator, event, hk]
  exact hk.trans (if_congr h rfl rfl)

theorem read (v : x.H.E) :
    OccupationRead.read x (cut x a d P v) =ᵐ[occupationMeasure] fun e =>
      if a.enlarged d P e.1 e.2.1 c then OccupationRead.read x v e else 0 := by
  have mask : ∀ᵐ e ∂occupationMeasure, x.F.wave e.1 (cut x a d P v) e.2.1 e.2.2 =
      if a.enlarged d P e.1 e.2.1 c then x.F.wave e.1 v e.2.1 e.2.2 else 0 := by
    apply ae_occupation_iff.mpr
    intro i
    filter_upwards [wave x a d P i.1 v] with k hk
    change x.F.wave i.1 (cut x a d P v) k i.2 = if a.enlarged d P i.1 k c then
      x.F.wave i.1 v k i.2 else 0
    rw [hk]
    split_ifs <;> rfl
  filter_upwards [OccupationRead.read_ae x (cut x a d P v), mask, OccupationRead.read_ae x v]
    with e h₁ h₂ h₃
  rw [h₁, h₂, h₃]

open private measurable_of_dist_right from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceFubini
open private enorm_Lp_sq from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceBundle

/-- The projection field is strongly measurable at fixed input, in the
full hard-energy and centre-momentum variables. -/
theorem stronglyMeasurable (v : x.H.E) :
    StronglyMeasurable (fun z : ℝ × Space3 => cut x a z.1 z.2 v) := by
  let : MeasurableSpace x.H.E := borel _
  let : BorelSpace x.H.E := ⟨rfl⟩
  apply Measurable.stronglyMeasurable
  refine measurable_of_dist_right fun y => ?_
  let T := OccupationRead.read x
  let k (q : (ℝ × Space3) × Occupation) : ℂ :=
    (if a.enlarged q.1.1 q.1.2 q.2.1 q.2.2.1 c then T v q.2 else 0) - T y q.2
  have hk : Measurable k := (Measurable.ite (measurable_enlarged c a)
    ((Lp.stronglyMeasurable (T v)).measurable.comp measurable_snd) measurable_const).sub
      ((Lp.stronglyMeasurable (T y)).measurable.comp measurable_snd)
  let F (z : ℝ × Space3) := ∫⁻ e, ‖k (z, e)‖ₑ ^ (2 : ℕ) ∂occupationMeasure
  have hm : Measurable F := (hk.enorm.pow_const _).lintegral_prod_right'
  have heq : (fun z : ℝ × Space3 => dist (cut x a z.1 z.2 v) y) =
      fun z => Real.sqrt (F z).toReal := by
    funext z
    let u := cut x a z.1 z.2 v
    have h : F z = ‖T u - T y‖ₑ ^ (2 : ℕ) := by
      rw [enorm_Lp_sq]
      apply lintegral_congr_ae
      filter_upwards [read x a z.1 z.2 v, Lp.coeFn_sub (T u) (T y)] with e h₁ h₂
      change T u e = _ at h₁
      rw [h₂, Pi.sub_apply, h₁]
    change dist u y = _
    rw [h, ENNReal.toReal_pow, toReal_enorm, Real.sqrt_sq (norm_nonneg _), ← map_sub,
      T.norm_map, dist_eq_norm]
  rw [heq]
  exact Real.continuous_sqrt.measurable.comp hm.ennreal_toReal

end QG.Scalar.Binding.OccupiedTravel
