import QG.Scalar.Fields.Flight.Grazing.FlightGrazingForced
import QG.Scalar.Fields.Flight.Grazing.FlightGrazingRates
import QG.Scalar.Measurements.Survey.Rim.PilotGrazingSigned

/-! Simultaneous order-zero, reciprocal and differentiated bounds on the
one signed orbit used by the chronological phase calculation. -/

noncomputable section

open Set MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet QG.Scalar.Laboratory.PilotGrazingFlightInsertions
open QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations
open private toAmp_sub_eq from QG.Scalar.Geometry.Flow.TangentAmplitude

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096

private theorem flight_error_cost {A T t e : ℝ} (hA : 0 ≤ A) (he : 0 ≤ e)
    (ht : |t| ≤ T) :
    A * e + Real.sqrt (Fintype.card Component) * (A * e * |t|) ≤
      (A + Real.sqrt (Fintype.card Component) * (A*T))*e := by
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ht (mul_nonneg hA he)) (Real.sqrt_nonneg _))) ?_
  exact le_of_eq (by ring)

/-- The input is the signed energy vector, and the comparison orbit solves
the projected equation with an additive residual. The cap on the derivative
of the background can be chosen after the initial regularity radius. -/
theorem flight_grazing_graph {c : Constants} (F : EinsteinFlow c) :
    ∃ r > (0:ℝ), ∀ {d A δ T M : ℝ}, ∀ (_W : F.TangentWindow d A),
    δ ∈ Ioc 0 d → δ < r → 0 < T → 4*T < F.time/δ → 0 ≤ M →
    ∃ K ≥ (0:ℝ), ∀ {z f : Amp}, SmoothEnergy z → xNorm 6 z ≤ δ →
    (∀ s, |s| ≤ T → xNorm 6 (F.flow z s) ≤ δ) → AmpCore c f →
    ∀ {v b : ℝ → Amp}, (∀ s, |s| < T → AmpCore c (v s)) →
    (∀ s, |s| < T → AmpCore c (b s)) →
    (∀ m, ContinuousOn (coordinates m ∘ b) (Ioo (-T) T)) →
    (∀ s, |s| < T → ∀ m, HasDerivAt (coordinates m ∘ v)
      (coordinates m (vectorField (F.gradient.linearization (F.flow z s) (v s))) +
        coordinates m (b s)) s) →
    ∀ {t : ℝ}, |t| < T/2 → ∀ {a : Amp}, SmoothEnergy a → xNorm 3 a ≤ M →
    ∀ {e E : ℝ}, normAmp (toAmp c (v 0 - f)) ≤ e → normAmp (v 0 - f) ≤ E →
    (∀ s ∈ uIcc 0 t, normAmp (toAmp c (b s)) ≤ e ∧ normAmp (b s) ≤ E) →
    let q := energyFlight F z 0 t f
    let G := gradientRate F (F.flow z t) a
    AmpCore c q ∧ normAmp (toAmp c (v t) - toAmp c q) ≤ K*e ∧
      normAmp (v t - q) ≤ K*E ∧ normAmp (G (v t) - G q) ≤ K*E ∧
      normAmp (vectorField (G q)) ≤ K*xNorm 1 f := by
  obtain ⟨r₁,hr₁,hRates⟩ := flight_grazing_rates F
  obtain ⟨r₂,hr₂,hGraph⟩ := pilotGrazingSigned F
  refine ⟨min r₁ r₂,lt_min hr₁ hr₂,?_⟩
  intro d A δ T M W hδ hr hT hTime hM
  obtain ⟨B,hB,D,hD,hRate⟩ := hRates M hM
  obtain ⟨L,hL,h₁⟩ := hGraph W hδ (half_pos hT) hTime
  let C := A + Real.sqrt (Fintype.card Component) * (A*T)
  have hA := zero_le_one.trans W.bound
  have hC : 0 ≤ C := by unfold C; positivity
  let K := max C (max (B*C) (D*L))
  have hCK : C ≤ K := le_max_left ..
  refine ⟨K,hC.trans hCK,?_⟩
  intro z f hz hb hg hf v b hv hForce hc hd t ht a ha ha₃ e E he hE hRest q G
  have ht' := ht.trans_le (half_le_self hT.le)
  obtain ⟨hq,hAmp⟩ := flight_grazing_forced F W hδ hTime hz hb hg ht' hf hv hForce hc hd
    he (fun s hs => (hRest s hs).1)
  have hEnergy := grazingEnergyFlight_forced_error F W hδ hTime hz hb hg ht' hf.1
    (fun s hs => (hv s hs).1) (fun s hs => (hForce s hs).1) hc hd hE
    (fun s hs => (hRest s hs).2)
  have he₀ := (Real.sqrt_nonneg _).trans he
  have hE₀ := (Real.sqrt_nonneg _).trans hE
  have hDiff : normAmp (v t - q) ≤ C*E :=
    hEnergy.trans (flight_error_cost hA hE₀ ht'.le)
  have hDate : |t| ≤ F.time/δ := by linarith
  have hy := ((W.interval hδ hz hb).solved.2 t (abs_le.mp hDate)).2.1
  have hy₆ := (hg t ht'.le).trans (hr.le.trans (min_le_left _ _))
  have hR := (hRate hy hy₆ ha ha₃ (hv t ht').1 hq.1).1
  have hV := (hRate hy hy₆ ha ha₃ hq.1 hq.1).2
  have hl : xNorm 1 q ≤ L * xNorm 1 f := by
    have hS := h₁ (hr.trans_le (min_le_right ..)) (S := {0,t}) hz hb hg
    have room : ∀ s ∈ ({0,t} : Set ℝ), |s| + T/2 ≤ T := by
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      rintro _ (rfl|rfl)
      · rw [abs_zero]
        linarith
      · linarith
    have dist : ∀ s ∈ ({0,t} : Set ℝ), ∀ s' ∈ ({0,t} : Set ℝ), |s'-s| < T/2 := by
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      rintro _ (rfl|rfl) _ (rfl|rfl) <;>
        simp only [sub_self,abs_zero,zero_sub,abs_neg,sub_zero] <;> linarith
    exact (hS room dist 0 (by simp) t (by simp) _ hf.1).2.2
  refine ⟨hq,?_,hDiff.trans (mul_le_mul_of_nonneg_right hCK hE₀),?_,?_⟩
  · rw [← toAmp_sub_eq]
    exact (hAmp.trans (flight_error_cost hA he₀ ht'.le)).trans (mul_le_mul_of_nonneg_right hCK he₀)
  · refine (hR.trans (mul_le_mul_of_nonneg_left hDiff hB)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) hE₀
  · refine (hV.trans (mul_le_mul_of_nonneg_left hl hD)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) (Real.sqrt_nonneg _)

end QG.Scalar.Fields
