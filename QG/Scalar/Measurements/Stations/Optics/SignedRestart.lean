import QG.Scalar.Geometry.Spacetime.Restart
import QG.Scalar.Geometry.Dirichlet.Descent
import QG.Scalar.Measurements.Survey.Apparatus.PilotRimRegularSlab
import QG.Scalar.Measurements.NullFaces.Operators.FaceGreenTranslation
import QG.Scalar.Measurements.Stations.Optics.PrescribedSeed

/-! A signed neighbourhood of the equator in the interior of a single
regular wait. Both endpoints lie inside the original development. -/

noncomputable section

open Filter MeasureTheory Set Metric QG.ScalarModel QG.ScalarModel.Null
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Geometry QG.Scalar.Laboratory QG.Scalar.Laboratory.PilotGrazingNewtonMargin

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x} {τ b : ℝ}
  {z : Label} {χ : Test} {hχ : Completion χ}

/-- Start the second regular wait at the negative endpoint with no extra kick. -/
def stripHistory (z : Label) (τ : ℝ) : History := [(z,-τ),(0,2*τ)]

theorem stripHistory_interior (z : Label) (hτ : 0 < τ) :
    ScalarModel.interior (stripHistory z τ) 1 = Ioo 0 (2*τ) := by
  change uIoo (0 : ℝ) (2*τ) = _
  exact uIoo_of_le (by positivity)

private theorem stripHistory_starts (e : Canonical.Background x) (z : Label) (τ : ℝ) :
    Canonical.restart e (stripHistory z τ) 0 = energyData c z ∧
    Canonical.restart e (stripHistory z τ) 1 = e.flow (energyData c z) (-τ) := by
  simp [stripHistory,Canonical.restart,Canonical.follow]

/-- This long singleton tests both the size and the time after restart.
Its duration can be fixed before the strength parameter is selected. -/
private def testDuration (e : Canonical.Background x) (τ : ℝ) :=
  max (2*τ) (e.time/e.small) * e.bound

private theorem stripHistory_regular (hτ : 0 < τ)
    (h : Canonical.Regular e [(z,testDuration e τ)]) :
    Canonical.Regular e (stripHistory z τ) := by
  let T := testDuration e τ
  let y := energyData c z
  have hB := e.positive.2.2.2.1
  have h₂ : 2*τ*e.bound ≤ T := mul_le_mul_of_nonneg_right (le_max_left ..) (by linarith)
  have hT : 0 < T := lt_of_lt_of_le (mul_pos (by positivity) (by linarith)) h₂
  obtain ⟨hy,δ,hδ,hsize,hsmall,hwait⟩ := h ⟨0,by simp⟩
  change |T| * δ + 0 ≤ e.time at hwait
  rw [add_zero,abs_of_pos hT] at hwait
  rw [add_zero] at hsmall
  have hy₀ : Canonical.restart e [(z,T)] 0 = y := by
    simp [y,Canonical.restart,Canonical.follow]
  rw [hy₀] at hy hsize
  let ε := e.bound * δ
  have hε : 0 < ε := mul_pos (by linarith) hδ
  have hεsmall : ε ≤ e.small := by
    have h₁ : e.time/e.small*e.bound ≤ T :=
      mul_le_mul_of_nonneg_right (le_max_right ..) (by linarith)
    have hprod : e.time/e.small*ε ≤ e.time := by
      rw [show ε = e.bound*δ from rfl, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right h₁ hδ.le).trans hwait
    rw [div_mul_eq_mul_div,div_le_iff₀ e.positive.2.1] at hprod
    exact le_of_mul_le_mul_left hprod e.positive.2.2.1
  have hlong : 2*τ*ε ≤ e.time := by
    rw [show ε = e.bound*δ from rfl, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right h₂ hδ.le).trans hwait
  have hfirst : |-τ| * δ ≤ e.time := by
    rw [abs_neg,abs_of_pos hτ]
    exact (mul_le_mul_of_nonneg_right (show τ ≤ T by nlinarith) hδ.le).trans hwait
  have hdate := (le_div_iff₀ hδ).mpr hfirst
  have hsol := e.evolution y δ hy hsize ⟨hδ,hsmall⟩
  intro i
  obtain ⟨h₀,h₁⟩ := stripHistory_starts e z τ
  rcases i with ⟨i,hi⟩
  change i < 2 at hi
  interval_cases i
  · exact ⟨h₀.symm ▸ hy,δ,hδ,h₀.symm ▸ hsize,by simpa using hsmall,by simpa [stripHistory] using hfirst⟩
  · have hs := (hsol.1.2 (-τ) (abs_le.mp hdate)).2.1
    have hn := (hsol.2.2 (-τ) hdate).1
    refine ⟨h₁.symm ▸ hs,ε,hε,h₁.symm ▸ hn,by simpa using hεsmall,?_⟩
    change |2*τ| * ε + 0 ≤ e.time
    rwa [add_zero,abs_of_pos (by positivity : 0 < 2*τ)]

/-- A whole neighbourhood of the vacuum, with strict room for all
label derivatives as well as the two signed waits. -/
theorem eventually_stripHistory (e : Canonical.Background x) (χ : Test) (a : ℝ) (hτ : 0 < τ) :
    ∃ δ ∈ Ioc 0 e.small, τ ≤ e.time / δ ∧
      ∀ᶠ θ : Param in 𝓝 (0,a), let y := QG.Scalar.Laboratory.PilotGrazingAmbient.seedLabel c χ θ
        Canonical.Regular e (stripHistory y τ) ∧ xNorm 6 (energyData c y) < δ := by
  let δ := min e.small (e.time/τ)
  have hδ : 0 < δ := lt_min e.positive.2.1 (div_pos e.positive.2.2.1 hτ)
  have ht : τ ≤ e.time/δ := by
    rw [le_div_iff₀ hδ,mul_comm]
    exact (le_div_iff₀ hτ).mp (min_le_right ..)
  refine ⟨δ,⟨hδ,min_le_left ..⟩,ht,?_⟩
  have hT : 0 < testDuration e τ :=
    mul_pos (lt_max_of_lt_left (by positivity)) (zero_lt_one.trans_le e.positive.2.2.2.1)
  let T := e.time / (δ/2)
  have hT' : 0 < T := div_pos e.positive.2.2.1 (half_pos hδ)
  filter_upwards [rimSeed_eventually_regularSlab e χ a hT,
    rimSeed_eventually_regularSlab e χ a hT'] with θ hw hw'
  refine ⟨stripHistory_regular hτ (hw _ ⟨by linarith,le_rfl⟩),?_⟩
  obtain ⟨_,d,_,hn,_,h⟩ := hw' T ⟨by linarith,le_rfl⟩ ⟨0,by simp⟩
  change |T| * d + 0 ≤ e.time at h
  rw [add_zero,abs_of_pos hT'] at h
  have hd : d ≤ δ/2 :=
    le_of_mul_le_mul_left (h.trans_eq (div_mul_cancel₀ _ (half_pos hδ).ne').symm) hT'
  simpa [Canonical.restart,Canonical.follow] using hn.trans_lt (hd.trans_lt (half_lt_self hδ))

/-- The signed second wait reproduces both spacetime fields at every
translated point, in the original Cartesian coordinates. -/
theorem stripHistory_fields (D : Canonical.Null.Diamond e b z) (hτ : 0 < τ)
    (hd : Canonical.Regular e (stripHistory z τ)) :
    let d := stripHistory z τ
    let U := Prod.fst ⁻¹' ScalarModel.interior d 1
    EqOn (Canonical.waitMetric e d 1) (D.g ∘ faceTimeTranslate (-τ)) U ∧
    EqOn (Canonical.waitScalar e d 1) (D.field ∘ faceTimeTranslate (-τ)) U := by
  intro d U
  obtain ⟨hy,δ,hδ,hyδ,ha⟩ := validWaitBounds e hd le_rfl (show 0 < d.length by simp [d,stripHistory])
  obtain ⟨hz,ε,hε,hzε,hs⟩ := validWaitBounds e hd le_rfl (show 1 < d.length by simp [d,stripHistory])
  obtain ⟨h₀,h₁⟩ := stripHistory_starts e z τ
  rw [h₀] at hy hyδ
  rw [h₁] at hz hzε
  change |-τ| ≤ e.time/δ at ha
  change |2*τ| ≤ e.time/ε at hs
  have hstart : Canonical.restart e [(z,0)] 0 = energyData c z := by
    simp [Canonical.restart,Canonical.follow]
  have h (p : Four) (hp : p ∈ U) :
      Canonical.waitMetric e d 1 p = D.g (faceTimeTranslate (-τ) p) ∧
      Canonical.waitScalar e d 1 p = D.field (faceTimeTranslate (-τ) p) := by
    have ht : p.1 ∈ Ioo 0 (2*τ) := stripHistory_interior z hτ ▸ (show p.1 ∈ ScalarModel.interior d 1 from hp)
    have hdate : |p.1| ≤ e.time/ε :=
      (by rw [abs_of_pos ht.1,abs_of_pos (by positivity : 0 < 2*τ)]; exact ht.2.le :
        |p.1| ≤ |2*τ|).trans hs
    have hb : |-τ + p.1| ≤ e.time/δ := by
      rw [abs_neg,abs_of_pos hτ] at ha
      exact abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have heq := signedRestart e hy hδ hyδ ha Filter.EventuallyEq.rfl hε hzε hdate hb
    obtain ⟨hb₀,hsm₀,_⟩ := (e.evolution _ _ hy hyδ hδ).1.2 _ (abs_le.mp hb)
    obtain ⟨hb₁,hsm₁,_⟩ := (e.evolution _ _ hz hzε hε).1.2 _ (abs_le.mp hdate)
    have hl := e.liftDescends _ _ hb₁ hb₀ hsm₁ hsm₀ heq
    simp only [d,Canonical.Null.Diamond.g,Canonical.Null.Diamond.field,
      Canonical.waitMetric,Canonical.waitScalar,metricPath,scalarPath,Canonical.segment,
      h₁,hstart,faceTimeTranslate_fst,faceTimeTranslate_snd,add_comm p.1 (-τ),
      hl,liftMetric_congr c heq,(Canonical.RegularSlices.fields_congr heq).1,and_self]
  exact ⟨fun p hp => (h p hp).1,fun p hp => (h p hp).2⟩

end QG.Scalar.Measurements.Stations
