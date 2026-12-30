import QG.Scalar.Scattering.Shifts.LateSpatialFit
import QG.Scalar.Scattering.LateTime.Waves.LateManyRaw

/-! A single spin and a single partition for the cut spatial operator.
The constant is independent of both charts and all physical dates. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 140000
open private lowerClock_rawColumn LowerClockCartesianL2
  from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm

private theorem late_spatial_parameters (c : Constants) (m l n : ℕ)
    (hm : 2 ≤ m) (hl : 2 ≤ l) :
    ∃ C ≥ (0 : ℝ), ∃ (r : ℕ) (e : Space3 × Shell r ≃ᵐ Shell m),
    MeasurePreserving e ((volume : Measure Space3).prod volume) volume ∧
    (∀ v y, ∑ i, e (v,y) i = v) ∧
    ∀ {K : Shell l → Shell m → ℂ} {t E D L A η : ℝ},
      0 ≤ A → 0 ≤ D → 0 ≤ L → 2*E ≤ c.hbar → η ∈ Ioc (0 : ℝ) 1 → 1 ≤ |t| *η^6 →
      L ≤ D*(|t| *η^3) → LateSpatialBound K A →
      ∀ {f : Sector (m+n)}, LateManyProfile c E D L f → ∀ i,
      ∀ {π : SignedPhasePartition (m+n)}, FieldMany π →
        LateManyImage c t (2*E) (C*A*D*η) (C*A*D) (C*A*(D+L))
          (fun q => ∫ y, K q.2 (e (∑ j, q.2 j,y)) *
            (signedPhaseFactor c π t (Fin.append (e (∑ j, q.2 j,y)) q.1) *
              f (Fin.append (e (∑ j, q.2 j,y)) q.1) i)) := by
  cases m with
  | zero => omega
  | succ m =>
    cases l with
    | zero => omega
    | succ l =>
      obtain ⟨C,hC,h⟩ := late_spatial_row c (by omega : 0 < m) (by omega : 0 < l) n
      exact ⟨C,hC,m,trialWaveVectorChart m,trialWaveVectorChart_measurePreserving m,
        trialWaveVectorChart_sum m,h⟩

private theorem late_spatial_integral_measurable {m l n r : ℕ}
    (e : Space3 × Shell r ≃ᵐ Shell m) {K : Shell l → Shell m → ℂ}
    (hK : Measurable (Function.uncurry K)) {g : Shell n × Shell m → ℂ} (hg : Measurable g) :
    Measurable (fun q : Shell n × Shell l => ∫ y, K q.2 (e (∑ j, q.2 j,y)) *
      g (q.1,e (∑ j, q.2 j,y))) := by
  have hp : Measurable (fun w : (Shell n × Shell l) × Shell r => e (∑ j, w.1.2 j,w.2)) :=
    e.measurable.comp ((Finset.measurable_sum _ fun j _ =>
      (measurable_pi_apply j).comp measurable_fst.snd).prodMk measurable_snd)
  exact ((hK.comp (measurable_fst.snd.prodMk hp)).mul
    (hg.comp (measurable_fst.fst.prodMk hp))).stronglyMeasurable.integral_prod_right'.measurable

set_option maxHeartbeats 1250000 in
theorem late_spatial_mode (c : Constants) (m l n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
      {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
      {d : FieldChart μ m} {f : FieldChart ν l} {H : (Shell n × Space3) × Y × X → ℂ}
      (h : FieldFibreBound (fieldChartBase n) μ ν H) {x : Realized c} (ϑ : Cutoff)
      (a : Spins n) (i : Spins (2+m)) (j : Spins (2+l)) {J : ℕ} {t E D L A η B : ℝ},
      0 ≤ A → 0 ≤ D → 0 ≤ L → 2*E ≤ c.hbar → η ∈ Ioc (0 : ℝ) 1 → 1 ≤ |t| *η^6 →
      L ≤ D*(|t| *η^3) → LateSpatialFit c d f H A → 2*E < B →
      2*E ≤ c.mass * Real.exp (-(((2+l+n : ℕ) : ℝ)^2)) → 2+l+n ≤ J →
      ∀ (z : LowerClockCartesianL2 m n) {π : SignedPhasePartition (2+m+n)}, FieldMany π →
        ∀ {g : Sector (2+m+n)}, LateManyProfile c E D L g →
        ⇑z =ᵐ[(volume : Measure (Shell n)).prod volume] lateManySlot c t π g a i →
        LateManyApprox x J t (2*E) (C*A*D*η) (C*A*D) (C*A*(D+L)/η^4)
          ((Canonical.LowerClock.cut x B J).adjoint ((lowerClock_rawColumn ϑ l n a j).adjoint
            ((f.coord c n).adjoint (h.operator (d.coord c n z))))) := by
  obtain ⟨P,hP,r,e,he,hsum,hrow⟩ := late_spatial_parameters c (2+m) (2+l) n (by omega) (by omega)
  obtain ⟨M,hM,hret⟩ := late_many_image c l n
  let Z : ℂ := ((2*Real.pi)^8/c.hbar^3 : ℝ)
  let C := ‖Z‖*(1+2*M)*P
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro X Y _ _ μ ν _ _ d f H h x ϑ a i j J t E D L A η B
    hA hD hL hE hη ht hl hfit hB hcap hJ z π hπ g hg hz
  obtain ⟨hs,K,hKm,hK,_,heq⟩ := hfit
  let u := lateManySlot c t π g a i
  have hu := hg.measurable_slot hL t π a i
  let w (q : Shell n × Shell (2+l)) := ∫ y, K q.2 (e (∑ j, q.2 j,y)) *
    u (q.1,e (∑ j, q.2 j,y))
  have him : LateManyImage c t (2*E) (P*A*D*η) (P*A*D) (P*A*(D+L)) w :=
    hrow hA hD hL hE hη ht hl hK hg (Fin.append i a) hπ
  obtain ⟨v,hv,hr⟩ := hret (x:=x) ϑ a j hη (by positivity : 0 ≤ P*A*D)
    (by positivity : 0 ≤ P*A*(D+L)) hB hcap hJ hJ w
    (late_spatial_integral_measurable e hKm hu) him
  have heval := late_spatial_chart c d f e he hsum h K
    (fun _ => hKm.comp (measurable_const.prodMk measurable_id)) hs heq z u hu hz v hv
  rw [heval,map_smul,map_smul]
  refine (hr.smul Z).mono le_rfl ?_ ?_ ?_
  · calc
      _ = ‖Z‖*M*P*A*D*η := by ring
      _ ≤ C*A*D*η := by
        unfold C
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
            hP) hA) hD) hη.1.le
  · calc
      _ = ‖Z‖*1*P*A*D := by ring
      _ ≤ C*A*D := by
        unfold C
        gcongr
        linarith
  · rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h₁ : P*A*D ≤ P*A*(D+L) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hL) (by positivity)
    calc
      _ ≤ ‖Z‖*(M*(P*A*(D+L)+P*A*(D+L))) := by gcongr
      _ = ‖Z‖*(2*M)*P*A*(D+L) := by ring
      _ ≤ C*A*(D+L) := by
        unfold C
        gcongr
        exact le_add_of_nonneg_left zero_le_one

end QG.Scalar.Scattering
