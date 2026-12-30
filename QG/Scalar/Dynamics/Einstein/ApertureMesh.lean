import QG.Scalar.Dynamics.Einstein.ApertureFit
import QG.Scalar.Dynamics.Einstein.ApertureClock
import QG.Scalar.Dynamics.Einstein.ApertureExistence

/-! Select the inverse cone width on the controlled saturation, then pay
for the actual fitting, Wick, calibration and laboratory transitions.
The auxiliary stage cost may depend on the resulting angular profile. -/

noncomputable section
open Filter Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Scattering Scattering.ParticleCalibration Fields Canonical
open Canonical.CellRegion Canonical.RadialDelay QG.Scalar.Integration
open QG.Scalar.Integration.RegisteredContinuation (WindowTests coneWidthPrice)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-- Install the controlled family at exactly its selected profile, after
all costs have been specified. The onset, cut and width are paid at each
active radius, including the first one. -/
theorem exists_aperture_mesh_on {c : Constants} (x : Realized c) {a C₀ : ℝ}
    {b : ℕ → ℕ} {widths : ℕ → ℝ} {F : Profiles}
    (family : ApertureFamily x a (fun j => b j) widths C₀ F) (h4 : a ≤ 4) :
    ∀ (E : ScheduleInputs) (cost : Profiles → ℕ → ℝ)
      (ℓ : ℕ → ℝ) (hℓ : ∀ j, 0 < ℓ j),
    ∀ {B ε high δ start : ℝ}, 0 < B → 0 < ε → 0 < high → δ ∈ Ioo 0 1 →
      0 < start → ∀ (fast : ℕ) (floor : ℝ),
    ∃ (W : Windows) (M : RadialDelay.UpperMesh) (C : CellReserve.Blocks M)
      (hRes : 1 ≤ C.Eres)
      (Y : UpperClock.Fit (physicalDelayDesign c M W)
        (physicalReserveData x C (trialPhysicalLogCutoff c) hRes)),
      Y.region.profiles = F ∧ M.B = B ∧ M.ε = ε ∧ W.high = high ∧ W.δ = δ ∧ W.fastStart = fast ∧
      C.a = a ∧ floor < C.Eres ∧ 16 ≤ C.Eres ∧ 16 / a ≤ C.Eres ∧
      (∀ r, 3 ≤ W.stage r) ∧ TrialOnsets W ∧
      (∀ r ≥ (2:ℝ)^C.trialPower, (W.stage r : ℝ) ≤ 1 + Real.log (1+r)) ∧
      WindowTests E (cost Y.region.profiles) W C.trialPower ∧
      WindowTests E (newtonWickCost c a (fun j => b j) widths) W C.trialPower ∧
      (∀ σ, Nonempty (Calibration c W start σ C.trialPower (einsteinTable c ℓ hℓ))) ∧
      Y.region.carrierStart = start ∧ (∃ α ∈ Ioo (1/3:ℝ) (2/3), PhysicalFittedMatch Y α) ∧
      FittedCountBound Y ∧ FittedFieldAction Y ∧ ApertureTrial Y b widths C₀ := by
  intro E cost ℓ hℓ B ε high δ start hB hε hh hδ hs fast floor
  obtain ⟨hStep,hTurn,hLambda,smaller,ha,b₀,hb₀,J,h₃,hpos,hpow,hwidth,T,jets⟩ := family
  obtain ⟨late,price,clock⟩ := aperture_clock c E ℓ hℓ
  let total j := max (max (cost F j) (newtonWickCost c a (fun i => b i) widths j)) (price j)
  let trial (j : {j : ℕ // J ≤ j}) := max (T j).onset
    (max (trialOrderedGramCutWidth c j 1 (T j).saturation (T j).slack (j.val^4))
      (max (Real.exp ((j.val:ℝ)^4)) (coneWidthPrice F j)))
  obtain ⟨W,M,C,hHigh,hDelta,hFast,hStage,onsets,hMB,hMε,hCa,hRes,hFloor,hSlow,paid⟩ :=
    exists_paidTrialMesh J h₃ (fun j => max (trial j) (total j)) ⟨ha,h4⟩ hB hε hh hδ fast
      (max (max (max floor late) (4 / c.mass)) (max 16 (16 / a)))
  subst a
  simp only [max_lt_iff] at hFloor
  obtain ⟨⟨⟨fits,cal⟩,hPlanck⟩,h16,hSoft⟩ := hFloor
  obtain ⟨logBound,pay,wick,calibrate⟩ :=
    clock C W h4 cal hStage hSlow (cost F) b widths fun r hr => by
      obtain ⟨_,bound⟩ := paid r hr
      exact (max_le_iff.mp bound).2
  obtain ⟨α,hα,Y,hF,carrier,matchY,count,action,aperture⟩ :=
    exists_aperture_fit x W C hRes F hs ha h4 hPlanck.le h16.le hSoft.le hStage hSlow
      hb₀ b widths h₃ hpos hpow hwidth T hStep hTurn hLambda smaller
      (fun j => ⟨(jets j).1,(aperture_bound_iff ..).mp (jets j).2⟩) (fun r hr => by
        obtain ⟨hj,bound⟩ := paid r hr
        exact ⟨hj,by simpa only [trial,max_le_iff] using (max_le_iff.mp bound).1⟩)
  exact ⟨W,M,C,hRes,Y,hF,hMB,hMε,hHigh,hDelta,hFast,rfl,fits,h16.le,hSoft.le,hStage,
    onsets,logBound,by rw [hF]; exact pay,wick,calibrate start,carrier,⟨α,hα,matchY⟩,
    count,action,aperture⟩

/-- The same cone on the two spectral decisions and the fitted field ends.
The inequalities for the tail of the slow integer and the widths determine
the first admissible stage before any time windows are chosen. -/
theorem exists_aperture_mesh {c : Constants} (x : Realized c) (C₀ : ℝ) :
    ∃ a₀ > (0:ℝ), ∀ {a : ℝ}, a ∈ Ioc 0 a₀ → a ≤ 4 →
    ∀ (b : ℕ → ℕ), Tendsto b atTop atTop → (∀ᶠ j in atTop, b j ≤ j) →
    ∀ (widths : ℕ → ℝ), Tendsto widths atTop atTop →
    ∀ (E : ScheduleInputs) (cost : Profiles → ℕ → ℝ)
      (ℓ : ℕ → ℝ) (hℓ : ∀ j, 0 < ℓ j),
    ∀ {B ε high δ start : ℝ}, 0 < B → 0 < ε → 0 < high → δ ∈ Ioo 0 1 →
      0 < start → ∀ (fast : ℕ) (floor : ℝ),
    ∃ (W : Windows) (M : RadialDelay.UpperMesh) (C : CellReserve.Blocks M)
      (hRes : 1 ≤ C.Eres)
      (Y : UpperClock.Fit (physicalDelayDesign c M W)
        (physicalReserveData x C (trialPhysicalLogCutoff c) hRes)),
      M.B = B ∧ M.ε = ε ∧ W.high = high ∧ W.δ = δ ∧ W.fastStart = fast ∧
      C.a = a ∧ floor < C.Eres ∧ 16 ≤ C.Eres ∧ 16 / a ≤ C.Eres ∧
      (∀ r, 3 ≤ W.stage r) ∧ TrialOnsets W ∧
      (∀ r ≥ (2:ℝ)^C.trialPower, (W.stage r : ℝ) ≤ 1 + Real.log (1+r)) ∧
      WindowTests E (cost Y.region.profiles) W C.trialPower ∧
      WindowTests E (newtonWickCost c a (fun j => b j) widths) W C.trialPower ∧
      (∀ σ, Nonempty (Calibration c W start σ C.trialPower (einsteinTable c ℓ hℓ))) ∧
      Y.region.carrierStart = start ∧ (∃ α ∈ Ioo (1/3:ℝ) (2/3), PhysicalFittedMatch Y α) ∧
      FittedCountBound Y ∧ FittedFieldAction Y ∧ ApertureTrial Y b widths C₀ := by
  obtain ⟨a₀,ha₀,choose⟩ := exists_aperture_family x C₀
  refine ⟨a₀,ha₀,?_⟩
  intro a ha h4 b hb hbj widths hw E cost ℓ hℓ B ε high δ start hB hε hh hδ hs fast floor
  obtain ⟨F,family⟩ := choose ha h4 b hb hbj widths hw
  obtain ⟨W,M,C,hRes,Y,_,paid⟩ :=
    exists_aperture_mesh_on x (b := b) family h4 E cost ℓ hℓ hB hε hh hδ hs fast floor
  exact ⟨W,M,C,hRes,Y,paid⟩

end QG.Scalar.Dynamics.Einstein
