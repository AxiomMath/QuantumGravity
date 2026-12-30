import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingKernelStrip
import QG.Scalar.Measurements.Stations.Optics.SeedPrior
import QG.Scalar.Measurements.Survey.Rim.PilotRimFrozen
import QG.Scalar.Measurements.Survey.Rim.PilotRimJetCost
import QG.Scalar.Measurements.Survey.Rim.PilotRimCancellationScale

/-! Smoothness, derivative cost and cancellation for the actual returned rim orbit. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical QG.Canonical.Stations
open QG.Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel.Stations (Record gridScale)
open QG.Scalar.Laboratory.PilotRimPhaseComparison (installed_rim_profile)
open QG.Scalar.Laboratory.PilotGrazingAmbient (seedLabel)
open QG.Scalar.Geometry.DifferenceProof (mapValid)
open Set Metric
open scoped ContDiff Interval

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2000000

variable {c : Constants} {x : Realized c} {F : EinsteinFlow c}
  {e : Canonical.Background x} {S : History → Tangent}

theorem pilotRimPrior (hF : QG.Scalar.Integration.PilotBounds F e S) {τ : ℝ} (hτ : 0 < τ) :
    ∃ d > 0, ∀ {χ : Test} {hχ : Completion χ} {p : Param} {b : ℝ}
      (B : SeedBox e hχ b τ p), (∀ θ ∈ closedBall p B.r, xNorm 6 (energyData c (B.z θ)) < d) →
    ∀ {H : Harmonics} {C₀ : ℝ}
      (V : ∀ θ ∈ closedBall p B.r, Canonical.Null.Inverse H (B.D θ) true C₀)
      (I : Band) (hI : I.B ≤ 7*b/8),
    let P := B.prior hτ V I hI
    ∃ K ≥ (1:ℝ), ∀ θ : P.box, ∀ {f : Amp}, Amplitude f → SmoothEnergy (toEnergy c f) →
      let g := fun s => ampLp ((S [(P.z θ.val,s)]).inverse f)
      ContDiffOn ℝ ∞ g (Ioo 0 P.time) ∧ ∀ t ∈ Ioo 0 P.time, ‖iteratedDeriv 48 g t‖^2 ≤
        K * (xNorm 47 (toEnergy c f) * xNorm 48 (toEnergy c f)) := by
  obtain ⟨dF, hdF, hFrozen⟩ := pilotRimFrozen hF
  obtain ⟨_, _, _, cap, _, _, _, hCap, hStrip⟩ := pilotGrazingKernelStrip F hτ
  let d := min dF cap
  refine ⟨d, lt_min hdF hCap, ?_⟩
  intro χ hχ p b B hSize H C₀ V I hI P
  obtain ⟨O, hOpen, hCover, _, _, _, hCoords⟩ :=
    hStrip B (fun θ hθ => (hSize θ hθ).trans_le (min_le_right dF cap))
  have hPriorSize (θ : P.box) : xNorm 6 (energyData c (P.z θ.val)) ≤ dF :=
    (hSize θ.val θ.property).le.trans (min_le_left dF cap)
  have hDate (t : ℝ) (ht : t ∈ Icc (0:ℝ) P.time) : t ∈ Ioo (-τ) τ := by
    have hEnd : P.time = τ/2 := rfl
    exact ⟨(neg_lt_zero.mpr hτ).trans_le ht.1, (ht.2.trans_eq hEnd).trans_lt (half_lt_self hτ)⟩
  have hChart (m : ℕ) : ∃ y : Param × ℝ → Phase,
      (∀ θ : P.box, ∀ t ∈ Icc 0 P.time, ContDiffAt ℝ ∞ y (θ.val,t)) ∧
      ∀ θ : P.box, ∀ t ∈ Icc 0 P.time, y (θ.val,t) =
        coordinates m (F.flow (energyData c (P.z θ.val)) t) := by
    refine ⟨fun q => coordinates m (F.flow (energyData c (seedLabel c χ q.1)) q.2), ?_, ?_⟩
    · intro θ t ht
      have hθ : θ.val ∈ closedBall p B.r := θ.property
      have hPoint : (θ.val,t) ∈ O ×ˢ Ioo (-τ) τ := ⟨hCover hθ, hDate t ht⟩
      exact (hCoords m).contDiffAt ((hOpen.prod isOpen_Ioo).mem_nhds hPoint)
    · intro θ t _
      change coordinates m (F.flow (energyData c (seedLabel c χ θ.val)) t) =
        coordinates m (F.flow (energyData c (B.z θ.val)) t)
      rw [B.label θ.val (B.covers θ.property)]
  obtain ⟨M, hM, hCoeff⟩ := hFrozen P hPriorSize hChart
  obtain ⟨K, hK, hCost⟩ := pilotRimJetCost hF hM
  exact ⟨K, hK, fun θ f hf hs => ⟨(pilotRimInverse_jets hF θ hf hs).1,
    fun t ht => hCost θ hf hs t ht (hCoeff θ t ht)⟩⟩

/-- The literal axis in an installed rim window is constant across time. -/
private theorem rimPrior_axis_eq {w : Field x} {χ : Test} {b : ℝ} {H : Harmonics}
    {P : Prior e χ b H} {N : ℕ} {L C : ℝ} (T : PilotPlan w P N L C)
    (i : Fin 6) (hi : i.val < 2) (r : Record) :
    let a := T.arms i r
    ∀ t, a.axis t = a.axis a.start := by
  have h := (T.limits.2.2 i r).2.2
  unfold Window at h
  cases hSite : T.sites i r with
  | rim f y p =>
    rw [hSite] at h
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hAxis, _⟩ := h
    intro a t
    exact (hAxis t).trans (hAxis a.start).symm
  | grazing y p u date E =>
    rw [hSite] at h
    exact (Nat.not_lt_of_ge h.2.2.2.2.2.2.1 hi).elim

theorem pilotRimPrior_impulse (w : Field x) (hF : QG.Scalar.Integration.PilotBounds F e S) {τ : ℝ} (hτ : 0 < τ) :
    ∃ d > 0, ∀ {χ : Test} {hχ : Completion χ} {p : Param} {b : ℝ}
      (B : SeedBox e hχ b τ p), (∀ θ ∈ closedBall p B.r, xNorm 6 (energyData c (B.z θ)) < d) →
    ∀ {H : Harmonics} {C₀ : ℝ}
      (V : ∀ θ ∈ closedBall p B.r, Canonical.Null.Inverse H (B.D θ) true C₀)
      (I : Band) (hI : I.B ≤ 7*b/8),
    let P := B.prior hτ V I hI
    ∀ {M : ℝ}, 0 ≤ M → ∃ R ≥ (1:ℝ), ∀ {N : ℕ} {L C : ℝ} (T : PilotPlan w P N L C)
      (θ : P.box) (i : Fin 6), i.val < 2 → ∀ r : Record,
      let a := T.arms i r
      let f := a.axis a.start
      Icc a.start a.stop ⊆ Ioo 0 P.time → Amplitude f → SmoothEnergy (toEnergy c f) →
      xNorm 47 (toEnergy c f) * xNorm 48 (toEnergy c f) ≤ M * (T.K i)^96 →
      impulseBound (returnedAxis S P a θ.val) a.h
        ((R * (T.design.rimX (decide (i ≠ 0)))^48 / (47 : ℕ).factorial) *
          (∫ t in (0 : ℝ)..1, |T.h₀ t|) * ((N : ℝ)^2)⁻¹) := by
  obtain ⟨d, hd, hPrior⟩ := pilotRimPrior hF hτ
  refine ⟨d, hd, ?_⟩
  intro χ hχ p b B hSize H C₀ V I hI P M hM
  obtain ⟨K, hK, hBound⟩ := hPrior B hSize V I hI
  let R := max 1 (Real.sqrt (K*M))
  have hR : 1 ≤ R := le_max_left _ _
  have hKM : 0 ≤ K*M := mul_nonneg (zero_le_one.trans hK) hM
  refine ⟨R, hR, ?_⟩
  intro N L C T θ i hi r a f hSwitch hf hs hCost
  let g := fun s => ampLp ((S [(P.z θ.val,s)]).inverse f)
  obtain ⟨hSmooth, hJet⟩ := hBound θ hf hs
  have hAxis (t : ℝ) : a.axis t = f := rimPrior_axis_eq T i hi r t
  have hEq : (fun s => ampLp (returnedAxis S P a θ.val s)) = g := by
    funext t
    change ampLp ((S [(P.z θ.val,t)]).inverse (a.axis t)) =
      ampLp ((S [(P.z θ.val,t)]).inverse f)
    rw [hAxis t]
  have hAmplitude (t : ℝ) : Amplitude (returnedAxis S P a θ.val t) :=
    mapValid (S [(P.z θ.val,t)]).continuous.2 (a.valid.2.2 t)
  have hReg (t : ℝ) (ht : t ∈ Icc a.start a.stop) :
      ContDiffAt ℝ 48 (fun s => ampLp (returnedAxis S P a θ.val s)) t := by
    rw [hEq]
    exact (hSmooth.contDiffAt (isOpen_Ioo.mem_nhds (hSwitch ht))).of_le (by simp)
  have hCarrier : 0 ≤ T.K i := by
    have h := (installed_rim_profile (T := T) i hi r).2
    have hGrid : 0 ≤ gridScale N := Real.rpow_nonneg (Nat.cast_nonneg N) _
    exact nonneg_of_mul_nonneg_left (h.symm ▸ mul_nonneg (T.design.rimXPositive _).le hGrid)
      (sub_pos.mpr a.forward)
  have hDer (t : ℝ) (ht : t ∈ Icc a.start a.stop) :
      ‖iteratedDeriv 48 (fun s => ampLp (returnedAxis S P a θ.val s)) t‖ ≤ R * (T.K i)^48 := by
    rw [hEq]
    have hSquare : ‖iteratedDeriv 48 g t‖^2 ≤ (Real.sqrt (K*M) * (T.K i)^48)^2 := by
      rw [mul_pow, Real.sq_sqrt hKM, ← pow_mul]
      calc
        _ ≤ K * (xNorm 47 (toEnergy c f) * xNorm 48 (toEnergy c f)) := hJet t (hSwitch ht)
        _ ≤ K * (M * (T.K i)^96) := mul_le_mul_of_nonneg_left hCost (zero_le_one.trans hK)
        _ = _ := (mul_assoc _ _ _).symm
    exact (le_of_sq_le_sq hSquare (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hCarrier _))).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hCarrier _))
  exact pilotRimCancellation_impulse_of_deriv T S θ.val i hi r (zero_le_one.trans hR) hAmplitude hReg hDer

end QG.Scalar.Measurements.Stations
