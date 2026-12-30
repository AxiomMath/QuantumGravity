import QG.Scalar.Fields.Returns.Laws.ReturnSecondVariation

/-! Exact concatenation of freely closed canonical histories. -/

noncomputable section
open Filter MeasureTheory
open scoped ContDiff Topology

namespace QG.Scalar.Fields
open ScalarModel Boson Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

private theorem flight_add (t : ℝ) (u v : Amp) :
    freeFlight t (u + v) = freeFlight t u + freeFlight t v := by
  funext k i
  simp only [freeFlight, Pi.add_apply, mul_add]

private theorem flight_zero_vector (t : ℝ) : freeFlight t (0 : Amp) = 0 := by
  funext k i
  simp [freeFlight]

private def followFree (kick : Label → Amp) : History → Amp → Amp
  | [], v => v
  | a :: tail, v => followFree kick tail (freeFlight a.2 (v + kick a.1))

private theorem followFree_eq_dated (kick : Label → Amp) (d : History) (v : Amp) :
    followFree kick d v =
      freeFlight (duration d) v + ((dated d).map (fun a => freeFlight a.2 (kick a.1))).sum := by
  induction d generalizing v with
  | nil => simp [followFree, dated, duration, freeFlight_zero]
  | cons a tail ih =>
    rw [followFree, ih]
    simp only [dated, List.map_cons, List.sum_cons, duration, flight_add, freeFlight_add_time, add_assoc]

private theorem followFree_append (kick : Label → Amp) (d e : History) (v : Amp) :
    followFree kick (d ++ e) v = followFree kick e (followFree kick d v) := by
  induction d generalizing v with
  | nil => rfl
  | cons a tail ih => exact ih (freeFlight a.2 (v + kick a.1))

private theorem followFree_congr (kick : Label → Amp) (d : History) {v w : Amp}
    (h : v =ᵐ[volume] w) : followFree kick d v =ᵐ[volume] followFree kick d w := by
  induction d generalizing v w with
  | nil => exact h
  | cons a tail ih =>
    apply ih
    filter_upwards [h] with k hk
    funext i
    simp only [freeFlight, Pi.add_apply, hk]

private theorem followFree_energy (c : Constants) (d : History) (v : Amp) :
    followFree (energyData c) d (toEnergy c v) =
      toEnergy c (followFree (amplitude c.hbar) d v) := by
  induction d generalizing v with
  | nil => rfl
  | cons a tail ih =>
    simp only [followFree, ← ih]
    congr 1
    funext k i
    simp only [energyData, freeFlight, toEnergy, weightedAmp, Pi.add_apply,
      Pi.smul_apply, Complex.real_smul]
    ring

private theorem followFree_closed {c : Constants} {d : History} (hd : closing c d) :
    followFree (energyData c) d 0 =ᵐ[volume] 0 := by
  have hzero : toEnergy c (0 : Amp) = 0 := by
    funext k i
    simp [toEnergy, weightedAmp]
  rw [← hzero, followFree_energy, followFree_eq_dated, flight_zero_vector, zero_add]
  filter_upwards [hd.2] with k hk
  simp [toEnergy, weightedAmp, hk]

/-- Freely closed histories remain closed under chronological append. -/
theorem closing_append {c : Constants} {d e : History} (hd : closing c d) (he : closing c e) :
    closing c (d ++ e) := by
  refine ⟨fun a ha => (List.mem_append.mp ha).elim (hd.1 a) (he.1 a), ?_⟩
  have hd' : followFree (amplitude c.hbar) d 0 =ᵐ[volume] 0 := by
    simpa only [followFree_eq_dated, flight_zero_vector, zero_add] using hd.2
  have he' : followFree (amplitude c.hbar) e 0 =ᵐ[volume] 0 := by
    simpa only [followFree_eq_dated, flight_zero_vector, zero_add] using he.2
  have h := (followFree_congr (amplitude c.hbar) e hd').trans he'
  rw [← followFree_append] at h
  simpa only [followFree_eq_dated, flight_zero_vector, zero_add] using h

theorem closing_append_duration (d e : History) :
    duration (d ++ e) = duration d + duration e := by
  simp only [duration, List.map_append, List.sum_append]

private theorem followSecondVariation_append (G : Phase → Phase) (c : Constants)
    (d e : History) (v : Amp) (q : Phase) :
    followSecondVariation G c (d ++ e) v q =
      followSecondVariation G c e (followFree (energyData c) d v)
        (followSecondVariation G c d v q) := by
  induction d generalizing v q with
  | nil => rfl
  | cons a tail ih =>
    simp only [List.cons_append, followSecondVariation, followFree]
    apply ih

private theorem followSecondVariation_congr (G : Phase → Phase) (c : Constants)
    (d : History) {v w : Amp} (hv : X 2 v) (hw : X 2 w)
    (h : v =ᵐ[volume] w) (q : Phase) :
    followSecondVariation G c d v q = followSecondVariation G c d w q := by
  induction d generalizing v w q with
  | nil => rfl
  | cons a tail ih =>
    let z := energyData c a.1
    have hz : X 2 z := Canonical.CarrierLabels.smoothLabels c a.1 2
    have hflight (t : ℝ) : freeFlight t (v + z) =ᵐ[volume] freeFlight t (w + z) := by
      filter_upwards [h] with k hk
      funext i
      simp only [freeFlight, Pi.add_apply, hk]
    have hcoordinates (t : ℝ) :
        coordinates 2 (freeFlight t (v + z)) = coordinates 2 (freeFlight t (w + z)) :=
      Canonical.SmallBranch.coordinates_congr (freeFlight_X t (x_add hv hz))
        (freeFlight_X t (x_add hw hz)) (hflight t)
    simp only [followSecondVariation, ← show z = energyData c a.1 from rfl, hcoordinates]
    exact ih (freeFlight_X _ (x_add hv hz)) (freeFlight_X _ (x_add hw hz)) (hflight _) _

private theorem followFree_smooth (c : Constants) (d : History) {v : Amp} (hv : X 2 v) :
    X 2 (followFree (energyData c) d v) := by
  induction d generalizing v with
  | nil => exact hv
  | cons a tail ih =>
    exact ih (freeFlight_X a.2 (x_add hv (Canonical.CarrierLabels.smoothLabels c a.1 2)))

private theorem phaseFreeFlight_add_time_on_coordinates (t s : ℝ) {y : Amp} (hy : X 0 y) :
    phaseFreeFlight s (phaseFreeFlight t (coordinates 0 y)) =
      phaseFreeFlight (t + s) (coordinates 0 y) := by
  rw [phaseFreeFlight_coordinates t hy, phaseFreeFlight_coordinates s (freeFlight_X t hy),
    ← freeFlight_add_time, phaseFreeFlight_coordinates _ hy]

private theorem followSecondVariation_add_initial (G : Phase → Phase) (c : Constants)
    (d : History) (v : Amp) (q : Phase) {y : Amp} (hy : X 0 y) :
    followSecondVariation G c d v (q + coordinates 0 y) =
      followSecondVariation G c d v q + phaseFreeFlight (duration d) (coordinates 0 y) := by
  induction d generalizing v q y with
  | nil =>
    simp only [followSecondVariation, duration, List.map_nil, List.sum_nil, phaseFreeFlight_zero]
  | cons a tail ih =>
    simp only [followSecondVariation, map_add]
    rw [add_right_comm (phaseFreeFlight a.2 q),
      phaseFreeFlight_coordinates a.2 hy,
      ih _ _ (freeFlight_X a.2 hy), ← phaseFreeFlight_coordinates a.2 hy,
      phaseFreeFlight_add_time_on_coordinates _ _ hy]
    rfl

/-- The energy coefficient of a concatenation is the first residual flown
through the second duration, plus the second residual. All coefficients are
for the actual canonical return waves. -/
theorem closing_append_returnWave_coefficient {c : Constants} {x : Realized c}
    (B : Canonical.Background x) {d e : History} (hd : closing c d) (he : closing c e)
    {r₁ r₂ r : Amp} (h₁ : Canonical.ReturnWave B d r₁) (h₂ : Canonical.ReturnWave B e r₂)
    (h : Canonical.ReturnWave B (d ++ e) r) :
    coordinates 0 (toEnergy c r) =
      phaseFreeFlight (duration e) (coordinates 0 (toEnergy c r₁)) +
        coordinates 0 (toEnergy c r₂) := by
  obtain ⟨G, hG, hGeq, hGid⟩ := vacuum_gradient_extension B
  have hcoeff (D : History) (hD : closing c D) {R : Amp} (hR : Canonical.ReturnWave B D R) :
      coordinates 0 (toEnergy c R) = (2 : ℝ)⁻¹ • followSecondVariation G c D 0 0 := by
    rw [closing_returnWave_coefficient B hD hR, scaled_history_second_variation B hG hGeq hGid]
  have hdcoeff : followSecondVariation G c d 0 0 = coordinates 0 ((2 : ℝ) • toEnergy c r₁) := by
    rw [coordinates_smul (2 : ℝ) (h₁.2.1 0), hcoeff d hd h₁, smul_smul]
    norm_num
  have hsplit := followSecondVariation_append G c d e 0 0
  rw [followSecondVariation_congr G c e (followFree_smooth c d (x_zero 2)) (x_zero 2)
    (followFree_closed hd)] at hsplit
  rw [hdcoeff, ← zero_add (coordinates 0 ((2 : ℝ) • toEnergy c r₁)),
    followSecondVariation_add_initial G c e 0 0 (x_smul _ (h₁.2.1 0))] at hsplit
  rw [hcoeff (d ++ e) (closing_append hd he) h, hsplit, smul_add, add_comm,
    hcoeff e he h₂, coordinates_smul _ (h₁.2.1 0), map_smul, smul_smul]
  norm_num

/-- The concatenation admits a canonical return wave with that exact
coefficient. -/
theorem closing_append_returnWave {c : Constants} {x : Realized c}
    (B : Canonical.Background x) {d e : History} (hd : closing c d) (he : closing c e)
    {r₁ r₂ : Amp} (h₁ : Canonical.ReturnWave B d r₁) (h₂ : Canonical.ReturnWave B e r₂) :
    ∃ r, Canonical.ReturnWave B (d ++ e) r ∧
      coordinates 0 (toEnergy c r) =
        phaseFreeFlight (duration e) (coordinates 0 (toEnergy c r₁)) +
          coordinates 0 (toEnergy c r₂) := by
  obtain ⟨r, hr⟩ := returnWave_of_closing B (d ++ e) (closing_append hd he)
  exact ⟨r, hr, closing_append_returnWave_coefficient B hd he h₁ h₂ hr⟩


/-- An unforced wait, represented by a zero kick and its full duration. -/
def idleHistory (t : ℝ) : History := [(0, t)]

theorem idleHistory_duration (t : ℝ) : duration (idleHistory t) = t := by
  simp [idleHistory, duration]

theorem idleHistory_forward {t : ℝ} (ht : 0 ≤ t) : Forward (idleHistory t) := by
  intro a ha
  rw [idleHistory, List.mem_singleton] at ha
  rwa [ha]

theorem idleHistory_scalar (c : Constants) (t : ℝ) : scalarList c (idleHistory t) := by
  intro a ha
  rw [idleHistory, List.mem_singleton] at ha
  rw [ha, amplitude_zero_label]
  exact Eventually.of_forall fun _ _ _ => rfl

theorem idleHistory_closing (c : Constants) (t : ℝ) : closing c (idleHistory t) := by
  refine ⟨?_, ?_⟩
  · intro a ha
    rw [idleHistory, List.mem_singleton] at ha
    rw [ha, amplitude_zero_label]
    exact ⟨zero_amplitude, fun _ _ => contDiff_const, 1, 2, by norm_num, by norm_num,
      fun _ _ => rfl⟩
  · simp [idleHistory, dated, duration, amplitude_zero_label, flight_zero_vector]

/-- Every canonical return coefficient of an unforced wait is zero. -/
theorem idleHistory_returnWave_coefficient {c : Constants} {x : Realized c}
    (B : Canonical.Background x) (t : ℝ) {r : Amp}
    (hr : Canonical.ReturnWave B (idleHistory t) r) :
    coordinates 0 (toEnergy c r) = 0 := by
  obtain ⟨G, hG, hGeq, hGid⟩ := vacuum_gradient_extension B
  have hsrc : vacuumGradientSecond G 0 = 0 := by
    have h := vacuumGradientSecond_eq_ray B hG hGeq (x_zero 2)
    simpa only [coordinates_zero, smul_zero, iteratedDeriv_const, Nat.reduceEqDiff, ite_false]
      using h
  rw [closing_returnWave_coefficient B (idleHistory_closing c t) hr,
    scaled_history_second_variation B hG hGeq hGid]
  simp [idleHistory, followSecondVariation, flight_zero_vector, hsrc]

/-- Leading idle time leaves the closing coefficient unchanged and trailing
idle time freely transports it. This padding attains an exact prescribed
duration while retaining forward waits and the scalar-only restriction. -/
theorem closing_append_padding {c : Constants} {x : Realized c}
    (B : Canonical.Background x) {d : History} (hd : closing c d) (hF : Forward d)
    {r : Amp} (hr : Canonical.ReturnWave B d r) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let D := (idleHistory a ++ d) ++ idleHistory b
    Forward D ∧ duration D = a + duration d + b ∧ closing c D ∧
    (scalarList c d → scalarList c D) ∧
    ∃ R, Canonical.ReturnWave B D R ∧
      coordinates 0 (toEnergy c R) = phaseFreeFlight b (coordinates 0 (toEnergy c r)) := by
  have hA := idleHistory_closing c a
  have hB := idleHistory_closing c b
  obtain ⟨rA, hA'⟩ := returnWave_of_closing B _ hA
  obtain ⟨rB, hB'⟩ := returnWave_of_closing B _ hB
  obtain ⟨rAd, hAd', hAd⟩ := closing_append_returnWave B hA hd hA' hr
  obtain ⟨R, hR', hR⟩ := closing_append_returnWave B (closing_append hA hd) hB hAd' hB'
  refine ⟨?_, ?_, closing_append (closing_append hA hd) hB, ?_, R, hR', ?_⟩
  · intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact (List.mem_append.mp hz).elim (idleHistory_forward ha z) (hF z)
    · exact idleHistory_forward hb z hz
  · simp only [closing_append_duration, idleHistory_duration]
  · intro hs z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact (List.mem_append.mp hz).elim (idleHistory_scalar c a z) (hs z)
    · exact idleHistory_scalar c b z hz
  · simpa only [hAd, idleHistory_returnWave_coefficient B a hA',
      idleHistory_returnWave_coefficient B b hB', map_zero, zero_add, add_zero,
      idleHistory_duration] using hR

end QG.Scalar.Fields
