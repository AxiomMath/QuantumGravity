import QG.Scalar.BlackHoles.Binding.PrivateRegisters.CalibratedRowMultiplicity
import QG.Scalar.BlackHoles.Binding.MovingFibres.NearestScale
import QG.Scalar.BlackHoles.Binding.MovingFibres.MarkerSupport

/-! Cartesian shell geometry of the calibrated filling and one actual scalar marker triple. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Scalar.Binding
open scoped Classical Topology

namespace QG.Scalar.Microscopic.PhysicalFillingGeometry

open private leg leg_frequency from QG.Scalar.BlackHoles.Binding.PrivateRegisters.CalibratedRowSeeds
open private frequency_continuous markerCentre markerTriangle_frequency markerTriangle_arg
  from QG.Scalar.BlackHoles.Binding.PrivateRegisters.CalibratedRowPackets

def scale (q : ℕ) : ℝ := (q : ℝ)^4

def size (q : ℕ) : ℕ := q^8 * 2 + 3

abbrev Index (q : ℕ) := (Fin (q^8) × Fin 2) ⊕ Fin 3

def index (q : ℕ) : Index q ≃ Fin (size q) :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv

def fillingWindow (q : ℕ) : Set ℝ :=
  Ioo ((scale q)^(-2/5:ℝ)) ((scale q)^(-1/4:ℝ))

def markerWindow (q : ℕ) : Set ℝ := {h | Body.marker (scale q) true h ≠ 0}

structure Bands (q : ℕ) : Prop where
  pos : 0 < q
  separates : ∀ h, h ∈ BodyPlacement.markerBand (scale q) → h < (scale q)^(-2/5:ℝ)

theorem fillingWindow_subset (q : ℕ) : fillingWindow q ⊆ Body.filling (scale q) :=
  fun _ h => ⟨h.1.le, h.2.le⟩

theorem markerWindow_subset (q : ℕ) : markerWindow q ⊆ BodyPlacement.markerBand (scale q) :=
  fun _ h => Or.inl ⟨true, h⟩

private theorem markerWindow_open {q : ℕ} (hq : 0 < q) : IsOpen (markerWindow q) := by
  have hq₀ : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have h : (fun z : ℝ => |z - 1 / (q : ℝ)^2 - 1 / (2 * (q : ℝ)^3)|) ⁻¹'
      Iio (1 / (20 * (q : ℝ)^3)) = markerWindow q := by
    ext z
    exact ((marker_ne_zero_iff hq₀ true).symm)
  rw [← h]
  exact isOpen_Iio.preimage ((continuous_id.sub continuous_const).sub continuous_const).abs

def positioned (c : Constants) (q : ℕ) (k : Shell (size q)) : Prop :=
  (∀ j, frequency c (k (index q (.inl j))) ∈ fillingWindow q) ∧
  (∀ j, frequency c (k (index q (.inr j))) ∈ markerWindow q)

def fillingEnergy (c : Constants) (q : ℕ) (k : Shell (size q)) :=
  ∑ j : Fin (q^8) × Fin 2, frequency c (k (index q (.inl j)))

def fillingMomentum (c : Constants) (q : ℕ) (k : Shell (size q)) :=
  c.length • ∑ j : Fin (q^8) × Fin 2, k (index q (.inl j))

def markerMomentum (c : Constants) (q : ℕ) (k : Shell (size q)) :=
  c.length • ∑ j : Fin 3, k (index q (.inr j))

theorem masks {c : Constants} {q : ℕ} (B : Bands q) {k : Shell (size q)}
    (h : positioned c q k) (j : Index q) :
    (frequency c (k (index q j)) ∈ Body.filling (scale q) ↔ j.isLeft = true) ∧
    (frequency c (k (index q j)) ∈ BodyPlacement.markerBand (scale q) ↔ j.isLeft = false) := by
  cases j with
  | inl j =>
    have hj := h.1 j
    simp only [Sum.isLeft_inl, Bool.true_eq_false, iff_false]
    exact ⟨iff_true_intro (fillingWindow_subset q hj), fun hh => (B.separates _ hh).not_ge hj.1.le⟩
  | inr j =>
    have hj := markerWindow_subset q (h.2 j)
    simp only [Sum.isLeft_inr, Bool.false_eq_true, iff_false]
    exact ⟨fun hh => (B.separates _ hj).not_ge hh.1, iff_true_intro hj⟩

theorem positioned_reads {c : Constants} {q : ℕ} (B : Bands q) {k : Shell (size q)}
    (h : positioned c q k) :
    Body.bandSum c k (Body.filling (scale q)) = fillingEnergy c q k ∧
    BodyPlacement.bandMomentum c k (Body.filling (scale q)) = fillingMomentum c q k ∧
    BodyPlacement.bandMomentum c k (BodyPlacement.markerBand (scale q)) = markerMomentum c q k ∧
    (BodyPlacement.bandLegs c k (BodyPlacement.markerBand (scale q))).card = 3 ∧
    ∀ j, frequency c (k j) ∈ Body.filling (scale q) ∨ frequency c (k j) ∈ markerWindow q := by
  have hm := masks B h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold Body.bandSum fillingEnergy
    rw [← (index q).sum_comp, Fintype.sum_sum_type]
    simp only [hm, Sum.isLeft_inl, Sum.isLeft_inr, ↓reduceIte, Bool.false_eq_true,
      Finset.sum_const_zero, add_zero]
  · simp only [BodyPlacement.bandMomentum, BodyPlacement.bandLegs, Finset.sum_filter,
      ← (index q).sum_comp, Fintype.sum_sum_type, fillingMomentum,
      hm, Sum.isLeft_inl, Sum.isLeft_inr, ↓reduceIte, Bool.false_eq_true,
      Finset.sum_const_zero, add_zero]
  · simp only [BodyPlacement.bandMomentum, BodyPlacement.bandLegs, Finset.sum_filter,
      ← (index q).sum_comp, Fintype.sum_sum_type, markerMomentum,
      hm, Sum.isLeft_inl, Sum.isLeft_inr, ↓reduceIte, Bool.true_eq_false,
      Finset.sum_const_zero, zero_add]
  · rw [BodyPlacement.bandLegs, Finset.card_filter, ← (index q).sum_comp, Fintype.sum_sum_type]
    simp [hm]
  · intro j
    obtain ⟨j, rfl⟩ := (index q).surjective j
    cases j with
    | inl j => exact Or.inl (fillingWindow_subset q (h.1 j))
    | inr j => exact Or.inr (h.2 j)

def ordered (c : Constants) (q : ℕ) (εF εM : ℝ) (V : Set ℝ) : Set (Shell (size q)) :=
  {k | positioned c q k ∧ fillingEnergy c q k ∈ V ∧
    ‖fillingMomentum c q k‖ < εF ∧ ‖markerMomentum c q k‖ < εM}

def event (c : Constants) (q : ℕ) (εF εM : ℝ) (V : Set ℝ) : Set (Shell (size q)) :=
  {k | ∃ π : Equiv.Perm (Fin (size q)), k ∘ π ∈ ordered c q εF εM V}

theorem event_open (c : Constants) {q : ℕ} (hq : 0 < q) (εF εM : ℝ) {V : Set ℝ}
    (hV : IsOpen V) : IsOpen (event c q εF εM V) := by
  have hw (I : Set ℝ) (hI : IsOpen I) (j : Fin (size q)) :
      IsOpen {k : Shell (size q) | frequency c (k j) ∈ I} :=
    hI.preimage ((frequency_continuous c).comp (continuous_apply j))
  have hP : IsOpen {k : Shell (size q) | positioned c q k} := by
    apply IsOpen.inter
    · change IsOpen {k : Shell (size q) | ∀ j, frequency c (k (index q (.inl j))) ∈ fillingWindow q}
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite (fun j => hw _ isOpen_Ioo (index q (.inl j)))
    · change IsOpen {k : Shell (size q) | ∀ j, frequency c (k (index q (.inr j))) ∈ markerWindow q}
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite (fun j => hw _ (markerWindow_open hq) (index q (.inr j)))
  have hE : Continuous (fillingEnergy c q) :=
    continuous_finsetSum _ fun _ _ => (frequency_continuous c).comp (continuous_apply _)
  have hF : Continuous (fillingMomentum c q) :=
    (continuous_finsetSum _ fun j _ => continuous_apply (index q (.inl j))).const_smul c.length
  have hM : Continuous (markerMomentum c q) :=
    (continuous_finsetSum _ fun j _ => continuous_apply (index q (.inr j))).const_smul c.length
  have hO : IsOpen (ordered c q εF εM V) :=
    hP.inter ((hV.preimage hE).inter ((isOpen_Iio.preimage hF.norm).inter
      (isOpen_Iio.preimage hM.norm)))
  have he : event c q εF εM V = ⋃ π : Equiv.Perm (Fin (size q)),
      (fun k : Shell (size q) => k ∘ π) ⁻¹' ordered c q εF εM V := by
    ext k
    simp only [event, mem_ofPred_eq, mem_iUnion, mem_preimage]
  rw [he]
  exact isOpen_iUnion fun π : Equiv.Perm (Fin (size q)) =>
    hO.preimage (continuous_pi fun j => continuous_apply (π j))

theorem event_perm (c : Constants) (q : ℕ) (εF εM : ℝ) (V : Set ℝ)
    (k : Shell (size q)) (π : Equiv.Perm (Fin (size q))) :
    k ∘ π ∈ event c q εF εM V ↔ k ∈ event c q εF εM V := by
  constructor
  · rintro ⟨ρ, hρ⟩
    exact ⟨ρ.trans π, hρ⟩
  · rintro ⟨ρ, hρ⟩
    exact ⟨ρ.trans π.symm, by simpa [Function.comp_assoc, Function.comp_def] using hρ⟩

theorem event_rotate (c : Constants) (q : ℕ) (εF εM : ℝ) (V : Set ℝ)
    (k : Shell (size q)) (R : Space3 ≃ₗᵢ[ℝ] Space3) :
    (fun j => R (k j)) ∈ event c q εF εM V ↔ k ∈ event c q εF εM V := by
  have hO (y : Shell (size q)) : (fun j => R (y j)) ∈ ordered c q εF εM V ↔
      y ∈ ordered c q εF εM V := by
    have hfrequency z : frequency c (R z) = frequency c z := by simp [frequency]
    have hnorm {ι : Type} [Fintype ι] (e : ι → Fin (size q)) :
        ‖c.length • ∑ j, R (y (e j))‖ = ‖c.length • ∑ j, y (e j)‖ := by
      have he : c.length • ∑ j, R (y (e j)) = R (c.length • ∑ j, y (e j)) := by
        rw [map_smul, map_sum]
      rw [he, R.norm_map]
    simp only [ordered, mem_ofPred_eq, positioned, fillingEnergy, fillingMomentum, markerMomentum,
      hfrequency, hnorm]
  change (∃ π : Equiv.Perm (Fin (size q)), (fun j => R ((k ∘ π) j)) ∈
    ordered c q εF εM V) ↔ ∃ π : Equiv.Perm (Fin (size q)), k ∘ π ∈ ordered c q εF εM V
  simp only [hO]

def legEnergy (q : ℕ) (E : ℝ) : ℝ := E / ((q : ℝ)^8 * 2)

private def seed (c : Constants) (q : ℕ) (E : ℝ) : Shell (size q) := fun j =>
  match (index q).symm j with
  | .inl i => leg c (legEnergy q E) i.2
  | .inr i => QG.Scalar.Binding.CalibratedRowPackets.markerTriangle c (scale q) true i

private theorem seed_inl (c : Constants) (q : ℕ) (E : ℝ) (j : Fin (q^8) × Fin 2) :
    seed c q E (index q (.inl j)) = leg c (legEnergy q E) j.2 := by simp [seed]

private theorem seed_inr (c : Constants) (q : ℕ) (E : ℝ) (j : Fin 3) :
    seed c q E (index q (.inr j)) = QG.Scalar.Binding.CalibratedRowPackets.markerTriangle c
      (scale q) true j := by simp [seed]

theorem event_nonempty (c : Constants) {q : ℕ} (hq : 0 < q) {εF εM E : ℝ}
    (hF : 0 < εF) (hM : 0 < εM) {V : Set ℝ} (hE : E ∈ V)
    (hleg : legEnergy q E ∈ fillingWindow q) : (event c q εF εM V).Nonempty := by
  have hq₀ : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have ha : 0 < scale q := pow_pos hq₀ _
  have hL : 0 ≤ legEnergy q E := (Real.rpow_pos_of_pos ha _).le.trans hleg.1.le
  have hseed : positioned c q (seed c q E) := by
    constructor
    · intro j
      simpa only [seed_inl, leg_frequency c hL] using hleg
    · intro j
      change Body.marker (scale q) true (frequency c (seed c q E (index q (.inr j)))) ≠ 0
      rw [seed_inr, Body.marker]
      have h := markerTriangle_arg c ha true j
      unfold baseBump
      rw [ite_eq_left h]
      exact Real.exp_ne_zero _
  have hEnergy : fillingEnergy c q (seed c q E) = E := by
    simp only [fillingEnergy, seed_inl]
    simp_rw [leg_frequency c hL]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, legEnergy]
    exact mul_div_cancel₀ E (by positivity : (q : ℝ)^8 * 2 ≠ 0)
  have hPF : fillingMomentum c q (seed c q E) = 0 := by
    rw [fillingMomentum, Fintype.sum_prod_type]
    simp [seed_inl, leg, Fin.sum_univ_two]
  have hPM : markerMomentum c q (seed c q E) = 0 := by
    simp [markerMomentum, seed_inr, QG.Scalar.Binding.CalibratedRowPackets.markerTriangle_sum]
  refine ⟨seed c q E, Equiv.refl _, hseed, ?_, ?_, ?_⟩
  · simpa [hEnergy] using hE
  · simpa [hPF] using hF
  · simpa [hPM] using hM

private theorem bandSum_perm (c : Constants) {n : ℕ} (k : Shell n) (J : Set ℝ)
    (π : Equiv.Perm (Fin n)) : Body.bandSum c (k ∘ π) J = Body.bandSum c k J :=
  Equiv.sum_comp π (fun j => if frequency c (k j) ∈ J then frequency c (k j) else 0)

private theorem bandMomentum_perm (c : Constants) {n : ℕ} (k : Shell n) (J : Set ℝ)
    (π : Equiv.Perm (Fin n)) : BodyPlacement.bandMomentum c (k ∘ π) J =
      BodyPlacement.bandMomentum c k J := by
  simp only [BodyPlacement.bandMomentum, BodyPlacement.bandLegs, Finset.sum_filter]
  exact congrArg (c.length • ·) (Equiv.sum_comp π
    (fun j => if frequency c (k j) ∈ J then k j else 0))

private theorem bandCount_perm (c : Constants) {n : ℕ} (k : Shell n) (J : Set ℝ)
    (π : Equiv.Perm (Fin n)) : (BodyPlacement.bandLegs c (k ∘ π) J).card =
      (BodyPlacement.bandLegs c k J).card := by
  simp only [BodyPlacement.bandLegs, Finset.card_filter]
  exact Equiv.sum_comp π (fun j => if frequency c (k j) ∈ J then (1 : ℕ) else 0)

theorem event_reads {c : Constants} {q : ℕ} (B : Bands q) {εF εM : ℝ} {V : Set ℝ}
    {k : Shell (size q)} (h : k ∈ event c q εF εM V) :
    Body.bandSum c k (Body.filling (scale q)) ∈ V ∧
    ‖BodyPlacement.bandMomentum c k (Body.filling (scale q))‖ < εF ∧
    ‖BodyPlacement.bandMomentum c k (BodyPlacement.markerBand (scale q))‖ < εM ∧
    (BodyPlacement.bandLegs c k (BodyPlacement.markerBand (scale q))).card = 3 ∧
    ∀ j, frequency c (k j) ∈ Body.filling (scale q) ∨ frequency c (k j) ∈ markerWindow q := by
  obtain ⟨π, hpositioned, he, hf, hm⟩ := h
  obtain ⟨hE, hF, hM, hN, hSupport⟩ := positioned_reads B hpositioned
  rw [bandSum_perm] at hE
  rw [bandMomentum_perm] at hF hM
  rw [bandCount_perm] at hN
  refine ⟨hE ▸ he, hF ▸ hf, hM ▸ hm, hN, fun j => ?_⟩
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hSupport (π.symm j)

theorem event_bounded {c : Constants} {q : ℕ} (B : Bands q) {εF εM : ℝ} {V : Set ℝ} :
    Bornology.IsBounded (event c q εF εM V) := by
  let U := max ((scale q)^(-2/5:ℝ)) ((scale q)^(-1/4:ℝ))
  have hc : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  have hU : 0 ≤ U := (Real.rpow_nonneg (by unfold scale; positivity) _).trans (le_max_left _ _)
  apply (Metric.isBounded_closedBall (x := (0 : Shell (size q))) (r := U/c.length)).subset
  intro k hk
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (div_nonneg hU hc.le)]
  intro j
  apply (le_div_iff₀ hc).mpr
  rw [mul_comm]
  change frequency c (k j) ≤ U
  rcases (event_reads B hk).2.2.2.2 j with h | h
  · exact h.2.trans (le_max_right _ _)
  · exact (B.separates _ (markerWindow_subset q h)).le.trans (le_max_left _ _)

end QG.Scalar.Microscopic.PhysicalFillingGeometry
