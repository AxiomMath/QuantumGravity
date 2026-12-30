import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedSlotSpectralSupport
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedSameArmGram
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedFeedProduct

/-! Apparatus detector support of the original signed Fock columns. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalOrderedDetector

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Boson QG.Canonical
open QG.Canonical.BH.IdleLaw (Opening Feed Live fieldContinued polygonMeasure)
open QG.Canonical.PolygonView
open QG.Scalar.Integration (registeredStationaryCoefficient registeredStationaryCoefficient_identity)
open PhysicalOrderedFeedProduct (Bounds)
open PhysicalOrderedSlotRealization (literalColumn literalColumn_wave)
open PhysicalOrderedSlotSpectralSupport (clockWindow literalColumn_detector_iff literalColumn_occupied)
open PhysicalPolygonEmbedding
open PhysicalPolygonOccupationScreen (Admitted)
open PhysicalPolygonPackedColumn (branch)
open PhysicalPolygonRead (carrierCharge coordinatesOnly)
open PhysicalPolygonResidualSupport (Windows)
open PhysicalStationaryOpening (Family)
open private radius_pos radius_one_le nearestScale_one_le markerBand_le_two mul_rpow_le Windows.radius_lt from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonResidualSupport
open private energyOccupation from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedSameArmGram
open private sectors carrierCharge_perm from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonRead
open private coefficientHilbert sectionOf stationaryOrdered from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedFocusedRange
open private orderedRow_pull polygonCoefficient_product tail from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedCarrier
open private ordered_charge from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedSlotSpectralSupport
open private prefixClock prefixClock_tail from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonOccupationScreen
open private splitCoordinates splitTuple ae_eq_prod_of_slices from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonReconstruction

set_option autoImplicit false
set_option maxHeartbeats 1200000

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

variable {c : Constants} {x : Realized c} {s : QG.ScalarModel.BH.IdleLaw.Setting}

private theorem freq_measurable : Measurable (frequency c) :=
  (continuous_const.mul continuous_norm).measurable

private theorem mem_clock {n : ℕ} {p : Shell n} {σ : Spins n} {R : ℝ} {i : Fin n} :
    i ∈ clockParticles c R p σ ↔ clockGroup R (σ i) (frequency c (p i)) := by
  simp [clockParticles]

/-- The scalar comparison only needs the two explicit dyad margins. -/
theorem occupied_selector_of_margins {μ : Measure Mat3} {shape : Shape41 → Order}
    {C : Chart s μ shape} {R : ℝ} {n : ℕ} {p : Shell n} {σ : Spins n}
    (h : Occupied C c p σ)
    (hScalarLower : R ^ (54 / 100 : ℝ) ≤ r s.1 ^ (11 / 20 : ℝ))
    (hScalarUpper : 2 * r s.1 ^ (11 / 20 : ℝ) ≤ R ^ (56 / 100 : ℝ))
    (hTT : ∀ i ∈ clockParticles c (r s.1) p σ, σ i ≠ sc →
      R ^ (4 / 5 : ℝ) < frequency c (p i))
    (hRest : ∀ i ∉ clockParticles c (r s.1) p σ, ¬ clockGroup R (σ i) (frequency c (p i))) :
    clockParticles c R p σ = clockParticles c (r s.1) p σ := by
  obtain ⟨tt, l, a, ha, hLeg, hScalar, hIndices⟩ := h
  ext i
  rw [mem_clock]
  constructor
  · intro hi
    by_contra hn
    exact hRest i hn hi
  · intro hi
    have hi' := (Set.ext_iff.mp hIndices i).mp hi
    rcases hi' with ⟨j, rfl⟩ | hl
    · exact Or.inl ⟨(hLeg j).1, hTT _ hi (hLeg j).1⟩
    · change l = some i at hl
      subst l
      have hf : frequency c (p i) = ‖a.scalar‖ := by
        rw [← hScalar.2, norm_smul, Real.norm_of_nonneg (show 0 ≤ c.length from Real.sqrt_nonneg _)]
        rfl
      have hs : ‖a.scalar‖ ∈ Ioo (r s.1 ^ (11 / 20 : ℝ))
          (2 * r s.1 ^ (11 / 20 : ℝ)) := (C.regular true a ha).2.2.2.2.1
      exact Or.inr ⟨hScalar.1, hf ▸ ⟨hScalarLower.trans hs.1.le, hs.2.le.trans hScalarUpper⟩⟩

theorem selected_tt_retained {R : ℝ} (hR : 0 ≤ R) (h : R ≤ r s.1)
    {n : ℕ} {p : Shell n} {σ : Spins n} {i : Fin n}
    (hi : i ∈ clockParticles c (r s.1) p σ) (hσ : σ i ≠ sc) :
    R ^ (4 / 5 : ℝ) < frequency c (p i) := by
  rcases mem_clock.mp hi with ht | hs
  · exact (Real.rpow_le_rpow hR h (by norm_num)).trans_lt ht.2
  · exact (hσ hs.1).elim

theorem residual_tt_excluded {R : ℝ} (h : r s.1 ≤ R)
    {n : ℕ} {p : Shell n} {σ : Spins n} {i : Fin n}
    (hi : i ∉ clockParticles c (r s.1) p σ) (hσ : σ i ≠ sc) :
    ¬ clockGroup R (σ i) (frequency c (p i)) := by
  rintro (ht | hs)
  · exact hi (mem_clock.mpr (Or.inl ⟨hσ,
      (Real.rpow_le_rpow (radius_pos s).le h (by norm_num)).trans_lt ht.2⟩))
  · exact hσ hs.1

theorem scalar_margins_of_active {R : ℝ} (h : QG.ScalarModel.BH.active R s.1)
    (hLower : (4 * r s.1) ^ (54 / 100 : ℝ) ≤ r s.1 ^ (11 / 20 : ℝ))
    (hUpper : 2 * r s.1 ^ (11 / 20 : ℝ) ≤ (r s.1 / 4) ^ (56 / 100 : ℝ)) :
    R ^ (54 / 100 : ℝ) ≤ r s.1 ^ (11 / 20 : ℝ) ∧
      2 * r s.1 ^ (11 / 20 : ℝ) ≤ R ^ (56 / 100 : ℝ) := by
  have hR : 0 ≤ R := by linarith only [h.2, (radius_pos s).le]
  exact ⟨(Real.rpow_le_rpow hR (by linarith only [h.1]) (by norm_num)).trans hLower,
    hUpper.trans (Real.rpow_le_rpow (div_nonneg (radius_pos s).le (by norm_num))
      (by linarith only [h.2]) (by norm_num))⟩

/-- A leg below both apparatus thresholds is excluded, for every polarization. -/
theorem not_clock_of_below {R w f₀ : ℝ} (h : f₀ ≤ w)
    (hTT : w ≤ R ^ (4 / 5 : ℝ)) (hScalar : w < R ^ (54 / 100 : ℝ)) (σ : Component) :
    ¬ clockGroup R σ f₀ := by
  rintro (ht | hs)
  · exact (not_lt_of_ge (h.trans hTT)) ht.2
  · exact (h.trans_lt hScalar).not_ge hs.2.1

/-- The outside support tested on the actual residual wave, before adding
the original sixteen or seventeen clock particles. -/
def ResidualBound (c : Constants) (number energy frequencyCap : ℝ) (n : ℕ) (k : Shell n) : Prop :=
  (n : ℝ) ≤ number ∧ Body.energy c k ≤ energy ∧ ∀ i, frequency c (k i) ≤ frequencyCap

private theorem bounds_measurable (N E : ℝ) {ok : Component → ℝ → Prop}
    (h : ∀ a, MeasurableSet {f | ok a f}) (n : ℕ) (σ : Spins n) :
    MeasurableSet {k : Shell n | Bounds c N E ok n k σ} := by
  change MeasurableSet ({k : Shell n | (n : ℝ) ≤ N} ∩
    ({k | Body.energy c k ≤ E} ∩ {k | ∀ i, ok (σ i) (frequency c (k i))}))
  exact (measurableSet_le (measurable_const (a := (n : ℝ))) measurable_const).inter
    ((measurableSet_le ((energyOccupation c).measurable n).snd measurable_const).inter (by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => (h (σ i)).preimage
        (freq_measurable.comp (measurable_pi_apply i))))

private theorem noClock_measurable (R : ℝ) (σ : Component) :
    MeasurableSet {e | ¬ clockGroup R σ e} := by
  apply MeasurableSet.compl
  change MeasurableSet {e : ℝ | clockGroup R σ e}
  by_cases h : σ = sc
  · have he : {e | clockGroup R σ e} = Icc (R ^ (54 / 100 : ℝ)) (R ^ (56 / 100 : ℝ)) := by
      ext e
      simp [clockGroup, h]
    rw [he]
    exact measurableSet_Icc
  · have he : {e | clockGroup R σ e} = Ioi (R ^ (4 / 5 : ℝ)) := by
      ext e
      simp [clockGroup, h]
    rw [he]
    exact measurableSet_Ioi

private def boundsMask (c : Constants) (N E : ℝ) (ok : Component → ℝ → Prop)
    {n : ℕ} (u : Sector n) : Sector n :=
  fun k σ => if Bounds c N E ok n k σ then u k σ else 0

private theorem boundsMask_perm {N E : ℝ} {ok : Component → ℝ → Prop} {n : ℕ}
    (π : Equiv.Perm (Fin n)) (k : Shell n) (σ : Spins n) :
    Bounds c N E ok n (k ∘ π) (σ ∘ π) ↔ Bounds c N E ok n k σ := by
  have he := congrArg Prod.snd ((energyOccupation c).perm n π k)
  change Body.energy c (k ∘ π) = Body.energy c k at he
  unfold Bounds
  rw [he]
  simp only [Function.comp_apply, and_congr_right_iff]
  intro _ _
  exact (π.surjective.forall (p := fun i => ok (σ i) (frequency c (k i)))).symm

private theorem boundsMask_valid {N E : ℝ} {ok : Component → ℝ → Prop}
    (hm : ∀ σ, MeasurableSet {e | ok σ e})
    (hs : ∀ i j e, ok (tt i j) e ↔ ok (tt 0 0) e)
    {n : ℕ} {u : Sector n} (hu : SymmetricSector u) :
    SymmetricSector (boundsMask c N E ok u) := by
  refine ⟨fun σ => ?_, fun π => ?_, ?_⟩
  · exact (hu.1 σ).indicator (bounds_measurable N E hm n σ).nullMeasurableSet
  · filter_upwards [hu.2.1 π] with k hk σ
    simp only [boundsMask, boundsMask_perm π k σ, hk]
  · filter_upwards [hu.2.2] with k hk σ i
    have hh (l m : Axis) :
        Bounds c N E ok n k (Function.update σ i (tt l m)) ↔
          Bounds c N E ok n k (Function.update σ i (tt 0 0)) := by
      unfold Bounds
      simp only [and_congr_right_iff]
      intro _ _
      apply forall_congr'
      intro j
      by_cases hj : j = i
      · subst j
        simp only [Function.update_self, hs]
      · simp only [Function.update_of_ne hj]
    by_cases h : Bounds c N E ok n k (Function.update σ i (tt 0 0))
    · simpa only [Screen, boundsMask, hh, ite_eq_left h] using hk σ i
    · simp [Screen, boundsMask, hh, h]

private theorem boundsMask_bound {N E : ℝ} {ok : Component → ℝ → Prop}
    (hm : ∀ σ, MeasurableSet {e | ok σ e})
    (hs : ∀ i j e, ok (tt i j) e ↔ ok (tt 0 0) e)
    {n : ℕ} {u : Sector n} (hu : SymmetricSector u) :
    (sectorInner (boundsMask c N E ok u) (boundsMask c N E ok u)).re ≤
      (1 : ℝ)^2 * (sectorInner u u).re := by
  rw [one_pow, one_mul, QG.Scalar.Scattering.sectorInner_diag_re, QG.Scalar.Scattering.sectorInner_diag_re]
  apply integral_mono
  · exact integrable_finsetSum _ fun σ _ =>
      ((boundsMask_valid hm hs hu).1 σ).integrable_norm_pow (by decide)
  · exact integrable_finsetSum _ fun σ _ => (hu.1 σ).integrable_norm_pow (by decide)
  intro k
  exact Finset.sum_le_sum fun σ _ => by
    by_cases h : Bounds c N E ok n k σ <;> simp [boundsMask, h]

private theorem boundsMask_add (N E : ℝ) (ok : Component → ℝ → Prop) (n : ℕ) (u v : x.H.E) :
    boundsMask c N E ok (x.F.wave n (u + v)) =ᵐ[volume]
      boundsMask c N E ok (x.F.wave n u) + boundsMask c N E ok (x.F.wave n v) := by
  filter_upwards [(sectors x).wave_add n u v] with k hk
  funext σ
  by_cases h : Bounds c N E ok n k σ
  · simpa only [sectors, boundsMask, Pi.add_apply, h, ite_true] using congrFun hk σ
  · simp [boundsMask, h]

private theorem boundsMask_smul (N E : ℝ) (ok : Component → ℝ → Prop) (n : ℕ) (a : ℂ) (u : x.H.E) :
    boundsMask c N E ok (x.F.wave n (a • u)) =ᵐ[volume]
      a • boundsMask c N E ok (x.F.wave n u) := by
  filter_upwards [(sectors x).wave_smul n a u] with k hk
  funext σ
  by_cases h : Bounds c N E ok n k σ
  · simpa only [sectors, boundsMask, Pi.smul_apply, h, ite_true] using congrFun hk σ
  · simp [boundsMask, h]

private def boundsCut (x : Realized c) (N E : ℝ) {ok : Component → ℝ → Prop}
    (hm : ∀ σ, MeasurableSet {e | ok σ e})
    (hs : ∀ i j e, ok (tt i j) e ↔ ok (tt 0 0) e) : Op x.H :=
  QG.Scalar.Scattering.assembleFockOperator x.F (fun n u => boundsMask c N E ok (x.F.wave n u))
    (fun n u => boundsMask_valid hm hs (x.F.valid n u))
    (fun n u => boundsMask_bound hm hs (x.F.valid n u))
    (boundsMask_add N E ok) (boundsMask_smul N E ok) zero_le_one

private theorem boundsCut_fixed {N E : ℝ} {ok : Component → ℝ → Prop}
    (hm : ∀ σ, MeasurableSet {e | ok σ e}) (hs : ∀ i j e, ok (tt i j) e ↔ ok (tt 0 0) e)
    {v : x.H.E} :
    boundsCut x N E hm hs v = v ↔ PhysicalOrderedFeedProduct.Supported x N E ok v := by
  have hWave (n : ℕ) :
      x.F.wave n (boundsCut x N E hm hs v) =ᵐ[volume] boundsMask c N E ok (x.F.wave n v) :=
    QG.Scalar.Scattering.assembleFockOperator_wave x.F _ _ _ _ _ zero_le_one n v
  constructor
  · intro h n
    filter_upwards [hWave n] with k hk σ hn
    by_contra ht
    rw [h] at hk
    exact hn ((congrFun hk σ).trans (ite_eq_right ht))
  · intro h
    apply (sectors x).ext
    intro n
    filter_upwards [hWave n, h n] with k hk hK
    change x.F.wave n (boundsCut x N E hm hs v) k = x.F.wave n v k
    rw [hk]
    funext σ
    by_cases ht : Bounds c N E ok n k σ
    · exact ite_eq_left ht
    · exact (ite_eq_right ht).trans (not_ne_iff.mp (fun hn => ht (hK σ hn))).symm

private theorem noClock_tt (R : ℝ) (i j : Axis) (e : ℝ) :
    (¬ clockGroup R (tt i j) e) ↔ ¬ clockGroup R (tt 0 0) e := by
  simp [clockGroup, tt, sc]

private theorem low_cut {v : x.H.E} (h : BodyPlacement.LowRest x s v) :
    BodyPlacement.Supported x v (fun n k _ =>
      ResidualBound c (r s.1 ^ 4) (6 * r s.1) (r s.1 ^ (9 / 20 : ℝ)) n k) := by
  intro n
  filter_upwards [h n] with k hk σ hn
  exact ⟨(hk σ hn).1, (hk σ hn).2.1.2, (hk σ hn).2.2.2⟩

section Feed

variable {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {radius : Radius} {cal : Body.Calibration radius}
  {P : Opening B s} (G : Feed cal P)

private theorem low_field (z : Slot) (hl : mass s z.amount ≤ threshold s)
    (v : x.H.E) (g : Mat3) (e : PartnerFrame.Signs) (q : Four) :
    BodyPlacement.Supported x (fieldContinued G v g e z q) (fun n k _ =>
      ResidualBound c (r s.1 ^ 4) (6 * r s.1) (r s.1 ^ (9 / 20 : ℝ)) n k) := by
  let trav := QG.Canonical.BH.IdleLaw.travelling G v g e z
  have he : fieldContinued G v g e z q = restore x 0 q.2 (G.pack z (trav none q)) := by
    unfold QG.Canonical.BH.IdleLaw.fieldContinued
    congr 1
    rw [Fintype.sum_option]
    simp [Feed.place, PartnerWalk.legal, hl, not_lt_of_ge hl, trav]
  rw [he]
  apply PhysicalOrderedSameArmGram.restore_supported
  apply low_cut
  simpa only [ite_eq_right (not_lt_of_ge hl)] using G.cuts z (trav none q)

/-- All non-hard residual legs lie below these two apparatus thresholds.
The hard legs are scalar and lie strictly above the scalar band. -/
structure HighMargins (s : QG.ScalarModel.BH.IdleLaw.Setting) (R C m : ℝ) : Prop where
  softTT : max 2 (max (C * r s.1 ^ (2 / 5 : ℝ)) (C * r s.1 ^ (-9 / 10 : ℝ))) ≤ R ^ (4 / 5 : ℝ)
  softScalar : max 2 (max (C * r s.1 ^ (2 / 5 : ℝ)) (C * r s.1 ^ (-9 / 10 : ℝ))) < R ^ (54 / 100 : ℝ)
  hardScalar : R ^ (56 / 100 : ℝ) ≤ m / 25

/-- The high residual includes the filling, eight hard legs, up to seven
stored partner legs and the permitted travelling wave. -/
def highNumber (s : QG.ScalarModel.BH.IdleLaw.Setting) (C m : ℝ) :=
  C * m^2 + 8 + 7 + r s.1^4

/-- The filling and partner energy use their per-leg frequency ceilings.
The hard and travelling terms use their total energy bounds. -/
def highEnergy (s : QG.ScalarModel.BH.IdleLaw.Setting) (C m τ : ℝ) :=
  2 * (C*m^2) + (m + C*m^(-1+τ)) + 7 * (C * r s.1 ^ (2/5:ℝ)) + 6*r s.1

private theorem high_soft {R C m e : ℝ} (h : HighMargins s R C m)
    (he : e ≤ max 2 (max (C * r s.1 ^ (2 / 5 : ℝ)) (C * r s.1 ^ (-9 / 10 : ℝ))))
    (σ : Component) : ¬ clockGroup R σ e :=
  not_clock_of_below he h.softTT h.softScalar σ

private theorem high_filling {R C m τ : ℝ} (h : HighMargins s R C m)
    (hm : threshold s < m) {u : x.H.E} (hu : BodyPlacement.Filling x cal m τ C u) :
    PhysicalOrderedFeedProduct.Supported x (C*m^2) (2*(C*m^2))
      (fun σ f => ¬ clockGroup R σ f) u := by
  have hm₁ : 1 ≤ m := (Real.one_le_rpow (radius_one_le s) (by norm_num : (0 : ℝ) ≤ 9 / 10)).trans hm.le
  have ha := nearestScale_one_le hm₁
  intro n
  filter_upwards [hu.2.2 n] with k hk σ hn
  obtain ⟨hb, _, hN, _, _⟩ := hk σ hn
  have hLeg (i : Fin n) : frequency c (k i) ≤ 2 := by
    rcases hb i with hf | ⟨hf, _⟩
    · exact hf.2.trans ((Real.rpow_le_one_of_one_le_of_nonpos ha (by norm_num)).trans (by norm_num))
    · exact markerBand_le_two ha hf
  refine ⟨hN, ?_, fun i => high_soft h ((hLeg i).trans (le_max_left _ _)) (σ i)⟩
  unfold Body.energy
  calc
    _ ≤ ∑ _ : Fin n, (2 : ℝ) := Finset.sum_le_sum fun i _ => hLeg i
    _ = 2 * (n : ℝ) := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hN (by norm_num)

private theorem high_hard {R C m τ : ℝ} (h : HighMargins s R C m)
    {u : x.H.E} (hu : BodyPlacement.Hard x radius m τ C u) :
    PhysicalOrderedFeedProduct.Supported x 8 (m+C*m^(-1+τ))
      (fun σ f => ¬ clockGroup R σ f) u := by
  intro n
  by_cases hn : n = 8
  · subst n
    obtain ⟨_, _, _, g, _, _, hts, _, _, hrep⟩ := hu
    filter_upwards [hrep] with k hk σ hne
    have hg : k ∈ tsupport g := by
      by_contra h
      have hg0 : g k = 0 := not_not.mp fun hn => h (subset_closure hn)
      exact hne (by rw [hk]; simp [ReferenceShell.coefficient, hg0])
    have ha : ∀ j, σ j = sc := by
      by_contra h
      exact hne ((hk σ).trans (ite_eq_right h))
    have hEnergy := (le_abs_self (Body.energy c k-m)).trans
      ((le_add_of_nonneg_right (norm_nonneg _)).trans (hts k hg).2)
    refine ⟨le_rfl, by linarith only [hEnergy], ?_⟩
    intro i
    rintro (ht | hs)
    · exact ht.1 (ha i)
    · exact ((h.hardScalar.trans_lt ((hts k hg).1 i).1).not_ge hs.2.2)
  · filter_upwards [hu.2.2.1 n hn] with k hk σ hne
    exact (hne (congrFun hk σ)).elim

private theorem high_partner {R C m τ e : ℝ} (h : HighMargins s R C m)
    {u : x.H.E} (hu : BodyPlacement.Partner x s e m τ C u) :
    PhysicalOrderedFeedProduct.Supported x 7 (7 * (C * r s.1 ^ (2/5:ℝ)))
      (fun σ f => ¬ clockGroup R σ f) u := by
  intro n
  filter_upwards [hu.2.2.2 n] with k hk σ hn
  obtain ⟨hN, hLeg, _⟩ := hk σ hn
  have hE : Body.energy c k ≤ (n : ℝ) * (C * r s.1 ^ (2/5:ℝ)) := by
    unfold Body.energy
    calc
      _ ≤ ∑ _ : Fin n, C * r s.1 ^ (2/5:ℝ) := Finset.sum_le_sum fun i _ => (hLeg i).2.2
      _ = _ := by simp
  have hN' : (n : ℝ) ≤ 7 := by rcases hN with rfl | rfl <;> norm_num
  have hNonneg : 0 ≤ C * r s.1 ^ (2/5:ℝ) := by
    obtain (rfl | rfl) := hN
    · exact (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg (k 0))).trans (hLeg 0).2.2
    · exact (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg (k 0))).trans (hLeg 0).2.2
  exact ⟨hN', hE.trans (mul_le_mul_of_nonneg_right hN' hNonneg), fun i =>
    high_soft h (((hLeg i).2.2.trans (le_max_left _ _)).trans (le_max_right _ _)) (σ i)⟩

private theorem high_travel {R C m : ℝ} (h : HighMargins s R C m)
    {u : x.H.E} (hu : BodyPlacement.HighTravel x s C u) :
    PhysicalOrderedFeedProduct.Supported x (r s.1^4) (6*r s.1)
      (fun σ f => ¬ clockGroup R σ f) u := by
  intro n
  filter_upwards [hu n] with k hk σ hn
  obtain ⟨hN, hE, hLeg⟩ := hk σ hn
  exact ⟨hN, hE, fun i =>
    high_soft h (((hLeg i).trans (le_max_right _ _)).trans (le_max_right _ _)) (σ i)⟩

include G in
private theorem high_stored (a : Fin 2) {m : ℕ} (j : Fin (dimension P.d m))
    (hm : 0 < m) (hh : threshold s < mass s m) {R : ℝ}
    (h : HighMargins s R G.bodies.C (mass s m)) (l : P.partnerFrame.Index) (v : x.H.E) :
    PhysicalOrderedFeedProduct.Supported x (highNumber s G.bodies.C (mass s m))
      (highEnergy s G.bodies.C (mass s m) G.bodies.τ)
      (fun σ f => ¬ clockGroup R σ f) (G.stored (.resident a m j.val) l v) := by
  let L := G.bodies.large m hm hh
  let z := Slot.resident a m j.val
  have ht := G.cuts z v
  change (if threshold s < mass s m then _ else _) at ht
  rw [ite_eq_left hh] at ht
  obtain ⟨u, hU, hProdU⟩ := PhysicalOrderedFeedProduct.exists_product
    (high_filling h hh (L.filled j)) (high_hard h L.phased)
  obtain ⟨y, hY, hProdY⟩ := PhysicalOrderedFeedProduct.exists_product hU
    (high_partner h (G.partner.stored m hm hh l))
  apply PhysicalOrderedFeedProduct.product_support hY (high_travel h ht)
  intro f hf
  rw [(G.high a m j hm hh).2 l |>.2 v f hf, G.partner.product m hm hh j l f hf, hProdY f hf, hProdU f hf]

include G in
private theorem high_field (a : Fin 2) {m : ℕ} (j : Fin (dimension P.d m))
    (hm : 0 < m) (hh : threshold s < mass s m) {R : ℝ}
    (h : HighMargins s R G.bodies.C (mass s m))
    (v : x.H.E) (g : Mat3) (e : PartnerFrame.Signs) (q : Four) :
    PhysicalOrderedFeedProduct.Supported x (highNumber s G.bodies.C (mass s m))
      (highEnergy s G.bodies.C (mass s m) G.bodies.τ)
      (fun σ f => ¬ clockGroup R σ f) (fieldContinued G v g e (.resident a m j.val) q) := by
  unfold QG.Canonical.BH.IdleLaw.fieldContinued
  apply PhysicalOrderedSameArmGram.restore_supported
  apply PhysicalOrderedFeedProduct.supported_sum
  intro l _
  cases l with
  | none =>
    have hz : G.place (.resident a m j.val) none = 0 := by
      simp [Feed.place, PartnerWalk.legal, not_le_of_gt hh, Slot.amount]
    rw [hz, zero_apply]
    intro n
    filter_upwards [QG.Scalar.Fields.wave_zero (sectors x) n] with k hk σ hn
    exact (hn (congrFun hk σ)).elim
  | some l =>
    have he : G.place (.resident a m j.val) (some l) = G.stored (.resident a m j.val) l := by
      simp [Feed.place, PartnerWalk.legal, Slot.amount, hh]
    rw [he]
    exact high_stored G a j hm hh h l _

end Feed

private theorem eventually_scaled_power (C D a b : ℝ) (hD : 0 < D) (hab : a < b) :
    ∀ᶠ j : ℕ in atTop, C * r j ^ a < D * r j ^ b := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have h := ((tendsto_rpow_atTop (sub_pos.mpr hab)).comp hr).eventually_gt_atTop (C / D)
  filter_upwards [h] with j hj
  change C / D < r j ^ (b-a) at hj
  have hj' := (div_lt_iff₀ hD).mp hj
  have hrj : 0 < r j := by unfold r; positivity
  calc
    _ < (D * r j ^ (b-a)) * r j ^ a :=
      mul_lt_mul_of_pos_right (by simpa only [mul_comm] using hj') (Real.rpow_pos_of_pos hrj _)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hrj, sub_add_cancel]

/-- The scalar profile and the soft residual and hard scalar bands have
uniform margins on active dyads of sufficiently large radius. -/
theorem eventually_active_band_margins :
    ∀ᶠ j : ℕ in atTop, ∀ s : QG.ScalarModel.BH.IdleLaw.Setting, s.1 = j →
      ∀ R, QG.ScalarModel.BH.active R j →
      R ^ (54 / 100 : ℝ) ≤ r j ^ (11 / 20 : ℝ) ∧
      2 * r j ^ (11 / 20 : ℝ) ≤ R ^ (56 / 100 : ℝ) ∧
      r j ^ (9 / 20 : ℝ) ≤ R ^ (4 / 5 : ℝ) ∧
      r j ^ (9 / 20 : ℝ) < R ^ (54 / 100 : ℝ) ∧
      ∀ C m, Windows s C → threshold s < m → HighMargins s R C m := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hroot := ((tendsto_rpow_atTop (show 0 < (1 / 2 : ℝ) by norm_num)).comp hr).eventually_ge_atTop 2
  filter_upwards [hroot,
    eventually_scaled_power (4 ^ (54 / 100 : ℝ)) 1 (54 / 100) (11 / 20) (by norm_num) (by norm_num),
    eventually_scaled_power 2 ((1/4 : ℝ) ^ (56 / 100 : ℝ)) (11 / 20) (56 / 100) (by positivity) (by norm_num),
    eventually_scaled_power 1 ((1/4 : ℝ) ^ (4 / 5 : ℝ)) (9 / 20) (4 / 5) (by positivity) (by norm_num),
    eventually_scaled_power 1 ((1/4 : ℝ) ^ (54 / 100 : ℝ)) (9 / 20) (54 / 100) (by positivity) (by norm_num),
    eventually_scaled_power 1 ((1/4 : ℝ) ^ (4 / 5 : ℝ)) (1 / 2) (4 / 5) (by positivity) (by norm_num),
    eventually_scaled_power 1 ((1/4 : ℝ) ^ (54 / 100 : ℝ)) (1 / 2) (54 / 100) (by positivity) (by norm_num),
    eventually_scaled_power (4 ^ (56 / 100 : ℝ)) (1/25) (56 / 100) (9 / 10) (by norm_num) (by norm_num)]
    with j h2 hl hu hlt hls hht hhs hhh s hj R hR
  subst j
  have hUpper : R ≤ 4*r s.1 := by linarith only [hR.1]
  have hLower : (1/4 : ℝ)*r s.1 ≤ R := by linarith only [hR.2]
  have hr0 := (radius_pos s).le
  have hR0 : 0 ≤ R := (mul_nonneg (by norm_num) hr0).trans hLower
  have lower (e : ℝ) (he : 0 ≤ e) := Real.rpow_le_rpow (mul_nonneg (by norm_num) hr0) hLower he
  have upper (e : ℝ) (he : 0 ≤ e) := Real.rpow_le_rpow hR0 hUpper he
  refine ⟨(upper _ (by norm_num)).trans (by
      rw [Real.mul_rpow (by norm_num) hr0]
      simpa only [one_mul] using hl.le), ?_, ?_, ?_, ?_⟩
  · exact (by rw [Real.mul_rpow (by norm_num) hr0]; exact hu.le :
      _ ≤ ((1/4 : ℝ)*r s.1) ^ (56/100:ℝ)).trans
      (lower _ (by norm_num))
  · exact (by rw [Real.mul_rpow (by norm_num) hr0]; simpa only [one_mul] using hlt.le :
      _ ≤ ((1/4 : ℝ)*r s.1) ^ (4/5:ℝ)).trans (lower _ (by norm_num))
  · exact (by rw [Real.mul_rpow (by norm_num) hr0]; simpa only [one_mul] using hls :
      _ < ((1/4 : ℝ)*r s.1) ^ (54/100:ℝ)).trans_le (lower _ (by norm_num))
  · intro C m hW hm
    have hSoft : max 2 (max (C * r s.1 ^ (2/5:ℝ)) (C * r s.1 ^ (-9/10:ℝ))) ≤
        r s.1 ^ (1/2:ℝ) := by
      refine max_le h2 (max_le ?_ ?_)
      · have he : (1/10 + 2/5 : ℝ) = 1/2 := by norm_num
        simpa only [he] using mul_rpow_le (a := 2/5) hW
      · exact (mul_rpow_le hW).trans (Real.rpow_le_rpow_of_exponent_le (radius_one_le s)
          (by norm_num))
    refine ⟨hSoft.trans ((by rw [Real.mul_rpow (by norm_num) hr0]; simpa only [one_mul] using hht.le :
        _ ≤ ((1/4 : ℝ)*r s.1) ^ (4/5:ℝ)).trans (lower _ (by norm_num))),
      hSoft.trans_lt ((by rw [Real.mul_rpow (by norm_num) hr0]; simpa only [one_mul] using hhs :
        _ < ((1/4 : ℝ)*r s.1) ^ (54/100:ℝ)).trans_le (lower _ (by norm_num))), ?_⟩
    apply (upper _ (by norm_num)).trans
    rw [Real.mul_rpow (by norm_num) hr0]
    change r s.1 ^ (9/10:ℝ) < m at hm
    linarith only [hhh, hm]

/-- Ordinary descent supplies the mass bound on the reached discrete
levels when the initial entry obeys it. -/
theorem reached_mass_le {d : Mesh s} {F : Barrier} {g : Gates F d} {initial m : ℕ}
    (h : PartnerCode.Reached g initial m) (hSpacing : 0 ≤ spacing s) :
    mass s m ≤ mass s initial := by
  have hIndex : m ≤ initial := by
    induction h with
    | refl => exact le_rfl
    | tail _ h₁ ih =>
      obtain ⟨ν, _, rfl⟩ := h₁
      exact (Nat.sub_le _ _).trans ih
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hIndex) hSpacing

/-- On sufficiently large active dyads the apparatus pays the chart
window and both low caps. A high column has both caps under the stated
upper mass bound and the feed's body parameters. -/
theorem eventually_active_caps :
    ∀ᶠ j : ℕ in atTop, ∀ s : QG.ScalarModel.BH.IdleLaw.Setting, s.1 = j →
      s.2.1 ∈ Icc (0.45*r j) (2.1*r j) →
      ∀ R, QG.ScalarModel.BH.active R j →
      (clockWindow s ⊆ Icc (0 : ℝ) (R^5) ×ˢ {p : Space3 | ‖p‖ ≤ R^5}) ∧
      (17 + r j^4 ≤ R^5 ∧ 2 * reserve s + 6*r j ≤ R^5) ∧
      ∀ C m τ, Windows s C → 0 ≤ C → threshold s < m →
        m ≤ 2*s.2.1 → τ ≤ 1 →
        17 + highNumber s C m ≤ R^5 ∧ 2 * reserve s + highEnergy s C m τ ≤ R^5 := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [hr.eventually_ge_atTop (3*Real.exp 1),
    eventually_scaled_power 128 ((1/4 : ℝ)^5) 4 5 (by norm_num) (by norm_num)]
    with j hLog hPow s hj hScale R hActive
  subst j
  let rr := r s.1
  have hr0 : 0 < rr := radius_pos s
  have hr1 : 1 ≤ rr := radius_one_le s
  have hR : rr/4 ≤ R := by linarith only [hActive.2]
  have hRnon : 0 ≤ rr/4 := by positivity
  have hPay : 128 * rr^4 ≤ R^5 := by
    apply le_trans _ (pow_le_pow_left₀ hRnon hR 5)
    have hp : 128 * rr^4 < (1/4 : ℝ)^5 * rr^5 := by
      simpa only [Real.rpow_ofNat] using hPow
    convert hp.le using 1
    ring
  have hMassLog : Real.exp 1 ≤ s.2.1 := by
    have hLo : (0.45 : ℝ)*rr ≤ s.2.1 := hScale.1
    linarith only [hLog, hLo, Real.exp_pos 1]
  have hMassNonneg := (Real.exp_pos (1 : ℝ)).le.trans hMassLog
  have hLogOne : 1 ≤ Real.log s.2.1 := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hMassLog
  have hRes : reserve s ≤ 3*rr :=
    (div_le_self hMassNonneg (Real.one_le_sqrt.mpr hLogOne)).trans (by linarith only [hScale.2, hr0])
  have h14 : 1 ≤ rr^4 := one_le_pow₀ hr1
  have hR14 : rr ≤ rr^4 := by
    simpa only [pow_one] using pow_le_pow_right₀ hr1 (show 1 ≤ 4 by decide)
  have hR24 : rr^2 ≤ rr^4 := pow_le_pow_right₀ hr1 (by decide)
  have hR34 : rr^3 ≤ rr^4 := pow_le_pow_right₀ hr1 (by decide)
  have hResNonneg : 0 ≤ reserve s := div_nonneg hMassNonneg (Real.sqrt_nonneg _)
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · rintro p ⟨hp, hP⟩
    refine ⟨⟨(div_nonneg hResNonneg (by norm_num)).trans hp.1, ?_⟩, ?_⟩
    · exact hp.2.trans ((show 2*reserve s ≤ 128*rr^4 by
        linarith only [hRes, hR14, h14]).trans hPay)
    · have hPower : rr ^ (3/4:ℝ) ≤ rr := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num : (3/4:ℝ) ≤ 1)
      exact hP.trans (hPower.trans ((show rr ≤ 128*rr^4 by linarith only [hR14, h14]).trans hPay))
  · exact (show 17 + rr^4 ≤ 128*rr^4 by linarith only [h14]).trans hPay
  · exact (show 2*reserve s + 6*rr ≤ 128*rr^4 by linarith only [hRes, hR14, h14]).trans hPay
  · intro C m τ hW hC hm hUpper hτ
    have hm₁ : 1 ≤ m := (Real.one_le_rpow hr1 (by norm_num : (0 : ℝ) ≤ 9/10)).trans hm.le
    have hM : m ≤ 5*rr := by linarith only [hUpper, hScale.2, hr0]
    have hC' : C ≤ rr := hW.bodyBound.trans (by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num : (1/10:ℝ) ≤ 1))
    have hFilling : C*m^2 ≤ 25*rr^4 := by
      calc
        _ ≤ rr * (5*rr)^2 := mul_le_mul hC' (pow_le_pow_left₀ (zero_le_one.trans hm₁) hM 2)
          (sq_nonneg _) hr0.le
        _ = 25*rr^3 := by ring
        _ ≤ _ := by linarith only [hR34]
    have hHard : C*m^(-1+τ) ≤ rr :=
      (mul_le_of_le_one_right hC (Real.rpow_le_one_of_one_le_of_nonpos hm₁ (by linarith))).trans hC'
    have hPartner : C*rr^(2/5:ℝ) ≤ rr^2 := by
      have hPow : rr^(2/5:ℝ) ≤ rr := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num : (2/5:ℝ) ≤ 1)
      rw [pow_two]
      exact mul_le_mul hC' hPow (Real.rpow_nonneg hr0.le _) hr0.le
    unfold highNumber highEnergy
    change 17 + (C*m^2 + 8 + 7 + rr^4) ≤ R^5 ∧
      2*reserve s + (2*(C*m^2) + (m + C*m^(-1+τ)) + 7*(C*rr^(2/5:ℝ)) + 6*rr) ≤ R^5
    exact ⟨(show _ ≤ 128*rr^4 by linarith only [hFilling, h14]).trans hPay,
      (show _ ≤ 128*rr^4 by
        linarith only [hRes, hFilling, hM, hHard, hPartner, hR24, hR14, h14]).trans hPay⟩

section Signed

variable {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {radius : Radius} {cal : Body.Calibration radius}
  (A : Family B) (key : Live B) (G : Feed cal (A.table.atKey key)) (v : x.H.E)
  (hw : Windows key.val G.bodies.C)

local notation "coef" => (fun z => registeredStationaryCoefficient A key G z v)

/-- For low and departed slots the actual signed recoil coefficients retain
the three `LowRest` bounds, uniformly over all original incident vectors. -/
theorem low_coefficient (z : Slot) (hl : mass key.val z.amount ≤ threshold key.val) :
    ∀ᵐ q ∂polygonMeasure (A.table.atKey key).frame.μ,
      BodyPlacement.Supported x (coef z q) (fun n k _ =>
        ResidualBound c (r key.val.1 ^ 4) (6 * r key.val.1) (r key.val.1 ^ (9 / 20 : ℝ)) n k) := by
  let T := fun (_ : Component) (f : ℝ) => f ≤ r key.val.1 ^ (9 / 20 : ℝ)
  have hm : ∀ σ, MeasurableSet {f | T σ f} := fun _ => measurableSet_Iic
  have hs : ∀ i j f, T (tt i j) f ↔ T (tt 0 0) f := fun _ _ _ => Iff.rfl
  let cut := boundsCut x (r key.val.1 ^ 4) (6*r key.val.1) hm hs
  apply Filter.Eventually.mono (PhysicalOrderedSameArmGram.coefficient_fixed G cut
    (registeredStationaryCoefficient_identity A key G z v)
    (ae_of_all _ fun g e => ae_of_all _ fun q => (boundsCut_fixed hm hs).mpr (low_field G z hl v g e q)))
  exact fun _ h => (boundsCut_fixed hm hs).mp h

private theorem selected_residual (z : Slot) (N E : ℝ)
    (ok : Component → ℝ → Prop) (hmOk : ∀ σ, MeasurableSet {e | ok σ e})
    (hCoef : ∀ᵐ q ∂polygonMeasure (A.table.atKey key).frame.μ,
      BodyPlacement.Supported x (coef z q) (Bounds c N E ok))
    (n : ℕ) :
    ∀ᵐ b : PhysicalPolygonRead.Base × Shell n
      ∂(polygonMeasure (A.table.atKey key).frame.μ).prod volume,
      ∀ σ, (PhysicalPolygonJointWave.selectedRealized x).F.wave n (coef z b.1) b.2 σ ≠ 0 →
        Bounds c N E ok n b.2 σ := by
  apply ae_all_iff.mpr
  intro σ
  let g (b : PhysicalPolygonRead.Base × Shell n) :=
    (PhysicalPolygonJointWave.selectedRealized x).F.wave n (coef z b.1) b.2 σ
  let K := {b : PhysicalPolygonRead.Base × Shell n | Bounds c N E ok n b.2 σ}
  have hm : MeasurableSet K := (bounds_measurable N E hmOk n σ).preimage measurable_snd
  have hg := PhysicalPolygonJointWave.selectedRealized_joint x (Lp.memLp (coef z)) n σ
  have he : g =ᵐ[(polygonMeasure (A.table.atKey key).frame.μ).prod volume] K.indicator g := by
    apply ae_eq_prod_of_slices hg (hg.indicator hm)
    filter_upwards [hCoef] with q hq
    filter_upwards [hq n, PhysicalPolygonJointWave.selectedRealized_wave x n (coef z q)]
      with k hk hs
    by_cases h : Bounds c N E ok n k σ
    · exact (Set.indicator_of_mem (show (q,k) ∈ K from h) g).symm
    · rw [Set.indicator_of_notMem (show (q,k) ∉ K from h)]
      exact not_ne_iff.mp fun hn => h (hk σ (by simpa only [g, hs] using hn))
  filter_upwards [he] with b hb hn
  by_contra h
  exact hn (hb.trans (Set.indicator_of_notMem (show b ∉ K from h) g))

/-- Caps on the full Fock sample and an upper frequency bound on every
particle outside the opening chart's selector. -/
def FullSupport (c : Constants) (s : QG.ScalarModel.BH.IdleLaw.Setting) (N E : ℝ)
    (ok : Component → ℝ → Prop)
    (n : ℕ) (p : Shell n) (σ : Spins n) : Prop :=
  (n : ℝ) ≤ 17 + N ∧ Body.energy c p ≤ 2 * reserve s + E ∧
    ∀ i ∉ clockParticles c (r s.1) p σ, ok (σ i) (frequency c (p i))

private theorem full_perm {N E : ℝ} {ok : Component → ℝ → Prop} {n : ℕ} (π : Equiv.Perm (Fin n)) (p : Shell n)
    (σ : Spins n) (h : FullSupport c s N E ok n (p ∘ π) (σ ∘ π)) : FullSupport c s N E ok n p σ := by
  have hE := congrArg Prod.snd ((energyOccupation c).perm n π p)
  change Body.energy c (p ∘ π) = Body.energy c p at hE
  exact ⟨h.1, hE ▸ h.2.1, fun i hi => by
    have hin : π.symm i ∉ clockParticles c (r s.1) (p ∘ π) (σ ∘ π) := by
      intro hj
      exact hi (mem_clock.mpr (by simpa only [Function.comp_apply, π.apply_symm_apply]
        using (mem_clock.mp hj)))
    simpa only [Function.comp_apply, π.apply_symm_apply] using h.2.2 (π.symm i) hin⟩

private theorem ordered_full {μ : Measure Mat3} {shape : Shape41 → Order}
    (C : Chart s μ shape) (odd : Bool) (n : ℕ) {p : Shell (16 + scalarCount odd + n)}
    {σ : Spins (16 + scalarCount odd + n)} (h : Admitted C c odd n p σ)
    {N E : ℝ} {ok : Component → ℝ → Prop}
    (hRest : Bounds c N E ok n (orderedRow C c odd n p).2 (tail σ))
    (hDomain : (orderedRow C c odd n p).1 ∈ C.domain odd) :
    FullSupport c s N E ok (16 + scalarCount odd + n) p σ := by
  have hc := congrArg Prod.fst (ordered_charge C odd n h)
  change carrierE c (r s.1) p σ = (orderedRow C c odd n p).1.energy at hc
  have hEnergy : Body.energy c p =
      carrierE c (r s.1) p σ + Body.energy c (orderedRow C c odd n p).2 := by
    unfold Body.energy carrierE
    rw [h.clock, prefixClock, Finset.sum_map, Fin.sum_univ_add]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · have hcc : (scalarCount odd : ℝ) ≤ 1 := by cases odd <;> norm_num [scalarCount]
    push_cast
    linarith only [hcc, hRest.1]
  · rw [hEnergy, hc]
    exact add_le_add (C.regular odd _ hDomain).2.1.2 hRest.2.1
  · intro i hi
    refine Fin.addCases (fun j hNot => ?_) (fun j _ => ?_) i hi
    · exact (hNot (h.clock.symm ▸ Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)).elim
    · exact hRest.2.2 j

include hw in
private theorem branch_full (z : Slot) (odd : Bool) (n : ℕ) (N E : ℝ)
    (ok : Component → ℝ → Prop) (hmOk : ∀ σ, MeasurableSet {e | ok σ e})
    (hCoef : ∀ᵐ q ∂polygonMeasure (A.table.atKey key).frame.μ,
      BodyPlacement.Supported x (coef z q) (Bounds c N E ok)) :
    let P := A.table.atKey key
    ∀ᵐ p : Shell (16 + scalarCount odd + n) ∂volume, ∀ σ,
      branch P.polygonChart (PhysicalPolygonJointWave.selectedRealized x)
        z (sectionOf P) odd (coef z) n p σ ≠ 0 →
      FullSupport c key.val N E ok (16 + scalarCount odd + n) p σ := by
  let P := A.table.atKey key
  let C := P.polygonChart
  let X := PhysicalPolygonJointWave.selectedRealized x
  let raw : Sector (16 + scalarCount odd + n) := fun p σ =>
    orderedRaw C c odd n (polygonCoefficient C c odd n (x := X) z (coef z) σ) p
  have hRaw : ∀ᵐ p ∂volume, ∀ σ, raw p σ ≠ 0 →
      FullSupport c key.val N E ok (16 + scalarCount odd + n) p σ := by
    have hPull := orderedRow_pull (P := P) odd n
      (QG.Scalar.Integration.registeredStationaryJacobian_measurable A key odd)
      (selected_residual A key G v z N E ok hmOk hCoef n)
    filter_upwards [hPull, (stationaryOrdered A key G v hw z odd n).support] with p hp ha σ hn
    have hi : p ∈ orderedImage C c odd n := by
      by_contra hOutside
      exact hn (by simp [raw, orderedRaw, hOutside])
    obtain ⟨hDomain, hRest⟩ := hp hi
    have hNonzero : X.F.wave n (coef z (coordinatesOnly (orderedRow C c odd n p).1))
        (orderedRow C c odd n p).2 (tail σ) ≠ 0 := by
      intro hz
      apply hn
      change orderedRaw C c odd n (polygonCoefficient C c odd n (x := X) z (coef z) σ) p = 0
      rw [orderedRaw, ite_eq_left hi]
      let q := orderedRow C c odd n p
      have he := polygonCoefficient_product C (x := X) odd n z (coef z) q.1 q.2 σ
      have h0 : polygonCoefficient C c odd n (x := X) z (coef z) σ q = 0 :=
        he.trans (by rw [hz, mul_zero, ite_self])
      exact mul_eq_zero.mpr (Or.inr h0)
    exact ordered_full C odd n (ha σ hn) (hRest _ hNonzero) hDomain
  have hPerm := ae_all_iff.mpr (fun π : Equiv.Perm (Fin (16 + scalarCount odd + n)) =>
    (QG.Boson.shell_perm_preserving π).quasiMeasurePreserving.ae hRaw)
  filter_upwards [hPerm] with p hp σ hBranch
  change symmetricCarrier raw p σ ≠ 0 at hBranch
  obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Fin (16 + scalarCount odd + n)), raw (p ∘ π) (σ ∘ π) ≠ 0 := by
    by_contra hzero
    push Not at hzero
    exact hBranch (by simp [symmetricCarrier, symmetrize, hzero])
  exact full_perm π p σ (hp π (σ ∘ π) hπ)

private theorem shifted_full {N E : ℝ} {ok : Component → ℝ → Prop} {d : ℕ} {u : (n : ℕ) → Sector (d + n)}
    (h : ∀ n, ∀ᵐ p ∂volume, ∀ σ, u n p σ ≠ 0 → FullSupport c s N E ok (d + n) p σ)
    (m : ℕ) :
    ∀ᵐ p ∂volume, ∀ σ, shiftedSectors u m p σ ≠ 0 → FullSupport c s N E ok m p σ := by
  unfold shiftedSectors
  split_ifs with hd
  · have transport (k m : ℕ) (e : k = m) (u' : Sector k)
        (h' : ∀ᵐ p ∂volume, ∀ σ, u' p σ ≠ 0 → FullSupport c s N E ok k p σ) :
        ∀ᵐ p ∂volume, ∀ σ, (cast (congrArg Sector e) u') p σ ≠ 0 →
          FullSupport c s N E ok m p σ := by
      subst m
      exact h'
    exact transport _ _ (Nat.add_sub_of_le hd) _ (h (m - d))
  · simp

/-- Bounds on the original signed recoil coefficients lift to the actual
symmetrized Fock column, with the chart's energy and particle count added. -/
theorem literalColumn_of_residualSupport (z : Slot) (N E : ℝ)
    (ok : Component → ℝ → Prop) (hmOk : ∀ σ, MeasurableSet {e | ok σ e})
    (hCoef : ∀ᵐ q ∂polygonMeasure (A.table.atKey key).frame.μ,
      BodyPlacement.Supported x (coef z q) (Bounds c N E ok))
    (m : ℕ) :
    ∀ᵐ p : Shell m ∂volume, ∀ σ, x.F.wave m (literalColumn A key G v hw z) p σ ≠ 0 →
      FullSupport c key.val N E ok m p σ := by
  let P := A.table.atKey key
  let X := PhysicalPolygonJointWave.selectedRealized x
  have hs (odd : Bool) := shifted_full
    (u := branch P.polygonChart X z (sectionOf P) odd (coef z))
    (branch_full A key G v hw z odd · N E ok hmOk hCoef) m
  filter_upwards [literalColumn_wave A key G v hw z m, hs false, hs true] with p hp he ho σ hn
  have h := congrFun hp σ
  change x.F.wave m (literalColumn A key G v hw z) p σ =
    shiftedSectors (branch P.polygonChart X z (sectionOf P) false (coef z)) m p σ +
    shiftedSectors (branch P.polygonChart X z (sectionOf P) true (coef z)) m p σ at h
  rw [h] at hn
  by_cases he0 : shiftedSectors (branch P.polygonChart X z (sectionOf P) false (coef z)) m p σ = 0
  · exact ho σ (fun ht0 => hn (by rw [he0, ht0, add_zero]))
  · exact he σ he0

abbrev FullBound (c : Constants) (s : QG.ScalarModel.BH.IdleLaw.Setting) (N E W : ℝ)
    (n : ℕ) (p : Shell n) (σ : Spins n) : Prop :=
  FullSupport c s N E (fun _ f => f ≤ W) n p σ

/-- Every nonzero original low or departed column sample obeys these
total number and energy bounds and this residual frequency bound. -/
theorem literalColumn_low_bounds (z : Slot) (hl : mass key.val z.amount ≤ threshold key.val)
    (m : ℕ) :
    ∀ᵐ p : Shell m ∂volume, ∀ σ, x.F.wave m (literalColumn A key G v hw z) p σ ≠ 0 →
      FullBound c key.val (r key.val.1 ^ 4) (6 * r key.val.1) (r key.val.1 ^ (9 / 20 : ℝ)) m p σ :=
  literalColumn_of_residualSupport A key G v hw z _ _ _
    (fun _ => measurableSet_Iic) (low_coefficient A key G v z hl) m

theorem departed_is_low (a : Fin 3) (date : Option ℕ) :
    mass s (Slot.departed a date).amount ≤ threshold s := by
  simp only [Slot.amount, QG.ScalarModel.BH.IdleLaw.mass, Nat.cast_zero, zero_mul, threshold]
  exact Real.rpow_nonneg (radius_pos s).le _

/-- Apparatus membership for the original low and departed columns after
the explicit scale comparisons and the selected TT retention test. -/
theorem literalColumn_low_detector (z : Slot) (R : ℝ) (hl : mass key.val z.amount ≤ threshold key.val)
    (hWindow : clockWindow key.val ⊆ Icc (0 : ℝ) (R ^ 5) ×ˢ {p : Space3 | ‖p‖ ≤ R ^ 5})
    (hN : 17 + r key.val.1 ^ 4 ≤ R ^ 5)
    (hE : 2 * reserve key.val + 6 * r key.val.1 ≤ R ^ 5)
    (hScalarLower : R ^ (54 / 100 : ℝ) ≤ r key.val.1 ^ (11 / 20 : ℝ))
    (hScalarUpper : 2 * r key.val.1 ^ (11 / 20 : ℝ) ≤ R ^ (56 / 100 : ℝ))
    (hRestTT : r key.val.1 ^ (9 / 20 : ℝ) ≤ R ^ (4 / 5 : ℝ))
    (hRestScalar : r key.val.1 ^ (9 / 20 : ℝ) < R ^ (54 / 100 : ℝ))
    (hRetain : ∀ n, ∀ᵐ p : Shell n ∂volume, ∀ σ,
      x.F.wave n (literalColumn A key G v hw z) p σ ≠ 0 →
        ∀ i ∈ clockParticles c (r key.val.1) p σ, σ i ≠ sc →
          R ^ (4 / 5 : ℝ) < frequency c (p i)) :
    QG.Canonical.BH.IdleLaw.detector R key (literalColumn A key G v hw z) := by
  apply (literalColumn_detector_iff A key G v hw z R hWindow).mpr
  intro n
  filter_upwards [literalColumn_low_bounds A key G v hw z hl n,
    literalColumn_occupied A key G v hw z n, hRetain n] with p hb ho hr σ hp
  obtain ⟨hn, he, hTail⟩ := hb σ hp
  exact ⟨hn.trans hN, he.trans hE, occupied_selector_of_margins (ho σ hp)
    hScalarLower hScalarUpper (hr σ hp) (fun i hi =>
      not_clock_of_below (hTail i hi) hRestTT hRestScalar (σ i))⟩

/-- The signed high-resident recoil coefficients have the additive
number and energy bounds of the four literal factors and exclude the
apparatus selector on every remaining leg. -/
theorem high_coefficient (a : Fin 2) {m : ℕ} (j : Fin (dimension (A.table.atKey key).d m))
    (hm : 0 < m) (hh : threshold key.val < mass key.val m) {R : ℝ}
    (h : HighMargins key.val R G.bodies.C (mass key.val m)) :
    ∀ᵐ q ∂polygonMeasure (A.table.atKey key).frame.μ,
      PhysicalOrderedFeedProduct.Supported x (highNumber key.val G.bodies.C (mass key.val m))
        (highEnergy key.val G.bodies.C (mass key.val m) G.bodies.τ)
        (fun σ f => ¬ clockGroup R σ f) (coef (.resident a m j.val) q) := by
  let cut := boundsCut x (highNumber key.val G.bodies.C (mass key.val m))
    (highEnergy key.val G.bodies.C (mass key.val m) G.bodies.τ)
    (noClock_measurable R) (noClock_tt R)
  apply Filter.Eventually.mono (PhysicalOrderedSameArmGram.coefficient_fixed G cut
    (registeredStationaryCoefficient_identity A key G (.resident a m j.val) v)
    (ae_of_all _ fun g e => ae_of_all _ fun q =>
      (boundsCut_fixed (noClock_measurable R) (noClock_tt R)).mpr (high_field G a j hm hh h v g e q)))
  exact fun _ hFix => (boundsCut_fixed (noClock_measurable R) (noClock_tt R)).mp hFix

/-- The actual high-resident Fock column satisfies the stated additive caps,
including the inserted clock, and every original residual leg is excluded
from the apparatus selector under the band comparisons. -/
theorem literalColumn_high_bounds (a : Fin 2) {m : ℕ} (j : Fin (dimension (A.table.atKey key).d m))
    (hm : 0 < m) (hh : threshold key.val < mass key.val m) {R : ℝ}
    (h : HighMargins key.val R G.bodies.C (mass key.val m)) (n : ℕ) :
    ∀ᵐ p : Shell n ∂volume, ∀ σ,
      x.F.wave n (literalColumn A key G v hw (.resident a m j.val)) p σ ≠ 0 →
        FullSupport c key.val (highNumber key.val G.bodies.C (mass key.val m))
          (highEnergy key.val G.bodies.C (mass key.val m) G.bodies.τ)
          (fun σ f => ¬ clockGroup R σ f) n p σ :=
  literalColumn_of_residualSupport A key G v hw _ _ _ _
    (noClock_measurable R) (high_coefficient A key G v a j hm hh h) n

private theorem highMargins_at_opening {s' : QG.ScalarModel.BH.IdleLaw.Setting} {C m : ℝ}
    (h : Windows s' C) (hm : threshold s' < m) :
    HighMargins s' (r s'.1) C m := by
  have hr := radius_pos s'
  have hr1 := radius_one_le s'
  have hr' : 1 < r s'.1 := Windows.radius_lt h
  have hp := Real.rpow_lt_rpow_of_exponent_lt hr' (show (1/2 : ℝ) < 54/100 by norm_num)
  have hPartner : C * r s'.1 ^ (2/5:ℝ) ≤ r s'.1 ^ (1/2:ℝ) := by
    have he : (1/10 + 2/5 : ℝ) = 1/2 := by norm_num
    simpa only [he] using mul_rpow_le (a := 2/5) h
  have hTravel : C * r s'.1 ^ (-9/10:ℝ) ≤ r s'.1 ^ (1/2:ℝ) :=
    (mul_rpow_le h).trans (Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num))
  have hSoft := max_lt h.scalarFloor (max_lt (hPartner.trans_lt hp) (hTravel.trans_lt hp))
  refine ⟨hSoft.le.trans (Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)), hSoft, ?_⟩
  have hh := mul_le_mul_of_nonneg_left h.hardFloor (Real.rpow_nonneg hr.le (56/100))
  have he : r s'.1 ^ (56/100:ℝ) * r s'.1 ^ (17/50:ℝ) = threshold s' := by
    rw [← Real.rpow_add hr, threshold]
    congr 1
    norm_num
  rw [he] at hh
  linarith only [hh,hm]

/-- Total number and energy of a high column obey the additive bounds
independently of the apparatus radius. -/
theorem literalColumn_high_caps (a : Fin 2) {m : ℕ} (j : Fin (dimension (A.table.atKey key).d m))
    (hm : 0 < m) (hh : threshold key.val < mass key.val m) (n : ℕ) :
    ∀ᵐ p : Shell n ∂volume, ∀ σ,
      x.F.wave n (literalColumn A key G v hw (.resident a m j.val)) p σ ≠ 0 →
        (n : ℝ) ≤ 17 + highNumber key.val G.bodies.C (mass key.val m) ∧
        Body.energy c p ≤ 2 * reserve key.val + highEnergy key.val G.bodies.C (mass key.val m) G.bodies.τ := by
  filter_upwards [literalColumn_high_bounds A key G v hw a j hm hh (highMargins_at_opening hw hh) n]
    with p hp σ hn
  exact ⟨(hp σ hn).1, (hp σ hn).2.1⟩

/-- The high-resident detector comparison keeps the numerical reached-level
caps and the clock-prefix retention requirements explicit. -/
theorem literalColumn_high_detector
    (a : Fin 2) {m : ℕ} (j : Fin (dimension (A.table.atKey key).d m))
    (hm : 0 < m) (hh : threshold key.val < mass key.val m) (R : ℝ)
    (h : HighMargins key.val R G.bodies.C (mass key.val m))
    (hWindow : clockWindow key.val ⊆ Icc (0 : ℝ) (R ^ 5) ×ˢ {p : Space3 | ‖p‖ ≤ R ^ 5})
    (hN : 17 + highNumber key.val G.bodies.C (mass key.val m) ≤ R ^ 5)
    (hE : 2 * reserve key.val +
      highEnergy key.val G.bodies.C (mass key.val m) G.bodies.τ ≤ R ^ 5)
    (hScalarLower : R ^ (54 / 100 : ℝ) ≤ r key.val.1 ^ (11 / 20 : ℝ))
    (hScalarUpper : 2 * r key.val.1 ^ (11 / 20 : ℝ) ≤ R ^ (56 / 100 : ℝ))
    (hRetain : ∀ n, ∀ᵐ p : Shell n ∂volume, ∀ σ,
      x.F.wave n (literalColumn A key G v hw (.resident a m j.val)) p σ ≠ 0 →
        ∀ i ∈ clockParticles c (r key.val.1) p σ, σ i ≠ sc →
          R ^ (4 / 5 : ℝ) < frequency c (p i)) :
    QG.Canonical.BH.IdleLaw.detector R key (literalColumn A key G v hw (.resident a m j.val)) := by
  apply (literalColumn_detector_iff A key G v hw _ R hWindow).mpr
  intro n
  filter_upwards [literalColumn_high_bounds A key G v hw a j hm hh h n,
    literalColumn_occupied A key G v hw (.resident a m j.val) n, hRetain n] with p hb ho hr σ hp
  obtain ⟨hn, he, hTail⟩ := hb σ hp
  exact ⟨hn.trans hN, he.trans hE, occupied_selector_of_margins (ho σ hp)
    hScalarLower hScalarUpper (hr σ hp) hTail⟩

end Signed

end QG.Scalar.Microscopic.PhysicalOrderedDetector
