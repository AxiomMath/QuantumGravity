import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialChangedLegFree
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialActiveSpinMomentum
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialChangedLegRow

/-! The normalized labelled compression intertwines Borel cuts of the
physical total spatial charge, with both spectator lists included. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set QG.Recognition
open scoped InnerProductSpace Classical

namespace QG.Scalar.Scattering
open ScalarModel
open private ae_trialAnnularAppend trialAnnularInput_ae_all
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularFockInput
open private spectatorChart spectatorChart_preserving annularSpectator_restrict
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularCarrier
open private changedLegAppend changedLegAppend_preserving changedLegChart changedLegChart_preserving
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialChangedLegCarrier
open private trialAnnularChangedLegMap compressRow
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialChangedLegRow
open private trialProductMomentum from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorConservation

variable {c : Constants} (x : Realized c) {V : Set Space3} (hV : MeasurableSet V)
section ShellDecision

variable (Q : Op x.H) (D : ∀ n, Set (Shell n))
    (hD : ∀ n v, x.F.wave n (Q v) =ᵐ[volume]
      fun k => if k ∈ D n then x.F.wave n v k else 0)

include hD in
private theorem trialAnnularLabelledInput_decision_ae (p q : ℕ) (v : x.H.E) :
    let f := trialAnnularFockLabelledInput x.F hV p q
    ∀ᵐ z ∂trialAnnularMeasure V p q, ∀ e,
      f (Q v) z e =
        if (Fin.append z.1 z.2) ∈ D (p+q) then f v z e else 0 := by
  have he := ae_trialAnnularAppend hV p q (hD (p+q) v)
  dsimp only
  simp only [trialAnnularFockLabelledInput_apply]
  filter_upwards [trialAnnularInput_ae_all (V := V) x.F p q (Q v),
    trialAnnularInput_ae_all (V := V) x.F p q v, he] with z h₁ h₂ h₃ e
  rw [h₁, h₂]
  change x.F.wave (p+q) (Q v) (Fin.append z.1 z.2) =
    (if (Fin.append z.1 z.2) ∈ D (p+q)
      then x.F.wave (p+q) v (Fin.append z.1 z.2) else 0) at h₃
  by_cases hz : (Fin.append z.1 z.2) ∈ D (p+q)
  · simp only [trialAnnularRestrict, h₃, ite_eq_left hz]
  · simp only [trialAnnularRestrict, h₃, ite_eq_right hz, Pi.zero_apply, mul_zero]

include hD in
private theorem trialAnnularCartesianInput_decision_ae (p q : ℕ) (v : x.H.E) :
    let f := fun u : x.H.E =>
      trialAnnularCarrier hV p q (trialAnnularFockLabelledInput x.F hV p q u)
    ∀ᵐ z ∂(trialAnnularSpectators V q).prod (volume : Measure (Shell p)), ∀ d,
      f (Q v) z d =
        if (Fin.append z.2 z.1.1) ∈ D (p+q) then f v z d else 0 := by
  have hA : MeasurableSet (Prod.snd ⁻¹' trialLegSet V p : Set ((Shell q × Spins q) × Shell p)) :=
    measurable_snd (trialLegSet_measurable hV p)
  let u' := trialAnnularFockLabelledInput x.F hV p q (Q v)
  let u := trialAnnularFockLabelledInput x.F hV p q v
  have he := ((quasiMeasurePreserving_fst (ν := (count : Measure (Spins q)))).comp
      (spectatorChart_preserving V p q).quasiMeasurePreserving).ae
    (trialAnnularLabelledInput_decision_ae x hV Q D hD p q v)
  have he' : ∀ᵐ z ∂((trialAnnularSpectators V q).prod (volume : Measure (Shell p))).restrict
      (Prod.snd ⁻¹' trialLegSet V p), ∀ d : Spins p,
      u' (z.2,z.1.1) (d,z.1.2) =
        if (Fin.append z.2 z.1.1) ∈ D (p+q) then u (z.2,z.1.1) (d,z.1.2) else 0 := by
    rw [annularSpectator_restrict V p q]
    filter_upwards [he] with z hz d
    exact hz (d,z.1.2)
  dsimp only
  filter_upwards [trialAnnularCarrier_ae_eq hV p q u', trialAnnularCarrier_ae_eq hV p q u,
      (ae_restrict_iff' hA).mp he'] with z hz' hz hez d
  rw [hz' d, hz d]
  by_cases hzA : z ∈ Prod.snd ⁻¹' trialLegSet V p
  · rw [indicator_of_mem hzA, indicator_of_mem hzA]
    exact hez hzA d
  · simp only [indicator_of_notMem hzA, ite_self]

private abbrev TrialChangedSpectators (s d : ℕ) := ((Shell d × Spins d) × Shell s) × Spins s

include hD in
/-- A shell decision acts by its original indicator after both spectator
lists and the changed legs are separated on the physical measure. -/
theorem trialAnnularChangedLegInput_decision_ae (s d j : ℕ) (v : x.H.E) :
    let τ := trialAnnularSpectators V d
    let f := fun u : x.H.E => trialAnnularChangedLegMap s d hV j
      (trialAnnularFockLabelledInput x.F hV (s+j) d u)
    ∀ᵐ z ∂(trialChangedLegSpectators τ s).prod (volume : Measure (Shell j)),
      f (Q v) z = if (Fin.append (Fin.append z.1.1.2 z.2) z.1.1.1.1) ∈ D (s+j+d)
        then f v z else 0 := by
  let τ := trialAnnularSpectators V d
  let u := fun w : x.H.E => trialAnnularCarrier hV (s+j) d (trialAnnularFockLabelledInput x.F hV (s+j) d w)
  let a := changedLegAppend (S := Shell d × Spins d) s j
  let b := changedLegChart (S := Shell d × Spins d) s j
  have ha := (changedLegAppend_preserving τ s j).quasiMeasurePreserving
  have hb := (changedLegChart_preserving τ s j).quasiMeasurePreserving
  have hfst := quasiMeasurePreserving_fst
    (μ := τ.prod ((volume : Measure (Shell s)).prod (volume : Measure (Shell j))))
    (ν := (count : Measure (Spins s)))
  have he := (ha.comp (hfst.comp hb)).ae (trialAnnularCartesianInput_decision_ae x hV Q D hD (s+j) d v)
  dsimp only
  filter_upwards [trialChangedLegCarrier_ae_eq τ s j (u (Q v)),
    trialChangedLegCarrier_ae_eq τ s j (u v), he] with z hz' hz h
  change trialChangedLegCarrier τ s j (u (Q v)) z =
    if (Fin.append (Fin.append z.1.1.2 z.2) z.1.1.1.1) ∈ D (s+j+d) then
      trialChangedLegCarrier τ s j (u v) z else 0
  have hc (e : Spins j) : u (Q v) (z.1.1.1, Fin.append z.1.1.2 z.2) (Fin.append z.1.2 e) =
      if (Fin.append (Fin.append z.1.1.2 z.2) z.1.1.1.1) ∈ D (s+j+d) then
        u v (z.1.1.1, Fin.append z.1.1.2 z.2) (Fin.append z.1.2 e) else 0 := by
    have he := h (Fin.append z.1.2 e)
    change u (Q v) (z.1.1.1, trialAnnularAppend s j (z.1.1.2,z.2)) (Fin.append z.1.2 e) =
      if (Fin.append (trialAnnularAppend s j (z.1.1.2,z.2)) z.1.1.1.1) ∈ D (s+j+d) then
        u v (z.1.1.1, trialAnnularAppend s j (z.1.1.2,z.2)) (Fin.append z.1.2 e) else 0 at he
    simpa only [trialAnnularAppend_apply] using he
  by_cases hzD : (Fin.append (Fin.append z.1.1.2 z.2) z.1.1.1.1) ∈ D (s+j+d)
  · rw [ite_eq_left hzD]
    ext e
    rw [hz' e, hz e, hc e, ite_eq_left hzD]
  · rw [ite_eq_right hzD]
    ext e
    rw [hz' e, hc e, ite_eq_right hzD, PiLp.zero_apply]

end ShellDecision

variable {D : Set Four} (hD : MeasurableSet D)

include hD in
/-- The labels before and after peeling the changed legs retain the
same full four-charge event on the physical measure. -/
theorem trialAnnularChangedLegInput_charge_ae (s d j : ℕ) (v : x.H.E) :
    let τ := trialAnnularSpectators V d
    let f := fun u : x.H.E => trialAnnularChangedLegMap s d hV j
      (trialAnnularFockLabelledInput x.F hV (s+j) d u)
    ∀ᵐ z ∂(trialChangedLegSpectators τ s).prod (volume : Measure (Shell j)),
      f (x.F.charge.P D v) z =
        if freeTotal c.hbar (Fin.append (Fin.append z.1.1.2 z.2) z.1.1.1.1) ∈ D then
          f v z else 0 :=
  trialAnnularChangedLegInput_decision_ae x hV (x.F.charge.P D)
    (fun _ => fun k => freeTotal c.hbar k ∈ D) (x.F.particles D hD) s d j v

variable {B : Set Space3} (hB : MeasurableSet B)

local notation "P" => x.F.charge.P (Prod.snd ⁻¹' B)

private def trialFullSpatialEvent (s d : ℕ) : Set (TrialChangedSpectators s d × Space3) :=
  {y | (freeTotal c.hbar y.1.1.1.1).2 + (freeTotal c.hbar y.1.1.2).2 + y.2 ∈ B}

private theorem trialChangedLegSpatial (c : Constants) {s d j : ℕ}
    (k : Shell s) (l : Shell j) (u : Shell d) :
    (freeTotal c.hbar (Fin.append (Fin.append k l) u)).2 =
      (freeTotal c.hbar u).2 + (freeTotal c.hbar k).2 + (freeTotal c.hbar l).2 := by
  simp only [Boson.freeTotal_space, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  abel

include hB in
/-- On the changed-leg carrier the original charge projector is the
indicator of the full spatial event, with unchanged momenta fixed. -/
theorem trialAnnularChangedLegInput_spatial_ae (s d j : ℕ) (v : x.H.E) :
    let τ := trialAnnularSpectators V d
    let f := fun u : x.H.E => trialAnnularChangedLegMap s d hV j
      (trialAnnularFockLabelledInput x.F hV (s+j) d u)
    (f (P v) : _ → _) =ᵐ[(trialChangedLegSpectators τ s).prod (volume : Measure (Shell j))]
      (trialProductMomentum c j ⁻¹' trialFullSpatialEvent (B := B) (c := c) s d).indicator (f v) := by
  filter_upwards [trialAnnularChangedLegInput_charge_ae x hV (measurable_snd hB) s d j v]
    with z hz
  have hi : z ∈ trialProductMomentum c j ⁻¹' trialFullSpatialEvent (B := B) (c := c) s d ↔
      freeTotal c.hbar (Fin.append (Fin.append z.1.1.2 z.2) z.1.1.1.1) ∈ Prod.snd ⁻¹' B := by
    change (freeTotal c.hbar z.1.1.1.1).2 + (freeTotal c.hbar z.1.1.2).2 +
      (freeTotal c.hbar z.2).2 ∈ B ↔
      (freeTotal c.hbar (Fin.append (Fin.append z.1.1.2 z.2) z.1.1.1.1)).2 ∈ B
    rw [trialChangedLegSpatial]
  rw [hz, ← hi]
  rfl

variable {m n : ℕ} {R C : ℝ}
variable {K : Spins (m+1) → Spins (n+2) → Shell (m+1) × Shell (n+2) → ℂ}
variable (hR : 0 ≤ R) (hmK : ∀ a b, Measurable (K a b)) (hC : ∀ a b z, ‖K a b z‖ ≤ C)
variable (hK : ∀ a b {z}, K a b z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))

set_option maxHeartbeats 750000 in
include hB in
/-- A physical count row commutes with every Borel spatial-charge
projection. The Hilbert adjoint returns the output to the same Fock space. -/
theorem trialAnnularCartesianSlice_spatial (s d : ℕ) (r : ℝ)
    {E : TrialChangedSpectators s d → ℝ} (hE : Measurable E) (t : ℝ) :
    Commute (trialAnnularFockSlice x.F hV (m+1) (n+2) s d r
      (trialAnnularChangedLegRow s d (m+1) (n+2) hV
        (spatialTrialActiveSpinRow c (trialChangedLegSpectators (trialAnnularSpectators V d) s)
          hE hR hmK hC hK t))) P := by
  let τ := trialChangedLegSpectators (trialAnnularSpectators V d) s
  let A (j : ℕ) := (trialAnnularChangedLegMap s d hV j).comp
    (trialAnnularFockLabelledInput x.F hV (s+j) d)
  let T := spatialTrialActiveSpinRow c τ hE hR hmK hC hK t
  let V₀ := (A (m+1)).adjoint.comp (T.comp (A (n+2)))
  have hQ : (P).adjoint = P := x.F.charge.symm _ (measurable_snd hB)
  have h : Commute V₀ P := by
    ext v : 1
    change V₀ (P v) = P (V₀ v)
    apply ext_inner_left ℂ
    intro w
    have hqw : ⟪w, P (V₀ v)⟫_ℂ = ⟪P w, V₀ v⟫_ℂ := by
      simpa only [hQ] using (P).adjoint_inner_right w (V₀ v)
    rw [hqw]
    change ⟪w, (A (m+1)).adjoint (T (A (n+2) (P v)))⟫_ℂ =
      ⟪P w, (A (m+1)).adjoint (T (A (n+2) v))⟫_ℂ
    rw [(A (m+1)).adjoint_inner_right, (A (m+1)).adjoint_inner_right,
      L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    have hT := spatialTrialActiveSpinRow_momentumCut_ae c τ hE hR hmK hC hK t
      (trialFullSpatialEvent (B := B) (c := c) s d) (A (n+2) v) (A (n+2) (P v))
      (trialAnnularChangedLegInput_spatial_ae x hV hB s d (n+2) v)
    filter_upwards [hT, trialAnnularChangedLegInput_spatial_ae x hV hB s d (m+1) w] with z hz hw
    change ⟪A (m+1) w z, T (A (n+2) (P v)) z⟫_ℂ =
      ⟪A (m+1) (P w) z, T (A (n+2) v) z⟫_ℂ
    change A (m+1) (P w) z = (trialProductMomentum c (m+1) ⁻¹'
      trialFullSpatialEvent (B := B) (c := c) s d).indicator (A (m+1) w) z at hw
    change T (A (n+2) (P v)) z = (trialProductMomentum c (m+1) ⁻¹'
      trialFullSpatialEvent (B := B) (c := c) s d).indicator (T (A (n+2) v)) z at hz
    rw [hz, hw]
    by_cases hmem : z ∈ trialProductMomentum c (m+1) ⁻¹' trialFullSpatialEvent (B := B) (c := c) s d
    · rw [indicator_of_mem hmem, indicator_of_mem hmem]
    · simp only [indicator_of_notMem hmem, inner_zero_left, inner_zero_right]
  have hSlice : trialAnnularFockSlice x.F hV (m+1) (n+2) s d r
      (trialAnnularChangedLegRow s d (m+1) (n+2) hV T) =
      (trialDividedLadderFactor r (m+1) (n+2) s : ℂ) • V₀ := by
    simp only [trialAnnularFockSlice, trialAnnularChangedLegRow, compressRow, V₀, A,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc]
  rw [hSlice]
  exact h.smul_left _

end QG.Scalar.Scattering
