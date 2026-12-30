import QG.Scalar.Integration.SlowRows.RegisteredLowerRadialEnds
import QG.Scalar.Scattering.Reserves.ReserveLargeAssembly
import QG.Scalar.Scattering.UpperClock.Operators.UpperFittedProjection
import QG.Scalar.Scattering.UpperClock.Operators.UpperFitPolar

/-! The physical fitted carrier, reserve classes and overlap polar on the registered radial product. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Integration

open ScalarModel Witness Boson QG.Approximation
open QG.Canonical QG.Canonical.RadialDelay QG.Canonical.UpperClock
open QG.Scalar.Scattering

open private fittedRegion_measurable fittedRegion_perm from QG.Scalar.Scattering.UpperClock.Operators.UpperFittedProjection
open private overlapResolution overlapInverseRoot from QG.Scalar.Scattering.UpperClock.Operators.UpperFitPolar
open private CellReserve.Data.spaceComplete CellReserve.Data.fourClosed CellReserve.Data.largeClosed
  from QG.Canonical.CellReserve

private theorem projection_mul {H : Hilbert} {A B : Op H}
    (hA : CellFrame.IsProjection A) (hB : CellFrame.IsProjection B) (h : Commute A B) :
    CellFrame.IsProjection (A * B) := by
  refine ⟨?_, ?_⟩
  · change star (A * B) = A * B
    rw [star_mul, hA.1.star_eq, hB.1.star_eq, h.eq]
  · calc
      (A * B) * (A * B) = A * (B * A) * B := by simp only [mul_assoc]
      _ = (A * A) * (B * B) := by rw [← h.eq]; simp only [mul_assoc]
      _ = A * B := by rw [hA.2, hB.2]

private theorem projection_absorb_right {H : Hilbert} {A B : Op H}
    (hA : CellFrame.IsProjection A) (hB : CellFrame.IsProjection B) (h : A * B = B) :
    B * A = B := by
  simpa only [star_mul, hA.1.star_eq, hB.1.star_eq] using congrArg star h

private theorem projection_sub {H : Hilbert} {A B : Op H}
    (hA : CellFrame.IsProjection A) (hB : CellFrame.IsProjection B) (h : A * B = B) :
    CellFrame.IsProjection (A - B) := by
  refine ⟨hA.1.sub hB.1, ?_⟩
  rw [sub_mul, mul_sub, mul_sub, hA.2, h, projection_absorb_right hA hB h, hB.2, sub_self, sub_zero]

private def smallLegCount (c : Constants) (d : ℝ) {n : ℕ} (k : Shell n) : ℕ :=
  (Finset.univ.filter fun i => legEnergy c (k i) < d ^ (-4 : ℤ)).card

private theorem smallLegCount_measurable (c : Constants) (d : ℝ) (n : ℕ) :
    Measurable (smallLegCount c d (n := n)) := by
  change Measurable (fun k : Shell n =>
    (Finset.univ.filter fun i => legEnergy c (k i) < d ^ (-4 : ℤ)).card)
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.measurable_sum _ fun i _ => measurable_const.ite
    (measurableSet_lt ((CellRegion.legEnergy_measurable c).comp (measurable_pi_apply i)) measurable_const)
    measurable_const

private theorem smallLegCount_perm (c : Constants) (d : ℝ) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (k : Shell n) :
    smallLegCount c d (k ∘ σ) = smallLegCount c d k := by
  simp only [smallLegCount, Finset.card_eq_sum_ones, Finset.sum_filter, Function.comp_apply]
  exact Equiv.sum_comp σ fun i => if legEnergy c (k i) < d ^ (-4 : ℤ) then 1 else (0 : ℕ)

private def countClass (c : Constants) (d : ℝ) (m : Option ℕ) (n : ℕ) : Set (Shell n) :=
  match m with
  | none => {k | (smallLegCount c d k : ℝ) ≤ d^8}
  | some m => {k | d^8 < (m : ℝ) ∧ smallLegCount c d k = m}

private theorem countClass_measurable (c : Constants) (d : ℝ) (m : Option ℕ) (n : ℕ) :
    MeasurableSet (countClass c d m n) := by
  cases m with
  | none =>
    exact measurableSet_le ((Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).comp (smallLegCount_measurable c d n)) measurable_const
  | some m =>
    exact (MeasurableSet.const _).inter
      (measurableSet_eq_fun (smallLegCount_measurable c d n) measurable_const)

private theorem countClass_perm (c : Constants) (d : ℝ) (m : Option ℕ) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) (k : Shell n) :
    k ∘ σ ∈ countClass c d m n ↔ k ∈ countClass c d m n := by
  cases m <;> simp only [countClass, mem_ofPred_eq, smallLegCount_perm]

/-- The coarse class contains all small-leg counts up to the eighth power
of the block edge. Each higher class has one fixed small-leg count. -/
def upperCountClass {c : Constants} (x : Realized c) {M : UpperMesh}
    (C : CellReserve.Blocks M) (j : ℕ) (m : Option ℕ) : Op x.H :=
  CellRegion.shellSetProjection x (countClass c (C.d j) m)
    (countClass_measurable c (C.d j) m) (countClass_perm c (C.d j) m)

private theorem countProjection {c : Constants} (x : Realized c) {M : UpperMesh}
    (C : CellReserve.Blocks M) (j : ℕ) (m : Option ℕ) :
    CellFrame.IsProjection (upperCountClass x C j m) :=
  CellRegion.shellSetProjection_projection x _ _ _

/-- The two ends of the class construction use the four-leg lane for the
coarse class and the actual extra-leg lane for every higher class. -/
def upperClassReserve {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : LogMass.Cutoff}
    (V : CellReserve.Data x M ϑ) (j : ℕ) : Option ℕ → Op x.H
  | none => V.R4 j
  | some m => V.Rlarge j m

private theorem reserveProjection {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : LogMass.Cutoff}
    (V : CellReserve.Data x M ϑ) (j : ℕ) (m : Option ℕ) :
    CellFrame.IsProjection (upperClassReserve V j m) := by
  cases m with
  | none =>
    let := (CellReserve.Data.fourClosed V j).completeSpace_coe
    exact ⟨isSelfAdjoint_starProjection _, (V.fourSpace j).isIdempotentElem_starProjection⟩
  | some m =>
    let := (CellReserve.Data.largeClosed V j m).completeSpace_coe
    exact ⟨isSelfAdjoint_starProjection _, (V.largeSpace j m).isIdempotentElem_starProjection⟩

private theorem reserve_absorb {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : LogMass.Cutoff}
    (V : CellReserve.Data x M ϑ) (j : ℕ) (m : Option ℕ) :
    V.R j * upperClassReserve V j m = upperClassReserve V j m := by
  apply ContinuousLinearMap.ext
  intro v
  change V.R j (upperClassReserve V j m v) = upperClassReserve V j m v
  apply Submodule.starProjection_eq_self_iff.mpr
  apply Submodule.le_topologicalClosure _
  cases m with
  | none =>
    let := (CellReserve.Data.fourClosed V j).completeSpace_coe
    exact (le_sup_left : V.fourSpace j ≤ V.fourSpace j ⊔ ⨆ m, V.largeSpace j m)
      ((V.fourSpace j).starProjection_apply_mem v)
  | some m =>
    let := (CellReserve.Data.largeClosed V j m).completeSpace_coe
    exact (le_sup_right : (⨆ m, V.largeSpace j m) ≤ V.fourSpace j ⊔ ⨆ m, V.largeSpace j m)
      ((le_iSup (V.largeSpace j) m) ((V.largeSpace j m).starProjection_apply_mem v))

private theorem fitted_projection_eq {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : LogMass.Cutoff}
    {d : Design c M} {V : CellReserve.Data x M ϑ} (F : Fit d V) :
    F.X = fittedProjection d V F.region := by
  apply ContinuousLinearMap.ext
  intro v
  apply wave_extensionality x.F
  intro n
  exact (F.union n v).trans (fittedProjection_wave d V F.region n v).symm

private theorem fitted_cell_projection {c : Constants} {x : Realized c} {M : UpperMesh}
    (S : Spectral x.H Four) (j : ℕ) :
    CellFrame.IsProjection (fittedCell S M j) := by
  let A : Set Four := {p | max p.1 ‖p.2‖ / c.mass ∈ M.cell j}
  have hA : MeasurableSet A :=
    ((measurable_fst.max (measurable_snd.norm)).div_const c.mass) measurableSet_Ico
  exact ⟨S.symm A hA, (S.inter A A hA hA).symm.trans (congrArg S.P (inter_self A))⟩

/-- Clipping the physical joint energy and momentum does not change
the energy on the original Fock spectrum. -/
theorem free_fittedCell_eq {c : Constants} (x : Realized c) (M : UpperMesh) (j : ℕ) :
    fittedCell x.F.charge M j = cellProjection x M j := by
  let A : Set Four := {p | max p.1 ‖p.2‖ / c.mass ∈ M.cell j}
  let B : Set Four := Prod.fst ⁻¹' cellEvent c M j
  have hA : MeasurableSet A :=
    ((measurable_fst.max (measurable_snd.norm)).div_const c.mass) measurableSet_Ico
  have hB : MeasurableSet B := measurable_fst (cellEvent_measurable c M j)
  change x.F.charge.P A = x.F.energy.P (cellEvent c M j)
  rw [x.F.totalEnergy _ (cellEvent_measurable c M j)]
  apply ContinuousLinearMap.ext
  intro v
  apply wave_extensionality x.F
  intro n
  filter_upwards [x.F.particles A hA n v, x.F.particles B hB n v] with k ha hb
  have hk : ‖(freeTotal c.hbar k).2‖ ≤ (freeTotal c.hbar k).1 :=
    freeTotal_mem_cone c.quantum.le k
  have he : freeTotal c.hbar k ∈ A ↔ freeTotal c.hbar k ∈ B := by
    change (max (freeTotal c.hbar k).1 ‖(freeTotal c.hbar k).2‖) / c.mass ∈ M.cell j ↔
      (freeTotal c.hbar k).1 / c.mass ∈ M.cell j
    rw [max_eq_left hk]
  rw [ha, hb, if_congr he rfl rfl]

private theorem fitted_reduces_cell {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : LogMass.Cutoff}
    {d : Design c M} {V : CellReserve.Data x M ϑ} (F : Fit d V) (j : ℕ) :
    Commute F.X (fittedCell F.flat M j) :=
  F.reduces _ (((measurable_fst.max (measurable_snd.norm)).div_const c.mass) measurableSet_Ico)

private theorem fitted_reduces_freeCell {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : LogMass.Cutoff}
    {d : Design c M} {V : CellReserve.Data x M ϑ} (F : Fit d V) (j : ℕ) :
    Commute F.X (cellProjection x M j) := by
  change Commute F.X (x.F.energy.P (cellEvent c M j))
  rw [fitted_projection_eq F, x.F.totalEnergy _ (cellEvent_measurable c M j)]
  exact CellRegion.shellSetProjection_charge x _ _ _ (measurable_fst (cellEvent_measurable c M j))

private theorem shellProjections_commute {c : Constants} (x : Realized c)
    (S T : ∀ n, Set (Shell n)) (hS : ∀ n, MeasurableSet (S n)) (hT : ∀ n, MeasurableSet (T n))
    (hσ : ∀ n (σ : Equiv.Perm (Fin n)) k, k ∘ σ ∈ S n ↔ k ∈ S n)
    (hτ : ∀ n (σ : Equiv.Perm (Fin n)) k, k ∘ σ ∈ T n ↔ k ∈ T n) :
    Commute (CellRegion.shellSetProjection x S hS hσ) (CellRegion.shellSetProjection x T hT hτ) := by
  let A := CellRegion.shellSetProjection x S hS hσ
  let B := CellRegion.shellSetProjection x T hT hτ
  apply ContinuousLinearMap.ext
  intro v
  change A (B v) = B (A v)
  apply wave_extensionality x.F
  intro n
  filter_upwards [CellRegion.shellSetProjection_wave x S hS hσ n (B v),
    CellRegion.shellSetProjection_wave x T hT hτ n (A v),
    CellRegion.shellSetProjection_wave x S hS hσ n v, CellRegion.shellSetProjection_wave x T hT hτ n v]
    with k h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]
  split <;> split <;> rfl

private theorem fitted_reduces_class {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : LogMass.Cutoff}
    {d : Design c M} {V : CellReserve.Data x M ϑ} (F : Fit d V) (j : ℕ) (m : Option ℕ) :
    Commute F.X (upperCountClass x V.blocks j m) := by
  rw [fitted_projection_eq F]
  exact shellProjections_commute x _ _ _ _ _ _

private theorem class_reduces_freeCell {c : Constants} (x : Realized c) {M : UpperMesh}
    (C : CellReserve.Blocks M) (j : ℕ) (m : Option ℕ) :
    Commute (upperCountClass x C j m) (cellProjection x M j) := by
  change Commute (upperCountClass x C j m) (x.F.energy.P (cellEvent c M j))
  rw [x.F.totalEnergy _ (cellEvent_measurable c M j)]
  exact CellRegion.shellSetProjection_charge x _ _ _ (measurable_fst (cellEvent_measurable c M j))

open private largeTensorRange_reserve_support from QG.Scalar.Scattering.UpperClock.Operators.UpperFittedProjection
open private delayCoarse_ge_four from QG.Scalar.Scattering.UpperClock.Operators.UpperDelayProtection

private theorem wave_supported_in_cell {c : Constants} {x : Realized c} {M : UpperMesh} {j : ℕ}
    {v : x.H.E} (hv : cellProjection x M j v = v) (n : ℕ) :
    ∀ᵐ k ∂volume, x.F.wave n v k ≠ 0 → energy c k ∈ M.cell j := by
  have he : cellProjection x M j = x.F.charge.P (Prod.fst ⁻¹' cellEvent c M j) :=
    x.F.totalEnergy _ (cellEvent_measurable c M j)
  have hw := x.F.particles _ (measurable_fst (cellEvent_measurable c M j)) n v
  rw [← he, hv] at hw
  filter_upwards [hw] with k hk h
  by_contra hout
  have hc : freeTotal c.hbar k ∉ Prod.fst ⁻¹' cellEvent c M j := hout
  rw [ite_eq_right hc] at hk
  exact h hk

private theorem same_energy_cell {M : UpperMesh} {j l : ℕ} {e : ℝ}
    (hj : e ∈ M.cell j) (hl : e ∈ M.cell l) : j = l := by
  rcases lt_trichotomy j l with h | h | h
  · exact False.elim (hj.2.not_ge ((M.ordered.monotone h).trans hl.1))
  · exact h
  · exact False.elim (hl.2.not_ge ((M.ordered.monotone h).trans hj.1))

private theorem fixes_count_class {c : Constants} {x : Realized c} {M : UpperMesh}
    (C : CellReserve.Blocks M) (j : ℕ) (m : Option ℕ) (v : x.H.E)
    (hv : ∀ n, ∀ᵐ k ∂volume, x.F.wave n v k ≠ 0 → k ∈ countClass c (C.d j) m n) :
    upperCountClass x C j m v = v := by
  apply wave_extensionality x.F
  intro n
  filter_upwards [CellRegion.shellSetProjection_wave x (countClass c (C.d j) m)
    (countClass_measurable c (C.d j) m) (countClass_perm c (C.d j) m) n v, hv n] with k hk hs
  change x.F.wave n (upperCountClass x C j m v) k = _ at hk
  refine hk.trans ?_
  by_cases h : x.F.wave n v k = 0
  · rw [h, ite_self]
  · exact ite_eq_left (hs h)

private theorem count_absorbs_reserve {c : Constants} {x : Realized c} {M : UpperMesh}
    {ϑ : LogMass.Cutoff} (V : CellReserve.Data x M ϑ) (hres : 1 ≤ V.blocks.Eres) (j : ℕ) (m : Option ℕ) :
    upperCountClass x V.blocks j m * upperClassReserve V j m = upperClassReserve V j m := by
  apply ContinuousLinearMap.ext
  intro u
  let v := upperClassReserve V j m u
  change upperCountClass x V.blocks j m v = v
  apply fixes_count_class
  cases m with
  | none =>
    let := (CellReserve.Data.fourClosed V j).completeSpace_coe
    have hLane : v ∈ V.fourSpace j := (V.fourSpace j).starProjection_apply_mem u
    rw [CellReserve.Data.fourSpace] at hLane
    split at hLane
    next hactive =>
      have hw := ((V.four j hactive).lane.exactRange v).mp hLane
      intro n
      by_cases hn : n = 4
      · subst n
        refine Eventually.of_forall fun k _ => ?_
        have hN : smallLegCount c (V.blocks.d j) k ≤ 4 :=
          (Finset.card_filter_le _ _).trans_eq (by simp)
        have hd : 4 ≤ V.blocks.d j := delayCoarse_ge_four V.blocks hres j
        exact (show (smallLegCount c (V.blocks.d j) k : ℝ) ≤ 4 by exact_mod_cast hN).trans
          ((by norm_num : (4 : ℝ) ≤ 4^8).trans (pow_le_pow_left₀ (by norm_num) hd 8))
      · exact (hw.1 n hn).mono fun _ he hnz => (hnz he).elim
    next _ =>
      rw [(Submodule.mem_bot ℂ).mp hLane]
      let S : Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
      intro n
      exact (Fields.wave_zero S n).mono fun _ he hnz => (hnz he).elim
  | some m =>
    let := (CellReserve.Data.largeClosed V j m).completeSpace_coe
    have hLane : v ∈ V.largeSpace j m := (V.largeSpace j m).starProjection_apply_mem u
    rw [CellReserve.Data.largeSpace] at hLane
    split at hLane
    next hactive =>
      let A := V.large j m hactive.1 hactive.2
      have hw := (A.lane.exactRange v).mp hLane
      intro n
      by_cases hn : n = m + 4
      · subst n
        filter_upwards [largeTensorRange_reserve_support V.blocks A hactive.1 hactive.2 hw,
          wave_supported_in_cell (A.lane.inCell v hLane) (m+4)] with k hfree hcell hnz
        obtain ⟨l, _, hl, hfour | ⟨r, hr, _, hcount, _⟩⟩ := hfree hnz
        · have hpos : 0 < m := by
            exact_mod_cast ((by positivity : 0 ≤ (V.blocks.d j)^8).trans_lt hactive.2)
          omega
        · have hlj := same_energy_cell hl (hcell hnz)
          have hrm : r = m := by omega
          subst l
          subst r
          exact ⟨hactive.2, hcount⟩
      · exact (hw.1 n hn).mono fun _ he hnz => (hnz he).elim
    next _ =>
      rw [(Submodule.mem_bot ℂ).mp hLane]
      let S : Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
      intro n
      exact (Fields.wave_zero S n).mono fun _ he hnz => (hnz he).elim

section FitCell

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : LogMass.Cutoff}
    {d : Design c M} {V : CellReserve.Data x M ϑ}

private def trialClassCell (F : Fit d V) (j : ℕ) (m : Option ℕ) : Op x.H :=
  F.X * upperCountClass x V.blocks j m * fittedCell F.flat M j

private def freeClassCell (F : Fit d V) (j : ℕ) (m : Option ℕ) : Op x.H :=
  F.X * upperCountClass x V.blocks j m * cellProjection x M j

/-- The rounded joint spectral data must reduce each physical class and
leave its common reserve in the same cell. -/
structure TrialCellReserve (F : Fit d V) (j : ℕ) (m : Option ℕ) : Prop where
  reducesClass : Commute (upperCountClass x V.blocks j m) (fittedCell F.flat M j)
  containsReserve : fittedCell F.flat M j * upperClassReserve V j m = upperClassReserve V j m

/-- Absence from the active trial suffices to retain a reserve in its
physical free cell, using the installed joint spectrum outside the trial. -/
theorem trialCellReserve_of_outside (F : Fit d V) (j : ℕ) (m : Option ℕ)
    (hClass : Commute (upperCountClass x V.blocks j m) (fittedCell F.flat M j))
    (hOutside : F.region.active * upperClassReserve V j m = 0) : TrialCellReserve F j m := by
  refine ⟨hClass, ?_⟩
  let R := upperClassReserve V j m
  let A : Set Four := {p | max p.1 ‖p.2‖ / c.mass ∈ M.cell j}
  have hA : MeasurableSet A :=
    ((measurable_fst.max (measurable_snd.norm)).div_const c.mass) measurableSet_Ico
  have hFree : (1 - F.region.active) * R = R := by
    rw [sub_mul, one_mul, hOutside, sub_zero]
  have hMatch : F.flat.P A * R = x.F.charge.P A * R := by
    calc
      _ = F.flat.P A * (1 - F.region.active) * R := by rw [mul_assoc, hFree]
      _ = x.F.charge.P A * (1 - F.region.active) * R := by rw [F.outside A hA]
      _ = _ := by rw [mul_assoc, hFree]
  change F.flat.P A * R = R
  rw [hMatch, show x.F.charge.P A = cellProjection x M j from free_fittedCell_eq x M j]
  change cellProjection x M j * upperClassReserve V j m = _
  rw [← reserve_absorb V j m, ← mul_assoc, V.inCell, reserve_absorb]

/-- The two cell subspaces used by the overlap polar omit the common
physical reserve of the same count class. -/
def fittedTrialWithoutReserve (F : Fit d V) (j : ℕ) (m : Option ℕ) : Op x.H :=
  trialClassCell F j m - upperClassReserve V j m

def fittedFreeWithoutReserve (F : Fit d V) (j : ℕ) (m : Option ℕ) : Op x.H :=
  freeClassCell F j m - upperClassReserve V j m

private theorem fitted_contains_classReserve (F : Fit d V) (j : ℕ) (m : Option ℕ) :
    F.X * upperClassReserve V j m = upperClassReserve V j m := by
  rw [← reserve_absorb V j m, ← mul_assoc, F.reserve, reserve_absorb]

theorem fittedTrialWithoutReserve_projection (F : Fit d V) (hres : 1 ≤ V.blocks.Eres)
    (j : ℕ) (m : Option ℕ) (h : TrialCellReserve F j m) :
    CellFrame.IsProjection (fittedTrialWithoutReserve F j m) := by
  have hX := projection_mul F.projection (countProjection x V.blocks j m) (fitted_reduces_class F j m)
  have hCell := projection_mul hX (fitted_cell_projection F.flat j)
    ((fitted_reduces_cell F j).mul_left h.reducesClass)
  apply projection_sub hCell (reserveProjection V j m)
  change trialClassCell F j m * upperClassReserve V j m = _
  rw [trialClassCell, mul_assoc (F.X * _), h.containsReserve, mul_assoc,
    count_absorbs_reserve V hres, fitted_contains_classReserve]

theorem fittedFreeWithoutReserve_projection (F : Fit d V) (hres : 1 ≤ V.blocks.Eres)
    (j : ℕ) (m : Option ℕ) :
    CellFrame.IsProjection (fittedFreeWithoutReserve F j m) := by
  have hX := projection_mul F.projection (countProjection x V.blocks j m) (fitted_reduces_class F j m)
  have hCell := projection_mul hX ⟨cellProjection_selfAdjoint x M j, cellProjection_idempotent x M j⟩
    ((fitted_reduces_freeCell F j).mul_left (class_reduces_freeCell x V.blocks j m))
  apply projection_sub hCell (reserveProjection V j m)
  have hCellReserve : cellProjection x M j * upperClassReserve V j m = upperClassReserve V j m := by
    rw [← reserve_absorb V j m, ← mul_assoc, V.inCell, reserve_absorb]
  change freeClassCell F j m * upperClassReserve V j m = _
  rw [freeClassCell, mul_assoc (F.X * _), hCellReserve, mul_assoc,
    count_absorbs_reserve V hres, fitted_contains_classReserve]

end FitCell


private theorem fit_defect_of_completion {H : Hilbert} (U : Unitary H H) (X Z : Op H)
    (hX : CellFrame.IsProjection X) (hZ : CellFrame.IsProjection Z)
    {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hU : unitaryOp U * goodOverlap X Z hX hZ a = fittedPartial X Z hX hZ a) :
    ∃ C ≥ (0 : ℝ), ∀ v : H.E,
      ‖U v - v‖ ≤ C * ‖v - (X * Z * X) v‖ + ‖Z (X v) - v‖ := by
  let Q := goodOverlap X Z hX hZ a
  let B := (overlapResolution X Z hX hZ).bounded (overlapInverseRoot a)
  let A := Z * X
  obtain ⟨C, hC, hDefect⟩ := fittedOverlap_defects X Z hX hZ ha
  refine ⟨C + ‖A‖ * C, by positivity, fun v => ?_⟩
  have hG : U (Q v) = A (B v) := DFunLike.congr_fun hU v
  have hDiff : U v - v = U (v - Q v) + A (B v - v) + (A v - v) := by
    rw [map_sub, map_sub, hG]
    abel
  have h₀ : ‖U (v - Q v)‖ ≤ C * ‖v - (X * Z * X) v‖ := by
    rw [LinearIsometryEquiv.norm_map, norm_sub_rev]
    exact (hDefect v).1
  have h₁ : ‖A (B v - v)‖ ≤ ‖A‖ * (C * ‖v - (X * Z * X) v‖) :=
    (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hDefect v).2 (norm_nonneg _))
  calc
    _ = ‖U (v - Q v) + A (B v - v) + (A v - v)‖ := congrArg norm hDiff
    _ ≤ ‖U (v - Q v)‖ + ‖A (B v - v)‖ + ‖A v - v‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ C * ‖v - (X * Z * X) v‖ + ‖A‖ * (C * ‖v - (X * Z * X) v‖) +
        ‖A v - v‖ := add_le_add (add_le_add h₀ h₁) le_rfl
    _ = _ := by simp only [add_mul, mul_assoc, A, mul_apply_eq_comp]

section Registered

variable {c : Constants} {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert)
    {packets : Packets (finalCut F p o)} {A : CollisionData}
    (R : RadialProduct.Data packets A (registeredFactors F p o))

/-- The actual reserve lanes and exact fitted multiplication projection on the installed
upper mesh of the registered signed product. -/
theorem registered_upper_physical_reserve (hres : 1 ≤ R.V.blocks.Eres)
    (hV : R.V = physicalReserveData (finalCut F p o) R.V.blocks R.ϑ hres)
    (j : ℕ) (r : Option ℕ) :
    R.upper.fit.X * upperClassReserve
      (physicalReserveData (finalCut F p o) R.V.blocks R.ϑ hres) j r =
      upperClassReserve (physicalReserveData (finalCut F p o) R.V.blocks R.ϑ hres) j r ∧
    R.upper.fit.X = fittedProjection R.d R.V R.upper.fit.region := by
  refine ⟨?_, fitted_projection_eq R.upper.fit⟩
  rw [← hV]
  exact fitted_contains_classReserve R.upper.fit j r

/-- The installed fitted cell uses the chosen collision product and its
mesh. The retained polar isometry is canonical on these two restricted
cell spaces. Agreement of the installed fit map on the retained
projection gives the quantitative comparison on every Hilbert column. -/
theorem registered_upper_cell_overlap (hres : 1 ≤ R.V.blocks.Eres)
    (j : ℕ) (r : Option ℕ) (h : TrialCellReserve R.upper.fit j r)
    {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    let X := fittedTrialWithoutReserve R.upper.fit j r
    let Z := fittedFreeWithoutReserve R.upper.fit j r
    let hX := fittedTrialWithoutReserve_projection R.upper.fit hres j r h
    let hZ := fittedFreeWithoutReserve_projection R.upper.fit hres j r
    let Q := goodOverlap X Z hX hZ a
    let T := fittedPartial X Z hX hZ a
    T.adjoint * T = Q ∧ Z * T = T ∧
      (unitaryOp R.upper.fit.map * Q = T →
        ∃ C ≥ (0 : ℝ), ∀ v : (finalCut F p o).H.E,
          ‖R.upper.fit.map v - v‖ ≤ C * ‖v - (X * Z * X) v‖ + ‖Z (X v) - v‖) := by
  intro X Z hX hZ Q T
  exact ⟨fittedPartial_initial X Z hX hZ ha.1, fittedPartial_final_le X Z hX hZ a,
    fit_defect_of_completion R.upper.fit.map X Z hX hZ ha⟩

end Registered

end QG.Scalar.Integration
