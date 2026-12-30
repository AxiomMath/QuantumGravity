import QG.Scalar.Scattering.Reserves.LargeReserveInstalledFibre
import QG.Scalar.Scattering.Reserves.LargeReserveReturningFit
import QG.Scalar.Integration.SlowRows.RegisteredUpperFit

/-! Supply the common reserve to the measurable overlap polar on the
actual fitted count-class decisions, before constructing the global fit. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Recognition QG.Canonical QG.Scalar.Binding
open scoped Classical

namespace QG.Scalar.Scattering

open BindingSourceBundle (InternalFibre MomentumBundle)
open RadialDelay CellReserve UpperClock
open QG.Scalar.Integration (upperCountClass free_fittedCell_eq)
open private countClass fixes_count_class same_energy_cell from QG.Scalar.Integration.SlowRows.RegisteredUpperFit
open private fittedProjection_fixes_supported from QG.Scalar.Scattering.UpperClock.Operators.UpperFittedProjection
open private ae_fibre_fixes_supportedLargeReserve fittedCell_fixes_supportedReserve
  from QG.Scalar.Scattering.Reserves.LargeReserveInstalledFibre
open private measurable_operatorFamily_apply from QG.Scalar.Scattering.Reserves.MeasurableReserveSplice

local notation "K" => internalFibreHilbert
local notation "count[" m "]" => (2 + (m + 1)) + 1

private theorem upperCountClass_fixes_supportedLargeReserve
    {c : Constants} {x : Realized c} {M : UpperMesh} (C : Blocks M) (j m : ℕ)
    (hm : (C.d j)^8 < (m : ℝ)) (v : x.H.E)
    (hs : ∀ n, ∀ᵐ q : Shell n ∂volume, x.F.wave n v q ≠ 0 →
      freeReserve c C q ∧ energy c q ∈ M.cell j)
    (hz : ∀ n ≠ count[m], x.F.wave n v =ᵐ[volume] 0) :
    upperCountClass x C j (some m) v = v := by
  apply fixes_count_class
  intro n
  by_cases hn : n = count[m]
  · subst n
    filter_upwards [hs count[m]] with q hq hne
    obtain ⟨⟨l, _, hl, hfour | ⟨r, hr, _, hcount, _⟩⟩, hj⟩ := hq hne
    · have hpos : 0 < m := by
        exact_mod_cast ((by positivity : 0 ≤ (C.d j)^8).trans_lt hm)
      omega
    · have hlj := same_energy_cell hl hj
      have hrm : r = m := by omega
      subst l
      subst r
      exact ⟨hm, hcount⟩
  · filter_upwards [hz n hn] with q hq hne
    exact (hne hq).elim

private theorem classCut_projection (U H : Op K) (hU : IsStarProjection U)
    (hH : IsStarProjection H) (hc : Commute H U) : IsStarProjection (H * U) := by
  refine ⟨IsIdempotentElem.mul_of_commute hc hH.1 hU.1, ?_⟩
  rw [isSelfAdjoint_iff, star_mul, hH.2.star_eq, hU.2.star_eq, hc.eq]

set_option maxHeartbeats 750000 in
/-- The trial and free fields represent the two physical fitted
count-class cuts. Exact support supplies the shared reserve in both,
and the class projection then restricts the same pair for the splice. -/
theorem exists_measured_returningInstalledLargeReserveFit
    [MeasurableSpace InternalFibre] [BorelSpace InternalFibre]
    {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : LogMass.Cutoff}
    (d : Design c M) (V : CellReserve.Data x M ϑ)
    (A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower) (J : Spectral x.H Four)
    (hOutside : ∀ D, MeasurableSet D →
      J.P D * (1 - A.active) = x.F.charge.P D * (1 - A.active))
    (hA : V.blocks.a ≤ 4) (hFloor : 16 ≤ V.blocks.Eres) (hSoft : 16 / V.blocks.a ≤ V.blocks.Eres)
    (hStage : ∀ r > (0 : ℝ), 3 ≤ d.windows.stage r)
    (hSlow : ∀ r ≥ V.blocks.Eres, (d.windows.stage r : ℝ) ≤ 1 + Real.log (1 + r))
    (j m : ℕ) (hj : V.blocks.active j) (hm : (V.blocks.d j)^8 < (m : ℝ))
    (hfloor : (V.blocks.d j)^(-4 : ℤ) ≤ M.edge j / 8)
    (s : ℤ) (odd : Bool) {a : ℝ} (ha : 0 < a)
    (X Z : Space3 → Op K)
    (hTrialVac : Commute
      (fittedProjection d V A * upperCountClass x V.blocks j (some m) * fittedCell J M j)
      (x.F.number.P {(0 : ℝ)}))
    (hFreeVac : Commute
      (fittedProjection d V A * upperCountClass x V.blocks j (some m) * cellProjection x M j)
      (x.F.number.P {(0 : ℝ)}))
    (hTrialRep : ∀ u : MomentumBundle, trialBundleLift x
      (trialPositiveRestrict x _ hTrialVac) u =ᵐ[volume] fun P => X P (u P))
    (hFreeRep : ∀ u : MomentumBundle, trialBundleLift x
      (trialPositiveRestrict x _ hFreeVac) u =ᵐ[volume] fun P => Z P (u P))
    (hX : ∀ v, Measurable (fun P => X P v)) (hZ : ∀ v, Measurable (fun P => Z P v))
    (hProj : ∀ᵐ P : Space3 ∂volume, eligible c M j P → IsStarProjection (X P) ∧ IsStarProjection (Z P))
    (hReduce : ∀ᵐ P : Space3 ∂volume, eligible c M j P →
      let Kc := (physicalAxialAction P).classProjection (-s) odd
      Commute Kc (X P) ∧ Commute Kc (Z P))
    (hMate : ∀ᵐ P : Space3 ∂volume, eligible c M j P →
      let Kc (P : Space3) := (physicalAxialAction P).classProjection (-s) odd
      conjugateInternal (Kc (-P) * X (-P)) = Kc P * X P ∧
      conjugateInternal (Kc (-P) * Z (-P)) = Kc P * Z P) :
    ∃ Q F L : Space3 → Op K,
      (∀ v, Measurable (fun P => Q P v) ∧ Measurable (fun P => F P v)) ∧
      (∀ w : Space3 → InternalFibre, Measurable w →
        Measurable (fun P => L P (w P)) ∧ Measurable (fun P => (L P).adjoint (w P))) ∧
      (∀ P : Space3, P ≠ 0 → ∀ v : InternalFibre,
        L (-P) (internalFibreMate v) = internalFibreMate (L P v)) ∧
      (∀ᵐ P : Space3 ∂volume, eligible c M j P →
        let Kc := (physicalAxialAction P).classProjection (-s) odd
        let Xc := Kc * X P
        let Zc := Kc * Z P
        FourReserveCellPolar Xc Zc (largeReserveSpanProjection (c := c) V.blocks ϑ j m s odd P)
          (Q P) (F P) a ∧
        (L P).adjoint * L P = Xc ∧ L P * (L P).adjoint = Zc ∧
        L P * Q P = F P ∧ L P * Kc = L P ∧ Kc * L P = L P) := by
  let : TopologicalSpace.SeparableSpace InternalFibre := BindingSourceBasis.internalSeparable
  let Kc (P : Space3) := (physicalAxialAction P).classProjection (-s) odd
  let Xc (P : Space3) := Kc P * X P
  let Zc (P : Space3) := Kc P * Z P
  let R := largeReserveSpanProjection (c := c) V.blocks ϑ j m s odd
  have hFix (v : trialPositive x)
      (hs : ∀ n, ∀ᵐ q : Shell n ∂volume, x.F.wave n (v : x.H.E) q ≠ 0 →
        freeReserve c V.blocks q ∧ energy c q ∈ M.cell j)
      (hz : ∀ n ≠ count[m], x.F.wave n (v : x.H.E) =ᵐ[volume] 0) :
      fittedProjection d V A (upperCountClass x V.blocks j (some m) v.val) = v.val := by
    rw [upperCountClass_fixes_supportedLargeReserve (x := x) V.blocks j m hm v.val hs hz]
    exact fittedProjection_fixes_supported d V A v (fun n => (hs n).mono fun _ h hv => (h hv).1)
  have hTrial := ae_fibre_fixes_supportedLargeReserve x V.blocks ϑ j m hfloor hj hm
    (trialPositiveRestrict x _ hTrialVac) X hTrialRep (fun v hs hz => by
      apply Subtype.ext
      change fittedProjection d V A (upperCountClass x V.blocks j (some m) (fittedCell J M j v.val)) = v.val
      rw [fittedCell_fixes_supportedReserve x V.blocks A J hOutside hA hFloor hSoft hStage hSlow j v hs]
      exact hFix v hs hz)
  have hFree := ae_fibre_fixes_supportedLargeReserve x V.blocks ϑ j m hfloor hj hm
    (trialPositiveRestrict x _ hFreeVac) Z hFreeRep (fun v hs hz => by
      apply Subtype.ext
      change fittedProjection d V A (upperCountClass x V.blocks j (some m) (cellProjection x M j v.val)) = v.val
      rw [← free_fittedCell_eq x M j,
        fittedCell_fixes_supportedReserve x V.blocks A x.F.charge (fun _ _ => rfl)
          hA hFloor hSoft hStage hSlow j v hs]
      exact hFix v hs hz)
  have hKm (v : InternalFibre) : Measurable (fun P => Kc P v) :=
    (physicalClassProjection_stronglyMeasurable (-s) odd (fun _ => v) stronglyMeasurable_const).measurable
  have hXc (v : InternalFibre) : Measurable (fun P => Xc P v) := measurable_operatorFamily_apply hKm (hX v)
  have hZc (v : InternalFibre) : Measurable (fun P => Zc P v) := measurable_operatorFamily_apply hKm (hZ v)
  have hKp (P : Space3) : IsStarProjection (Kc P) :=
    (physicalAxialAction P).classProjection_isStarProjection (-s) odd
  have hClass : ∀ᵐ P : Space3 ∂volume, eligible c M j P →
      Kc P * Xc P = Xc P ∧ Kc P * Zc P = Zc P := by
    apply ae_of_all
    intro P _
    constructor
    · change Kc P * (Kc P * X P) = Kc P * X P
      rw [← mul_assoc, (hKp P).1.eq]
    · change Kc P * (Kc P * Z P) = Kc P * Z P
      rw [← mul_assoc, (hKp P).1.eq]
  have hCut : ∀ᵐ P : Space3 ∂volume, eligible c M j P →
      IsStarProjection (Xc P) ∧ IsStarProjection (Zc P) ∧ Xc P * R P = R P ∧ Zc P * R P = R P := by
    filter_upwards [hTrial, hFree, hProj, hReduce, ae_largeReserveSpanProjection_fittedClass d V A j m hfloor hj hm]
      with P ht hz hp hc hr he
    have hR : Kc P * R P = R P := (hr he.1 he s odd).2
    refine ⟨classCut_projection _ _ (hp he).1 (hKp P) (hc he).1,
      classCut_projection _ _ (hp he).2 (hKp P) (hc he).2, ?_, ?_⟩
    · change (Kc P * X P) * R P = R P
      rw [mul_assoc, ht he s odd, hR]
    · change (Kc P * Z P) * R P = R P
      rw [mul_assoc, hz he s odd, hR]
  exact exists_measured_returningLargeReserveFit V.blocks ϑ j m hfloor s odd ha Xc Zc
    hXc hZc hCut hMate hClass

end QG.Scalar.Scattering
