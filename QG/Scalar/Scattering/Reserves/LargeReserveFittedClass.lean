import QG.Scalar.Scattering.Reserves.LargeReserveAxialClasses
import QG.Scalar.Scattering.Reserves.PhysicalAxialCuts

/-! Exact support and membership in the fitted classes for the physical large-count reserve. -/

noncomputable section
open Filter MeasureTheory Set TopologicalSpace QG.ScalarModel QG.Scalar.Binding QG.Canonical
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering
open RadialDelay LogMass CellReserve CellFrame UpperClock CellProfiles
open BindingSourceBundle (InternalFibre OccupationFibre)
open private largeOccupation from QG.Scalar.Scattering.Reserves.LargeReserveHilbertColumns
open private reserveHalfCartesianRealColumn_at from QG.Scalar.Scattering.Reserves.LargeReserveCartesianSymmetry
open private reserveOccupationShell from QG.Scalar.Scattering.Reserves.ReserveHalfFibreColumns
open private reserveHalfOccupationColumn_eq_zero from QG.Scalar.Scattering.Reserves.ReserveHalfCartesianOrthogonality
open private reserveShellCongr from QG.Scalar.Scattering.Reserves.ReserveAxialMultiplicity
open private transport_const_mul from QG.Scalar.Scattering.LateTime.Groups.LogMassReconstruct

local notation "legs[" m "]" => 2 + (m + 1)

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : Cutoff}

private theorem reserveShell_relabel {a b : ℕ} (h : a = b) (q : Shell a) (r : ℝ) :
    reserveShellCongr h (r • q) = r • reserveShellCongr h q := by
  subst b
  rfl

private theorem reserveRest_relabel {a b : ℕ} (h : a = b) (q : Shell a) :
    reserveShellCongr h (restShape q) = restShape (reserveShellCongr h q) := by
  subst b
  rfl

private theorem reserveTotal_relabel {a b : ℕ} (h : a = b) (q : Shell a) :
    total (reserveShellCongr h q) = total q := by
  subst b
  rfl

private theorem reserveMassShell_relabel {a b : ℕ} (h : a = b) (q : Shell a) :
    massShell (reserveShellCongr h q) ↔ massShell q := by
  subst b
  exact Iff.rfl

private theorem freeReserve_relabel {a b : ℕ} (h : a = b) (C : Blocks M) (q : Shell a) :
    freeReserve c C (reserveShellCongr h q) ↔ freeReserve c C q := by
  subst b
  exact Iff.rfl

set_option maxHeartbeats 500000 in
/-- Every nonzero component lies in the exact canonical free reserve. -/
theorem reserveHalfCartesianRealColumn_freeReserve (C : Blocks M) (ϑ : Cutoff) (j m : ℕ)
    (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8) (hj : C.active j) (hm : (C.d j)^8 < (m : ℝ))
    (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ) (P : Space3) (q : Shell legs[m])
    (σ : Spins (legs[m]+1)) :
    reserveHalfCartesianRealColumn (c := c) C ϑ j m right s odd k P legs[m] q σ ≠ 0 →
      freeReserve c C (atSpatial c P q) := by
  intro hn
  rw [reserveHalfCartesianRealColumn_at] at hn
  let z := atSpatial c P q
  let p := c.hbar • z
  let E := total p
  let y := logCoordinate ϑ E
  let F := largeProfile c M ϑ j m
  let u := reserveHalfOccupationColumn (c := c) C ϑ j m right s odd k
  have hnonzero : transportedProfile F u p ≠ 0 := by
    intro hz
    apply hn
    change Complex.I ^ s * ((Real.sqrt ((c.hbar ^ 3)⁻¹) : ℂ) *
      (transportedProfile F u p σ / (jac c p : ℂ))) = 0
    rw [hz, Pi.zero_apply, zero_div, mul_zero, mul_zero]
  have hp : massShell p := by
    by_contra h
    exact hnonzero (by funext i; simp only [transportedProfile, ite_eq_right h, Pi.zero_apply])
  have hval : F.value E.2 y ≠ 0 := by
    intro h
    exact hnonzero (by funext i; simp [transportedProfile, hp, E, y, h])
  have hel : eligible c M j E.2 := by
    by_contra h
    exact hval (congrFun (F.absent _ h) y)
  have hy := F.supported _ hel (subset_tsupport _ hval)
  have hs : reserveOccupationShell m (restShape p) ∈ reserveHalfShapes (c := c) C ϑ j m right E.2 := by
    by_contra h
    have hz := reserveHalfOccupationColumn_eq_zero C ϑ j m hfloor right s odd k E.2 hel (restShape p) h
    apply hnonzero
    funext i
    simp only [transportedProfile, ite_eq_left hp]
    change (F.value E.2 y : ℂ) * transport (boostTo E) (restShape p) (u E.2 (restShape p)) i / _ = 0
    change u E.2 (restShape p) = 0 at hz
    rw [hz]
    simp [transport]
  have hshape : reserveOccupationShell m (restShape p) ∈ reserveLargeShapes (c := c) C ϑ j m E.2 := by
    rw [← (reserveHalfShapes_partition C E.2).2]
    cases right
    · exact Or.inl hs
    · exact Or.inr hs
  let e : legs[m]+1 = m+4 := by omega
  let p' := reserveShellCongr e p
  let z' := reserveShellCongr e z
  have hP' : total p' = E := reserveTotal_relabel e p
  have hp' : massShell p' := (reserveMassShell_relabel e p).mpr hp
  have hpz : p' = c.hbar • z' := reserveShell_relabel e z c.hbar
  have hshape' : restShape p' ∈ reserveLargeShapes (c := c) C ϑ j m E.2 := by
    rw [← reserveRest_relabel e p]
    exact hshape
  have hg := reserveLargeShapes_geometry C hshape' hy
  rw [show shellAt (restShape p') (massAt ϑ y) (momentumAt ϑ E.2 y) = p' by
    change shellAt (restShape p') (massAt ϑ (logCoordinate ϑ E))
      (momentumAt ϑ E.2 (logCoordinate ϑ E)) = p'
    rw [← hP']
    exact shellAt_logCoordinate_restShape ϑ p' (future_total_of_massShell hp')] at hg
  apply (freeReserve_relabel e C z).mp
  have henergy : energy c z' = (total p').1 / c.mass := by rw [hpz, energy, freeTotal_eq_total]
  have hleg (i : Fin (m+4)) : legEnergy c (z' i) = ‖p' i‖ / c.mass := by
    simp [legEnergy, hpz, norm_smul, Real.norm_of_nonneg c.quantum.le]
  refine ⟨j, hj, henergy ▸ hg.1, Or.inr ⟨m, rfl, hm, ?_⟩⟩
  let h := fun i : Fin (m+4) => legEnergy c (z' i)
  let tiny := Finset.univ.filter fun i => h i < (C.d j)^(-4 : ℤ)
  change tiny.card = m ∧ (∑ i ∈ tiny, h i) < energy c z' / 100 ∧
    ∀ i ∉ tiny, h i ∈ Ioo (energy c z' / 8) (3 * energy c z' / 8)
  simp only [tiny, h, hleg, henergy]
  exact ⟨hg.2.1, hg.2.2.1, hg.2.2.2.2⟩

theorem ae_fittedInternalCut_largeReserveInternalColumn (d : Design c M)
    (V : CellReserve.Data x M ϑ)
    (A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower) (j m : ℕ)
    (hfloor : (V.blocks.d j)^(-4 : ℤ) ≤ M.edge j / 8) (hj : V.blocks.active j)
    (hm : (V.blocks.d j)^8 < (m : ℝ)) :
    ∀ᵐ P : Space3 ∂volume, eligible c M j P → ∀ right s odd k,
      fittedInternalCut d V A P (largeReserveInternalColumn (c := c) V.blocks ϑ j m right s odd k P) =
        largeReserveInternalColumn (c := c) V.blocks ϑ j m right s odd k P := by
  have hw (right : Bool) (s : ℤ) (odd : Bool) :=
    ae_largeReserveInternalColumn_wave (c := c) V.blocks ϑ j m hfloor right s odd
  filter_upwards [ae_all_iff.mpr (fun right => ae_all_iff.mpr (fun s => ae_all_iff.mpr (hw right s)))]
    with P hP hE right s odd k
  let v := largeReserveInternalColumn (c := c) V.blocks ϑ j m right s odd k P
  let u : OccupationFibre legs[m] :=
    largeOccupation m (largeReserveHilbertColumn (c := c) V.blocks ϑ j m right s odd k P)
  have hv : v = lp.single 2 legs[m] u := rfl
  change fittedInternalCut d V A P v = v
  apply lp.ext
  funext n
  apply lp.ext
  funext σ
  apply Lp.ext
  refine (fittedInternalCut_ae d V A P v n σ).trans ?_
  by_cases hn : n = legs[m]
  · subst n
    filter_upwards [hP right s odd hE k] with q hq
    by_cases hreg : q ∈ atSpatial c P ⁻¹' fittedRegion d V A (legs[m]+1)
    · exact indicator_of_mem hreg _
    · rw [indicator_of_notMem hreg, hq σ]
      have hr : ¬ freeReserve c V.blocks (atSpatial c P q) := fun h => hreg (Or.inl h)
      exact (not_ne_iff.mp (mt
        (reserveHalfCartesianRealColumn_freeReserve V.blocks ϑ j m hfloor hj hm right s odd k P q σ)
        hr)).symm
  · rw [hv, lp.single_apply_ne 2 legs[m] u hn]
    filter_upwards [Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure (Shell n)))]
      with q hq
    change (atSpatial c P ⁻¹' fittedRegion d V A (n+1)).indicator
      (⇑(0 : BindingSourceFubini.Fibre n)) q = (0 : BindingSourceFubini.Fibre n) q
    by_cases hq' : q ∈ atSpatial c P ⁻¹' fittedRegion d V A (n+1)
    · rw [indicator_of_mem hq']
    · rw [indicator_of_notMem hq', hq]
      rfl

/-- In every eligible active cell the two large-count families give mutually
orthogonal orthonormal sequences in each fitted joint class. -/
theorem ae_largeReserve_fittedClassSequences (d : Design c M)
    (V : CellReserve.Data x M ϑ)
    (A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower) (j m : ℕ)
    (hfloor : (V.blocks.d j)^(-4 : ℤ) ≤ M.edge j / 8) (hj : V.blocks.active j)
    (hm : (V.blocks.d j)^8 < (m : ℝ)) :
    ∀ᵐ P : Space3 ∂volume, P ≠ 0 → eligible c M j P →
      (∀ right s odd, Orthonormal ℂ (fun k => largeReserveInternalColumn (c := c) V.blocks ϑ j m right s odd k P)) ∧
      (∀ s t odd even k l, ⟪largeReserveInternalColumn (c := c) V.blocks ϑ j m false s odd k P,
        largeReserveInternalColumn (c := c) V.blocks ϑ j m true t even l P⟫_ℂ = 0) ∧
      (∀ right s odd k,
        let v := largeReserveInternalColumn (c := c) V.blocks ϑ j m right s odd k P
        fittedInternalCut d V A P v = v ∧ v ∈ (physicalAxialAction P).classSpace (-s) odd ∧
          internalFibreMate (largeReserveInternalColumn (c := c) V.blocks ϑ j m right s odd k (-P)) = v) := by
  filter_upwards [ae_largeReserveInternalColumn_orthonormal (c := c) V.blocks ϑ j m hfloor,
    ae_largeReserveInternalColumn_mem_class (c := c) V.blocks ϑ j m hfloor,
    ae_fittedInternalCut_largeReserveInternalColumn d V A j m hfloor hj hm,
    ae_largeReserveInternalColumn_mate (c := c) V.blocks ϑ j m hfloor] with P hort hclass hfit hmate hn he
  exact ⟨(hort he).1, (hort he).2, fun right s odd k =>
    ⟨hfit he right s odd k, hclass hn he right s odd k, hmate he right s odd k⟩⟩

end QG.Scalar.Scattering
