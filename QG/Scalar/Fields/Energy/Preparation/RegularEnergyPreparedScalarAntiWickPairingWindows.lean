import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWickPairingTranslation
import QG.Scalar.Fields.Energy.Traces.RegularForm
import QG.Scalar.Geometry.CalibrationNative.NativeAntiWickCoherent
import QG.Scalar.Fields.Energy.Traces.RegularSpatialPairPositionCarrier

/-! The transported fit seed and its exact two-sided installation in a
regular fitted window and compression. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace QG.Scalar.Fields

open ScalarModel BH Boson Recognition QG.Spectral
open QG.Scalar.Geometry.NativeAntiWickCoherent

variable {H : Hilbert} {ι : Type*} [Fintype ι]

/-- The local coherent middle and both divided removals, with the
translation of the surviving state on each side. -/
def regularTransportedEnergyFitSeed (S : Sectors H) (P : DS.Modes) (c : Constants)
    (s : Schedule) (j : ℕ) (h : ℝ) (hh : 0 < h)
    (taper : ℝ → ℝ) (htaper : Measurable taper) (wide : Plateau)
    (B : MeshSpace P → ℝ) (hB : ContDiff ℝ 2 B) (hcomp : HasCompactSupport B)
    (A : RegularCutPairAnalysis H ι) : Op H :=
  let V := (regularPairingSpaceLift S h hh).toContinuousLinearMap
  regularInstalledEnergyFitSeed S P c s j taper htaper wide B hB hcomp
    (fun i k => V.comp (A i k))

theorem regularTransportedEnergyFitSeed_selfAdjoint (S : Sectors H) (P : DS.Modes) (c : Constants)
    (s : Schedule) (j : ℕ) (h : ℝ) (hh : 0 < h)
    (taper : ℝ → ℝ) (htaper : Measurable taper) (wide : Plateau)
    (B : MeshSpace P → ℝ) (hB : ContDiff ℝ 2 B) (hcomp : HasCompactSupport B)
    (A : RegularCutPairAnalysis H ι) :
    IsSelfAdjoint (regularTransportedEnergyFitSeed S P c s j h hh taper htaper wide B hB hcomp A) :=
  regularInstalledEnergyFitSeed_selfAdjoint S P c s j taper htaper wide B hB hcomp
    (fun i k => (regularPairingSpaceLift S h hh).toContinuousLinearMap.comp (A i k))

/-- Exact sum of the spatially conjugated pair operators and the cut free
term, on the original Fock carrier. -/
theorem regularTransportedEnergyFitSeed_eq (S : Sectors H) (P : DS.Modes) (c : Constants)
    (s : Schedule) (j : ℕ) (h : ℝ) (hh : 0 < h)
    (taper : ℝ → ℝ) (htaper : Measurable taper) (wide : Plateau)
    (B : MeshSpace P → ℝ) (hB : ContDiff ℝ 2 B) (hcomp : HasCompactSupport B)
    (A : RegularCutPairAnalysis H ι) :
    let M := regularCoherentIntegral S P _ (regularFitLocalSymbol_integrable P
      (by unfold r; positivity : r j ≠ 0) hB hcomp)
    regularTransportedEnergyFitSeed S P c s j h hh taper htaper wide B hB hcomp A =
      regularCoherentFitFree S c (s.band j) (r j) taper htaper wide j +
        ∑ i : ι, ∑ k : ι, regularTransportedPairOperator S h hh M (A i k) (A i k) := by
  rfl

/-- The fixed-middle seed agrees with the whole-form transport whenever
the middle commutes with the spatial unitary on the admitted columns. -/
theorem regularTransportedEnergyFitSeed_eq_of_commute (S : Sectors H) (P : DS.Modes) (c : Constants)
    (s : Schedule) (j : ℕ) (h : ℝ) (hh : 0 < h)
    (taper : ℝ → ℝ) (htaper : Measurable taper) (wide : Plateau)
    (B : MeshSpace P → ℝ) (hB : ContDiff ℝ 2 B) (hcomp : HasCompactSupport B)
    (A : RegularCutPairAnalysis H ι)
    (hM : let M := regularCoherentIntegral S P _ (regularFitLocalSymbol_integrable P
      (by unfold r; positivity : r j ≠ 0) hB hcomp)
      ∀ i k v, ∀ᵐ y : Space3 ∂volume,
        M (regularPairingSpaceUnitary S h hh y (A i k v y)) =
          regularPairingSpaceUnitary S h hh y (M (A i k v y))) :
    regularTransportedEnergyFitSeed S P c s j h hh taper htaper wide B hB hcomp A =
      regularInstalledEnergyFitSeed S P c s j taper htaper wide B hB hcomp A := by
  rw [regularTransportedEnergyFitSeed_eq]
  simp only [regularInstalledEnergyFitSeed, regularCoherentFitSeed]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
    regularTransportedPairOperator_eq_of_commute S h hh _ (A i k) (A i k) (hM i k)

/-- Exact agreement criterion for the whole finite seed. This permits
cancellation across the spatially integrated probe-pair entries. -/
theorem regularTransportedEnergyFitSeed_eq_iff (S : Sectors H) (P : DS.Modes) (c : Constants)
    (s : Schedule) (j : ℕ) (h : ℝ) (hh : 0 < h)
    (taper : ℝ → ℝ) (htaper : Measurable taper) (wide : Plateau)
    (B : MeshSpace P → ℝ) (hB : ContDiff ℝ 2 B) (hcomp : HasCompactSupport B)
    (A : RegularCutPairAnalysis H ι) :
    let M := regularCoherentIntegral S P _ (regularFitLocalSymbol_integrable P
      (by unfold r; positivity : r j ≠ 0) hB hcomp)
    regularTransportedEnergyFitSeed S P c s j h hh taper htaper wide B hB hcomp A =
      regularInstalledEnergyFitSeed S P c s j taper htaper wide B hB hcomp A ↔
    ∀ u v, (∑ i : ι, ∑ k : ι, ∫ y : Space3,
      ⟪A i k u y, (regularPairingSpaceUnitary S h hh y).symm
        (M (regularPairingSpaceUnitary S h hh y (A i k v y)))⟫_ℂ) =
      ∑ i : ι, ∑ k : ι, ∫ y : Space3, ⟪A i k u y, M (A i k v y)⟫_ℂ := by
  intro M
  let free := regularCoherentFitFree S c (s.band j) (r j) taper htaper wide j
  let K := regularTransportedEnergyFitSeed S P c s j h hh taper htaper wide B hB hcomp A
  let K₀ := regularInstalledEnergyFitSeed S P c s j taper htaper wide B hB hcomp A
  have hT (u v : H.E) : ⟪u, K v⟫_ℂ = ⟪u, free v⟫_ℂ +
      ∑ i : ι, ∑ k : ι, ∫ y : Space3, ⟪A i k u y, (regularPairingSpaceUnitary S h hh y).symm
        (M (regularPairingSpaceUnitary S h hh y (A i k v y)))⟫_ℂ := by
    simp only [K, regularTransportedEnergyFitSeed_eq, add_apply, sum_apply, inner_add_right,
      inner_sum, regularTransportedPairOperator_conjugated_entry, free, M]
  have hF (u v : H.E) : ⟪u, K₀ v⟫_ℂ = ⟪u, free v⟫_ℂ +
      ∑ i : ι, ∑ k : ι, ∫ y : Space3, ⟪A i k u y, M (A i k v y)⟫_ℂ :=
    regularCoherentFitSeed_entry S P _ _ _ _ A u v
  change K = K₀ ↔ _
  constructor
  · intro hEq u v
    exact add_left_cancel ((hT u v).symm.trans ((congrArg (fun T : Op H => ⟪u, T v⟫_ℂ) hEq).trans (hF u v)))
  · intro hEq
    ext v
    apply ext_inner_left ℂ
    intro u
    rw [hT, hF, hEq u v]

/-- The narrow fit is the exact active-energy sandwich of the original
wide physical seed, transporting the same two removal columns. -/
theorem regularTransportedEnergyFitSeed_narrow (S : Sectors H) (P : DS.Modes) (c : Constants)
    (s : Schedule) (j : ℕ) (h : ℝ) (hh : 0 < h)
    (taper : ℝ → ℝ) (htaper : Measurable taper) (small wide : Plateau)
    (hedge : 2 * small.edge j ≤ wide.edge j)
    (hunit : ∀ u, 0 ≤ taper u ∧ taper u ≤ 1)
    (hband : ∀ u, (s.band j)^2 < r j * u → taper u = 0)
    (B : MeshSpace P → ℝ) (hB : ContDiff ℝ 2 B) (hcomp : HasCompactSupport B)
    (A : RegularCutPairAnalysis H ι) :
    let T := small.window ((activeObservable c (s.band j) (r j)).spectral S) j 1
    T * regularTransportedEnergyFitSeed S P c s j h hh taper htaper wide B hB hcomp A * T =
      regularTransportedEnergyFitSeed S P c s j h hh taper htaper small B hB hcomp
        (fun i k => (A i k).comp T) :=
  regularInstalledEnergyFitSeed_narrow S P c s j taper htaper small wide hedge hunit hband B hB hcomp
    (fun i k => (regularPairingSpaceLift S h hh).toContinuousLinearMap.comp (A i k))

/-- Existence of the wide physical analysis and its self-adjoint
transported seed on the original carrier. -/
theorem regularTransportedEnergyFitSeed_exists (S : Sectors H) (P : DS.Modes) (c : Constants)
    (s : Schedule) (j : ℕ) (h : ℝ) (hh : 0 < h)
    (taper : ℝ → ℝ) (htaper : Measurable taper) (wide : Plateau)
    (B : MeshSpace P → ℝ) (hB : ContDiff ℝ 2 B) (hcomp : HasCompactSupport B)
    {L : ℝ} (hL : 0 < L) (probe : ι → Amp) (C : ι → ℝ)
    (hC : ∀ i, 0 ≤ C i) (hBound : ∀ i q p, ‖probe i q p‖ ≤ C i)
    (hMeas : ∀ i p, Measurable fun q => probe i q p)
    (hProbe : ∀ i p, MemLp (fun q => probe i q p) 2 volume)
    (hs : ∀ i q p, q ∉ regularRemovalAnnulus c s j L → probe i q p = 0) :
    ∃ A : RegularCutPairAnalysis H ι, RegularCutPairRealizes S c s j wide probe A ∧
      IsSelfAdjoint (regularTransportedEnergyFitSeed S P c s j h hh taper htaper wide B hB hcomp A) := by
  obtain ⟨A, hA, _⟩ := regularCutPairAnalysis_exists S c s j wide hL probe C hC hBound hMeas hProbe hs
  exact ⟨A, hA, regularTransportedEnergyFitSeed_selfAdjoint ..⟩

private theorem regularPairing_diagonal_window {c : Constants} {x : Realized c}
    {s : Schedule} {J : ℝ} {g : Guard.Cut x s J} (W : Canonical.BH.Windows g) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (j : ℕ) :
    W.energy.window (W.activeEnergy j) j 1 =
      W.energy.window ((activeObservable c (s.band j) (r j)).spectral S) j 1 := by
  let D := W.activeEnergy j
  let E := (activeObservable c (s.band j) (r j)).spectral S
  let m (u : ℝ) : ℂ := ↑(1 - W.energy.taper j (u / 1) : ℝ)
  have hm : IsBoundedBorel m := plateauWindow_borel W.energy j 1
  have hEvent (B : Set ℝ) (hB : MeasurableSet B) (v : x.H.E) : D.P B v = E.P B v := by
    apply S.ext
    intro n
    have h₁ := W.low j B hB n v
    have h₂ := active_diagonal S hF s j B hB n v
    rw [hF] at h₁ h₂
    filter_upwards [h₁, h₂] with q hk hl
    exact funext fun p => (hk p).trans (hl p).symm
  have hLaw (v : x.H.E) : D.law v = E.law v := by
    let := D.finite v
    let := E.finite v
    apply Measure.ext
    intro B hB
    rw [← ENNReal.ofReal_toReal (measure_ne_top (D.law v) B),
      ← ENNReal.ofReal_toReal (measure_ne_top (E.law v) B), ← measureReal_def, ← measureReal_def,
      D.mass v B hB, E.mass v B hB, hEvent B hB v]
  have hEntry (N : Spectrum x.H) (u v : x.H.E) :
      ⟪u, N.bounded m v⟫_ℂ = polarized N.law m u v := by
    have hu := graphBounded N hm u
    have hv := graphBounded N hm v
    rw [← graphValue hv hv.choose]
    exact N.integral m hm.1 ⟨u, hu.choose⟩ ⟨v, hv.choose⟩
  change D.bounded m = E.bounded m
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [hEntry D, hEntry E, funext hLaw]

/-- The literal installed compression uses the chosen transported seed
and the same sectorwise narrow energy window on both sides. -/
theorem regularCompression_transportedFit_exists {c : Constants} {x : Realized c}
    {s : Schedule} {J : ℝ} (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hs : 0 < s.floor) (hJ : 0 < J) (baseMin : ℝ) (energy wide counts : Plateau)
    (P : ℕ → DS.Modes) (taper : ℕ → ℝ → ℝ) (htaper : ∀ j, Measurable (taper j))
    (B : ∀ j, MeshSpace (P j) → ℝ) (hB : ∀ j, ContDiff ℝ 2 (B j))
    (hcomp : ∀ j, HasCompactSupport (B j))
    (A : ℕ → RegularCutPairAnalysis x.H ι) (D Z : ℕ → Op x.H)
    (hD : ∀ j, IsSelfAdjoint (D j)) (hZ : ∀ j, IsSelfAdjoint (Z j))
    (hsmall : subpower atTop r (fun j => ‖D j‖) 0) :
    ∃ d : Canonical.BH.Compression x J s, baseMin ≤ d.guard.base ∧ d.guard.steps = guardSteps ∧
      d.guard.w = selectorWeight ∧ GuardInput S d.guard d.P d.G ∧
      d.windows.energy = energy ∧ d.windows.counts = counts ∧ regularFormPriceBounds d.P d.C ∧
      ∀ j,
        let T := energy.window ((activeObservable c (s.band j) (r j)).spectral S) j 1
        let U := counts.window x.F.number j ((r j) ^ 2)
        let K := regularTransportedEnergyFitSeed S (P j) c s j c.hbar c.quantum
          (taper j) (htaper j) wide (B j) (hB j) (hcomp j) (A j)
        (d.windows.fit j).operator = everywhere (T * K * T) ∧
          d.windows.correction j = T * D j * T ∧ d.Z j = U * Z j * U := by
  let K (j : ℕ) := regularTransportedEnergyFitSeed S (P j) c s j c.hbar c.quantum
    (taper j) (htaper j) wide (B j) (hB j) (hcomp j) (A j)
  have hK (j : ℕ) : IsSelfAdjoint (K j) := regularTransportedEnergyFitSeed_selfAdjoint ..
  obtain ⟨d, hbase, hsteps, hw, hI, henergy, hcounts, hprice, hseed⟩ :=
    regularCompressionWithPrice_exists S hF hs hJ baseMin energy counts K D Z hK hD hZ hsmall
  refine ⟨d, hbase, hsteps, hw, hI, henergy, hcounts, hprice, ?_⟩
  intro j
  have hIdentified := hseed j
  dsimp only at hIdentified
  rw [regularPairing_diagonal_window d.windows S hF j, henergy, hcounts] at hIdentified
  exact hIdentified

end QG.Scalar.Fields
