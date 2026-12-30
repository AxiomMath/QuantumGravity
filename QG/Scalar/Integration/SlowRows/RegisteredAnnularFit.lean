import QG.Scalar.Integration.SlowRows.RegisteredAnnularRows
import QG.Scalar.Integration.SlowRows.RegisteredShellFineTrial
import QG.Scalar.Integration.SlowRows.RegisteredShellTrial
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPhaseCompletion

/-! Annular shell rows on the original registered energy edges and retained count class. -/

noncomputable section

open MeasureTheory Set Filter
open scoped Classical Topology

namespace QG.Scalar.Integration

open ScalarModel Canonical Canonical.RadialDelay Canonical.UpperClock Recognition
open QG.Scalar.Scattering
open private smallLegCount countClass countClass_measurable countClass_perm
  from QG.Scalar.Integration.SlowRows.RegisteredUpperFit
open private fockSectorCoordinates from QG.Scalar.Scattering.Radial.FockRadialAssembly

variable {c : Constants} {x : Realized c} {M : UpperMesh}

/-- The actual small-leg cutoff used by the installed retained class. -/
def registeredSmallLegSet (c : Constants) (B : CellReserve.Blocks M) (j : ℕ) : Set Space3 :=
  {k | legEnergy c k < (B.d j) ^ (-4 : ℤ)}

theorem registeredSmallLegSet_measurable (c : Constants) (B : CellReserve.Blocks M) (j : ℕ) :
    MeasurableSet (registeredSmallLegSet c B j) :=
  measurableSet_lt (CellRegion.legEnergy_measurable c) measurable_const

def registeredSmallLegClasses (B : CellReserve.Blocks M) (j : ℕ) : Option ℕ → Set ℕ
  | none => {p | (p : ℝ) ≤ (B.d j)^8}
  | some p => {k | (B.d j)^8 < (p : ℝ) ∧ k = p}

/-- Both the coarse class and each higher exact class are events of the
same physical count spectrum on the original Fock space. -/
theorem upperCountClass_eq_countSpectrum (x : Realized c) (B : CellReserve.Blocks M)
    (j : ℕ) (m : Option ℕ) :
    upperCountClass x B j m =
      (trialActiveCountSpectrum x.F (registeredSmallLegSet_measurable c B j)).P
        (registeredSmallLegClasses B j m) := by
  let U := registeredSmallLegSet c B j
  let hU := registeredSmallLegSet_measurable c B j
  let T := trialActiveCountObservable hU
  let s := registeredSmallLegClasses B j m
  have hs : MeasurableSet s := MeasurableSet.of_discrete
  ext v : 1
  apply wave_extensionality x.F
  intro n
  have hEvent : T.value n ⁻¹' s = countClass c (B.d j) m n := by
    ext k
    cases m <;> rfl
  have ht := T.spectral_event (fockSectorCoordinates x.F) s hs n v
  change x.F.wave n ((trialActiveCountSpectrum x.F hU).P s v) =ᵐ[volume]
    (T.value n ⁻¹' s).indicator (x.F.wave n v) at ht
  rw [hEvent] at ht
  exact (CellRegion.shellSetProjection_wave x (countClass c (B.d j) m)
    (countClass_measurable c (B.d j) m) (countClass_perm c (B.d j) m) n v).trans ht.symm

/-- Intersect the original high class with a literal total count. The projection is exactly
the physical two-count projection at that cutoff. -/
theorem registeredHighCount_originalProjection (x : Realized c) (B : CellReserve.Blocks M)
    (j p q : ℕ) (hp : (B.d j)^8 < (p : ℝ)) :
    x.F.number.P {((p+q : ℕ) : ℝ)} * upperCountClass x B j (some p) =
      trialAnnularProjection x.F (registeredSmallLegSet_measurable c B j) p q := by
  rw [upperCountClass_eq_countSpectrum]
  have hs : registeredSmallLegClasses B j (some p) = {p} := by
    ext k
    simp [registeredSmallLegClasses, hp]
  rw [hs]
  rfl

section Shell

/-- One split component, with its uniform count bound and fixed physical
annulus and window. -/
structure AnnularSplitTerm (x : Realized c) where
  region : Set Space3
  measurable : MeasurableSet region
  outCount : ℕ
  inCount : ℕ
  rows : ℝ → AnnularLabelledRows region outCount inCount
  switch : ℝ → ℝ
  radius : ℝ
  switchBound : ∀ u, |switch u| ≤ 1
  uniformBound : ℝ
  nonnegative : 0 ≤ uniformBound
  uniform : ∀ t, (rows t).bound ≤ uniformBound
  splitLimit : ∀ z (v : x.H.E),
    Tendsto (fun t => (rows t).physical measurable z v) (cocompact ℝ) (𝓝 0)

def AnnularSplitTerm.applied (A : AnnularSplitTerm x) (t : ℝ) : Op x.H :=
  (A.rows t).windowed A.measurable A.switch A.radius

theorem AnnularSplitTerm.tendsto (A : AnnularSplitTerm x) (v : x.H.E) :
    Tendsto (fun t => A.applied t v) (cocompact ℝ) (𝓝 0) :=
  AnnularLabelledRows.windowed_tendsto A.measurable A.rows A.switch A.radius
    A.nonnegative A.uniform v A.splitLimit

/-- The original energy-compressed shell after free evolution is the exact
sum of its split components. Creation and annihilation counts can vary
between components. -/
structure AnnularShellDecay (x : Realized c) (Q : Op x.H) where
  terms : ℕ
  component : Fin terms → AnnularSplitTerm x
  exactFree : ∀ t v, (∑ j, (component j).applied t v) = Q (x.F.free t v)

theorem AnnularShellDecay.decaysOnFree {Q : Op x.H} (A : AnnularShellDecay x Q) :
    CellFrame.decaysOnFree x Q := by
  intro out v
  have h : Tendsto (fun t => ∑ j : Fin A.terms, (A.component j).applied t v) (cocompact ℝ) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum (Finset.univ : Finset (Fin A.terms)) (fun j _ => (A.component j).tendsto v)
  have hend : (if out then atTop else atBot : Filter ℝ) ≤ cocompact ℝ := by
    cases out
    · exact atBot_le_cocompact
    · exact atTop_le_cocompact
  exact (h.mono_left hend).congr (fun t => A.exactFree t v)

variable {scale price : ℝ} {C : ℕ → Op x.H} (D : TrialShellBounds x.F.energy C scale price)

/-- Keep the original finite summands and full cap at each edge. The
spatial law is requested on exactly the terms used by the rounded cut. -/
theorem shellBoundaryTests_of_annularRows (b : ℝ)
    (spatial : ∀ k ∈ coarseBoundaryShells D b,
      Commute (coarseBoundaryShell x C b k) (coarseSpatialCut x b))
    (rows : ∀ k ∈ coarseBoundaryShells D b, AnnularShellDecay x (coarseBoundaryShell x C b k)) :
    ShellBoundaryTests D b :=
  ⟨spatial, fun k hk => (rows k hk).decaysOnFree⟩

variable {ϑ : LogMass.Cutoff} {d : Design c M} {V : CellReserve.Data x M ϑ}
  (F : Fit d V) (j : ℕ) (m : Option ℕ)

local notation "edge(" k ")" => c.mass * M.edge k
local notation "retained" => F.X * upperCountClass x V.blocks j m

/-- The count-summed shell dispersion supplies the two original boundary
tests. The equality of retained joint spectral discrepancies remains the
literal matching premise for the installed fit. -/
def registeredAnnularRoundedCell (sLower sUpper : ℝ)
    (spatial : ∀ e ∈ ({j, j+1} : Finset ℕ), ∀ k ∈ coarseBoundaryShells D edge(e),
      Commute (coarseBoundaryShell x C edge(e) k) (coarseSpatialCut x edge(e)))
    (rows : ∀ e ∈ ({j, j+1} : Finset ℕ), ∀ k ∈ coarseBoundaryShells D edge(e),
      AnnularShellDecay x (coarseBoundaryShell x C edge(e) k))
    (hMatch :
      let hl := shellBoundaryTests_of_annularRows D edge(j) (spatial j (by simp)) (rows j (by simp))
      let hu := shellBoundaryTests_of_annularRows D edge(j+1) (spatial (j+1) (by simp)) (rows (j+1) (by simp))
      retained * (installedUpperJointCut F edge(j+1) - (registeredShellBoundary D M (j+1) sUpper hu).cut) =
        retained * (installedUpperJointCut F edge(j) - (registeredShellBoundary D M j sLower hl).cut)) :
    RegisteredRoundedCell F j m :=
  registeredShellRoundedCell D F j m sLower sUpper
    (shellBoundaryTests_of_annularRows D edge(j) (spatial j (by simp)) (rows j (by simp)))
    (shellBoundaryTests_of_annularRows D edge(j+1) (spatial (j+1) (by simp)) (rows (j+1) (by simp)))
    hMatch

/-- The resulting retained comparison is on the fine trial's two actual
physical energy edges when the registered fit uses that joint spectrum. -/
theorem registeredAnnularRoundedCell_physicalEdges (E : RegisteredRoundedCell F j m)
    {A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower}
    (T : RegisteredShellFineTrial (d := d) (V := V) A D) (hFlat : F.flat = T.joint) :
    retained * T.joint.P {p | max p.1 ‖p.2‖ ∈ Ico edge(j) edge(j+1)} =
      retained * (E.upper.cut - E.lower.cut) := by
  rw [← T.fineCell_physicalEdges j, ← hFlat]
  exact E.cell_eq

end Shell

section Signed

/-- A single count-shift component in the finite physical shell sum. -/
structure AnnularPhysicalWindow (x : Realized c) where
  region : Set Space3
  measurable : MeasurableSet region
  outCount : ℕ
  inCount : ℕ
  row : AnnularLabelledRows region outCount inCount
  switch : ℝ → ℝ
  radius : ℝ
  switchBound : ∀ u, |switch u| ≤ 1

def AnnularPhysicalWindow.forward (A : AnnularPhysicalWindow x) : Op x.H :=
  A.row.windowed A.measurable A.switch A.radius

def AnnularPhysicalWindow.reverse (A : AnnularPhysicalWindow x) : Op x.H :=
  A.row.reverse.windowed A.measurable A.switch A.radius

theorem AnnularPhysicalWindow.forward_adjoint (A : AnnularPhysicalWindow x) :
    A.forward.adjoint = A.reverse :=
  A.row.windowed_adjoint A.measurable A.switch A.radius A.switchBound

variable {ι : Type*} {l : Filter ι} [l.NeBot] {G H : Hilbert}
  (J : PhaseRealization l G x.H) (K : PhaseRealization l H x.H)

/-- Complete the signed comparison of the sum of the literal windowed
components and all their reversed adjoints. Matching on the retained
class uses the concrete double-compressed finite shell. -/
theorem registeredAnnularShell_signed
    {M : UpperMesh} {ϑ : LogMass.Cutoff} {d : Design c M} {V₀ : CellReserve.Data x M ϑ}
    (F : Fit d V₀) (j : ℕ) (m : Option ℕ) (upper : Bool)
    {scale price : ℝ} {C : ℕ → Op x.H} (shells : TrialShellBounds x.F.energy C scale price)
    (k : coarseBoundaryShells shells (c.mass * M.edge (if upper then j+1 else j)))
    {count : ℕ} (terms : Fin count → AnnularPhysicalWindow x)
    (hMatch : let P := F.X * upperCountClass x V₀.blocks j m
      (∑ i, (terms i).forward) =
        P * coarseBoundaryShell x C (c.mass * M.edge (if upper then j+1 else j)) k * P.adjoint)
    (D D' : ℕ → Op x.H) (B : ℕ → G.E →L[ℂ] H.E) (B' : ℕ → H.E →L[ℂ] G.E)
    {N N' : ℝ} (hBound : ∀ n, ‖D n‖ ≤ N) (hBound' : ∀ n, ‖D' n‖ ≤ N')
    (hFinite : ∀ n, J.Intertwines K (D n) (B n))
    (hFinite' : ∀ n, K.Intertwines J (D' n) (B' n))
    (hTail : J.OutputTails (∑ i, (terms i).forward) D)
    (hTail' : K.OutputTails (∑ i, (terms i).reverse) D') :
    let P := F.X * upperCountClass x V₀.blocks j m
    let A := P * coarseBoundaryShell x C (c.mass * M.edge (if upper then j+1 else j)) k * P.adjoint
    ∃ L : G.E →L[ℂ] H.E, ‖L‖ ≤ ‖A‖ ∧ J.Intertwines K A L ∧
      K.Intertwines J (∑ i, (terms i).reverse) L.adjoint ∧
      (∀ v, Tendsto (fun n => B n v) atTop (𝓝 (L v))) ∧
      (∀ w, Tendsto (fun n => B' n w) atTop (𝓝 (L.adjoint w))) := by
  have hReverse : (∑ i, (terms i).forward).adjoint = ∑ i, (terms i).reverse := by
    simp only [map_sum, AnnularPhysicalWindow.forward_adjoint]
  dsimp only at hMatch ⊢
  rw [← hMatch]
  rw [← hReverse] at hTail' ⊢
  exact J.exists_fullOutput_adjoint_intertwining K _ D B D' B'
    hBound hBound' hFinite hFinite' hTail hTail'

end Signed
end QG.Scalar.Integration
