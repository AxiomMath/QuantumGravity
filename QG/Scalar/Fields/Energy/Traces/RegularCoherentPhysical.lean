import QG.Scalar.Fields.Energy.Traces.RegularCoherentFit
import QG.Boson.Removal.Modes
import QG.Canonical.BlackHoles.FractionSymbol

/-! Exact native coordinate and wave equations for the remaining physical fit suppliers. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel BH Boson QG.Canonical.BH.FractionSymbol

open private modeProject_pair from QG.Scalar.Fields.Energy.Traces.RegularCoherentProjection

variable {H : Hilbert} {ι : Type*}

/-- The physical normalized cut pair removal, stated on the original sector
waves. Translation of the removed modes is inverse to translation of the
entering vector. Each surviving sector uses the native Lebesgue and spin
counting measures. -/
def RegularCutPairRealizes (S : Sectors H) (c : Constants) (s : Schedule) (j : ℕ)
    (wide : Plateau) (probe : ι → Amp) (A : RegularCutPairAnalysis H ι) : Prop :=
  let η := wide.window ((activeObservable c (s.band j) (r j)).spectral S) j 1
  ∀ i k v, ∀ᵐ y : Space3 ∂volume,
    ∀ n, ∀ᵐ q : Shell n ∂volume, ∀ p : Spins n,
      S.wave n (A i k v y) q p =
        (∫ a : Removal.Modes 2,
          conj (DS.translate (-y) (probe i) (a.1 0) (a.2 0) *
            DS.translate (-y) (probe k) (a.1 1) (a.2 1)) *
              Removal.raw (S.wave (2 + n) (η v)) a (q, p) ∂(Removal.dm 2)) /
          ((r j : ℂ) ^ 2)

theorem regularCutPairRealizes_unique (S : Sectors H) (c : Constants) (s : Schedule) (j : ℕ)
    (wide : Plateau) (probe : ι → Amp) {A A' : RegularCutPairAnalysis H ι}
    (hA : RegularCutPairRealizes S c s j wide probe A)
    (hA' : RegularCutPairRealizes S c s j wide probe A') : A = A' := by
  funext i k
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  filter_upwards [hA i k v, hA' i k v] with y h h'
  apply S.ext
  intro n
  filter_upwards [h n, h' n] with q hq hq'
  exact funext fun p => (hq p).trans (hq' p).symm


/-- The same wide analysis map supplies the exact narrow analysis by
composition with the installed narrow plateau. -/
theorem regularCutPairRealizes_narrow (S : Sectors H) (c : Constants) (s : Schedule) (j : ℕ)
    (small wide : Plateau) (hedge : 2 * small.edge j ≤ wide.edge j)
    (probe : ι → Amp) (A : RegularCutPairAnalysis H ι)
    (hA : RegularCutPairRealizes S c s j wide probe A) :
    let T := small.window ((activeObservable c (s.band j) (r j)).spectral S) j 1
    RegularCutPairRealizes S c s j small probe (fun i k => (A i k).comp T) := by
  let D := (activeObservable c (s.band j) (r j)).spectral S
  let T := small.window D j 1
  let U := wide.window D j 1
  have hmul (v : H.E) : U (T v) = T v :=
    DFunLike.congr_fun (regularPlateau_absorb D small wide j 1 hedge).1 v
  change RegularCutPairRealizes S c s j small probe (fun i k => (A i k).comp T)
  dsimp only [RegularCutPairRealizes]
  intro i k v
  have hw := hA i k (T v)
  have hmul' := hmul v
  dsimp only [U, T, D] at hw hmul' ⊢
  rw [hmul'] at hw
  exact hw

/-- The orthogonal mode coordinates keep every row of the actual finite mesh.
The mesh may be a contraction defined by a Gram matrix. -/
theorem regularMesh_project_modes (P : DS.Modes)
    (M : Matrix (Fin P.d) (Fin P.d) ℂ) (z : Amp) :
    meshProject P M (P.project z) = meshProject P M z := by
  simp only [meshProject, modeProject_pair]

/-- This is the local energy symbol in the coherent coordinates. The mesh
enters inside the localization; the coherent projector retains spectators. -/
def regularEnergyMeshLocal (P : DS.Modes) (M : Matrix (Fin P.d) (Fin P.d) ℂ)
    (localEnergy : Amp → ℝ) (z : EuclideanSpace ℂ (Fin P.d)) : ℝ :=
  localEnergy (meshProject P M (P.vector z))

theorem regularEnergyMeshLocal_at_label (P : DS.Modes) (M : Matrix (Fin P.d) (Fin P.d) ℂ)
    (localEnergy : Amp → ℝ) (z : Amp) :
    regularEnergyMeshLocal P M localEnergy (WithLp.toLp 2 (fun i => pairAmp (P.b i) z)) =
      localEnergy (meshProject P M z) := by
  change localEnergy (meshProject P M (P.project z)) = _
  rw [regularMesh_project_modes]

end QG.Scalar.Fields
