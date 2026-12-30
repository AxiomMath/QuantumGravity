import QG.Cutoffs.BandEntries
import QG.Cutoffs.Closure
import QG.Spectral.RelativeCut

/-! Pass the two core inequalities at order one to both maximal
domains. The additive shift includes the actual minimum. -/

noncomputable section
open Filter
namespace QG.Cutoffs
open ScalarModel Oscillator Spectral Recognition QG.Geometry

variable {n g s : ℕ} {hbar : ℝ} {H : Hilbert} {hh : 0 < hbar}
    {U : H.E ≃ₗᵢ[ℂ] Osc n} {P : Expansion n}
    {A : ScalarModel.Oscillator H hbar g s}

theorem shiftOneGraph (A : ScalarModel.Oscillator H hbar g s) (x y : H.E) :
    Graph (A.dyn.energy.power 1) x (y + (1-A.bottom) • x) ↔ Graph A.raw x y := by
  rw [show y + (1-A.bottom) • x = (y - A.bottom • x) + x by
    rw [sub_smul,one_smul]; abel]
  rw [powerOne,A.shifted,sub_add_cancel]

theorem shiftOneCore {X : Set H.E} (hc : IsGraphCore A.raw X) :
    IsGraphCore (A.dyn.energy.power 1) X := by
  intro x y
  constructor
  · intro hg
    have hx : Graph A.raw x (y - (1-A.bottom) • x) :=
      (shiftOneGraph A _ _).mp (by rwa [sub_add_cancel])
    obtain ⟨v,u,hu,hv,ht⟩ := hc.approximate hx
    have hl := hv.prodMk_nhds (ht.add (hv.const_smul (1-A.bottom)))
    rw [sub_add_cancel] at hl
    exact mem_closure_of_tendsto hl (.of_forall fun i =>
      ⟨(hu i).1, (shiftOneGraph A _ _).mpr (hu i).2⟩)
  · exact fun hxy => graphMem.mpr (closure_minimal
      (t := ((A.dyn.energy.power 1).graph : Set (H.E × H.E)))
      (fun _ hp => graphMem.mp hp.2) (powerClosed _ _) hxy)

theorem weightOneGraph (d : Occupation n → ℝ) (p : CorePoly n) :
    Graph ((weightSpectrum (occupationBasis hh U) d).power 1)
      (core hh U p) (core hh U (weight hh U d p)) := by
  rw [weightGraph]
  intro i
  rw [Real.rpow_one]
  exact ((basisGraph _ d freqMeas _ _).mp (weight_graph hh U d p)) i

private theorem extendOne {E F : Spectrum H} {C : ℝ}
    (hc : IsGraphCore (E.power 1) (Set.range (core hh U))) (hC : 0 ≤ C)
    (h : ∀ p, ∃ y z,
      Graph (E.power 1) (core hh U p) y ∧ Graph (F.power 1) (core hh U p) z ∧ ‖z‖ ≤ C * ‖y‖) :
    PowerEstimate E F 1 1 C := by
  intro v w hv
  apply extendGraphBound (E := (core hh U).range) hc (powerClosed F 1)
    (ContinuousLinearMap.id ℂ _) hC _ hv
  rintro _ ⟨p,rfl⟩ u hu
  obtain ⟨y,z,hy,hz,hb⟩ := h p
  exact ⟨z,hz,(graphUnique hy hu) ▸ hb⟩

namespace RadialTests

variable (R : RadialTests hh U P) {b : Series} {k : ℕ} {w : Wall}

def Matches (b : Series) (k : ℕ) (w : Wall) (A : ScalarModel.Oscillator H hbar g s) : Prop :=
  HermiteClosure hh U ((core hh U).comp
    (polyQuant hbar (addWall b (2*(R.K+k)) w (P.jet (2*(R.K+k)))))) A.raw

variable {R}

theorem Matches.graph (h : R.Matches b k w A) (p : CorePoly n) :
    Graph (A.dyn.energy.power 1) (core hh U p) (core hh U (R.extended b k w A.bottom p)) := by
  rw [extended,LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
    map_add,map_smul,Complex.coe_smul]
  exact (shiftOneGraph A _ _).mpr (HermiteClosure.graph h p)

theorem Matches.columns (h : R.Matches b k w A) :
    MatrixColumns (A.dyn.energy.power 1) (occupationBasis hh U)
      (coreEntry hh U (R.extended b k w A.bottom)) :=
  coreEntry_columns hh U h.graph

theorem Matches.compare (h : R.Matches b k w A) {C : ℝ} (hC : 0 ≤ C)
    (hn : ∀ p,
      let y := core hh U (R.extended b k w A.bottom p)
      let z := core hh U (weight hh U (R.axis b k w) p)
      ‖z‖ ≤ C * ‖y‖ ∧ ‖y‖ ≤ C * ‖z‖) :
    DiagonalComparison (A.dyn.energy.power 1) (occupationBasis hh U)
      (R.axis b k w) (max 1 (max C C)) := by
  have hd := weightCore (occupationBasis hh U) (R.axis b k w) 1
  rw [span_occupationBasis] at hd
  exact DiagonalComparison.ofPowers (fun i => R.scaledOne _ _ _ (level i))
    (extendOne (shiftOneCore (HermiteClosure.isCore h)) hC
      (fun p => ⟨_,_,h.graph p,weightOneGraph _ p,(hn p).1⟩))
    (extendOne (hh := hh) (U := U) hd hC
      (fun p => ⟨_,_,weightOneGraph _ p,h.graph p,(hn p).2⟩))

end RadialTests
end QG.Cutoffs
