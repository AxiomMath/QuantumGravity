import QG.Scalar.Laboratory.Communication.Probes.ShearPlane
import QG.Scalar.Laboratory.Communication.Probes.PlaneDouble
import QG.Scalar.Laboratory.Communication.Probes.SymbolSums
import QG.Scalar.Laboratory.Communication.Probes.NormalPrices

/-! All remaining prices can be tested on free momentum integrals.
The single open leg comes from the mixed derivative contraction.
The two open legs contract across the physical screen. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral
open Canonical.AppliedStress (timeBump centerBump)

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {H : Hilbert} {S : Sectors H} {R : Smoothing}

open ProbeTerm

def openLeg (s : ℝ) (f g : Amp) : Amp := polarShift (freeFlight s f) (freeFlight s g)

def planePair (L : PlaneFamily) : SplitSymbol := fun n p f g =>
  let F := openLeg p.1 f g
  planes (L n p.2) F F

def planeSingle (c : Constants) (R : Smoothing) (j : Axis) (L : PlaneFamily) : SplitSymbol :=
  fun n p f g =>
    let d := amplitude c.hbar (labSplitAxes c 1 (labSplitBump R n p.2) j.succ)
    planes (L n p.2) (openLeg p.1 f g) d

def planeDouble (L : PlaneFamily) : SplitSymbol := fun n p f g =>
  let F := openLeg p.1 f g
  planes (L n p.2) F (planeLeg (L n p.2) F)

def PlanePrices (c : Constants) (S : Sectors H) (R : Smoothing) (L : PlaneFamily) : Prop :=
  (∀ j, SymbolPrice c S R (planeSingle c R j L)) ∧
    SymbolPrice c S R (planeDouble L) ∧
    (∀ j, SymbolPrice c S R (linearTerm c R j * planePair L)) ∧
    SymbolPrice c S R (planePair L ^ 2)

theorem PlanePrices.normal {L : PlaneFamily} (h : PlanePrices c S R L) {A : Shear c}
    (hL : ∀ n r, Represents (timeForm A (labSplitBump R n r)) (L n r)) :
    NormalPrices A S R := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  have hEq (n : ℕ) (p : ℝ × Space3) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
      quadraticTerm A R n p f g = planePair L n p f g :=
    (hL n p.2).mean (freeFlight_valid p.1 hf) (freeFlight_valid p.1 hg)
  refine ⟨fun j => ((h₁ j).smul (2 * Complex.I)).congr ?_, h₂.congr ?_,
    fun j => (h₃ j).congr ?_, h₄.congr ?_⟩
  · intro n f g hf hg
    filter_upwards with p
    exact ((hL n p.2).mixed c (labSplitBump R n p.2) j
      (freeFlight_valid p.1 hf) (freeFlight_valid p.1 hg)).symm
  · intro n f g hf hg
    filter_upwards with p
    exact ((hL n p.2).two (freeFlight_valid p.1 hf) (freeFlight_valid p.1 hg)).symm
  · intro n f g hf hg
    filter_upwards with p
    simp only [Pi.mul_apply, hEq n p hf hg]
  · intro n f g hf hg
    filter_upwards with p
    simp only [Pi.pow_apply, hEq n p hf hg]

end QG.Scalar.Measurements.Laboratory
