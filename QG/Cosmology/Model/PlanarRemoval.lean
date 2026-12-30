import QG.Cosmology.Model.Expanding

/-! Cutoff removal in Theorem 17(i). Both annular counts, graph domains, conformal wait and
work at the true bottom. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical

namespace DS

variable {p : Plane} {H : Hilbert} {c : Constants}

def propagates (U : ℝ → ℝ → Unitary H H) (A : ℝ → Spectrum H) : Prop :=
  (∀ s ∈ future, ∀ t ∈ future, ∀ r ∈ future, ∀ v, U t r (U s t v) = U s r v) ∧
  ∀ s ∈ future, ∀ v,
    ContinuousOn (fun t => U s t v) future ∧
    (v ∈ (A s).operator.domain → ∀ t ∈ future, ∃ y,
      Graph (A t).operator (U s t v) y ∧
      HasDerivWithinAt (fun r => U s r v) (-Complex.I • y) future t)

variable (w : World p)

def division (i : Set ℝ) : Prop :=
  i = reserve w.L ∨ i = searchBand w.L ∨ i = w.G.loc.slots.completion ∨
  i = w.parity.tensor ∨ i = w.parity.auxiliary ∨ i = w.parity.spare ∨
  i = w.G.shell ∨ i = fitBand w ∨ (∃ j, i = w.G.loc.slots.flag j) ∨
  ∃ r, dyadic r ∧ i = Set.Ico r (2*r)

def respects (f : Amp) :=
  (∃ a b : ℝ, 0 < a ∧ a < b ∧ restrictTo (Set.Icc a b) f =ᵐ[volume] f) ∧
    ∀ I, division w I → restrictTo I f =ᵐ[volume] f ∨ restrictTo I f =ᵐ[volume] 0

abbrev Counts := ℕ × ℕ

/-- Finite displacements use the symplectic form of the retained labels. -/
def projectedWeyl (P : Modes) (U : Rep H) : Prop :=
  (∀ f, Amplitude f → U f = U (P.project f)) ∧
  (∀ f g, Amplitude f → Amplitude g → ∀ v,
    U f (U g v) = cis (-(pairAmp (P.project f) (P.project g)).im) • U (f+g) v) ∧
  ∀ f g, L2Limit (atTop : Filter ℕ) f g → ∀ v,
    Tendsto (fun i => U (f i) v) atTop (𝓝 (U g v))

def emptyModes : Modes where
  d := 0
  b := Fin.elim0
  valid i := Fin.elim0 i
  ortho i _ := Fin.elim0 i

theorem emptyDisplacement (H : Hilbert) :
    projectedWeyl emptyModes (fun _ => LinearIsometryEquiv.refl ℂ H.E) := by
  refine ⟨fun _ _ => rfl, ?_, fun _ _ _ _ => tendsto_const_nhds⟩
  intro f g _ _ v
  have zero (u : Amp) : emptyModes.project u = 0 := by
    change (∑ i : Fin 0, pairAmp (emptyModes.b i) u • emptyModes.b i) = 0
    simp
  rw [zero, zero]
  simp [pairAmp, cis]

theorem projectedWeyl.onSpan {P : Modes} {U : Rep H} (h : projectedWeyl P U)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (pf : P.project f =ᵐ[volume] f) (pg : P.project g =ᵐ[volume] g) (v : H.E) :
    U f (U g v) = cis (-(pairAmp f g).im) • U (f+g) v := by
  have same : pairAmp (P.project f) (P.project g) = pairAmp f g := by
    apply integral_congr_ae
    filter_upwards [pf, pg] with k hk hl
    simp only [hk, hl]
  rw [h.2.1 f g hf hg v, same]

structure Stage (i : Counts) where
  P : Modes
  dim : P.d = i.1 + i.2
  rows : ∀ j, respects w (P.b j) ∧ if j.val < i.1 then TensorOnly (P.b j) else ScalarOnly (P.b j)
  H : Hilbert
  J : Iso H w.H
  occupations : ∀ f, Amplitude f → projector J (w.F.expVec f) = w.F.expVec (P.project f)
  raw : ℝ → Spectrum H
  compression : ∀ u ∈ future, ∀ v y, Graph (raw u).operator v y ↔
    ∃ h, Graph (w.G.raw u).operator (J v) h ∧ J.toContinuousLinearMap.adjoint h = y
  infimum : ℝ → ℝ
  unshifted : ∀ u ∈ future, bottom (raw u) (infimum u)
  attained : ∀ u ∈ future, ∃ v : H.E, ‖v‖ = 1 ∧ (raw u).P {infimum u} v = v
  charge : ℝ → Spectrum H
  subtract : ∀ u ∈ future, (charge u).operator = shifted (raw u) (infimum u)
  U : ℝ → ℝ → Unitary H H
  dynamics : propagates U charge
  displace : ℝ → Rep H
  projected : ∀ t ≥ start, projectedWeyl P (displace t)
  rotation : ∀ t ≥ start, ∃ V : Unitary H H, ∀ f, Amplitude f → ∀ v,
    J (V.symm (displace t f (V v))) = w.F.D (P.project f) (J v)

def countLimit : Prop :=
  ∃ A : ∀ i, Stage w i,
    (∀ᶠ i in atTop, (A i).P.project w.parity.h =ᵐ[volume] w.parity.h) ∧
    (∀ i j, i ≤ j → ∀ k, (A j).P.project ((A i).P.b k) =ᵐ[volume] (A i).P.b k) ∧
    (∀ f, Amplitude f → Amplitude (weightedAmp f (fun k => Real.sqrt ‖k‖)) →
      L2Limit atTop (fun i => weightedAmp ((A i).P.project f) (fun k => Real.sqrt (1+‖k‖)))
        (weightedAmp f (fun k => Real.sqrt (1+‖k‖)))) ∧
    (∀ u ∈ future, Tendsto (fun i => (A i).infimum u) atTop (𝓝 (w.G.infimum u))) ∧
    (∀ s ∈ future, ∀ t ∈ future, ∀ v, Tendsto (fun i =>
        (A i).J ((A i).U s t ((A i).J.toContinuousLinearMap.adjoint v)))
      atTop (𝓝 (w.U s t v))) ∧
    ∀ t ≥ start, ∀ f, Amplitude f → ∀ v, Tendsto (fun i =>
        (A i).J ((A i).displace t f ((A i).J.toContinuousLinearMap.adjoint v)))
      atTop (𝓝 (physical w t f v))

def work (t : ℝ) :=
  |deriv (fun r => rawMean (w.G.Hubble r) (blank w (date t))) t|

def prices (C : ℝ) : Prop :=
  propagates w.U w.G.charge ∧
  (∀ᵐ t ∂volume.restrict (Set.Ici start),
    DifferentiableAt ℝ (fun r => rawMean (w.G.Hubble r) (blank w (date t))) t) ∧
  IntegrableOn (work w) (Set.Ici start) ∧
  (∀ u ∈ future, let A := w.G.charge u
    A.nonnegative ∧ A.operator.domain = w.F.energy.operator.domain ∧
    A.root.domain = (w.F.energy.power (1/2)).domain ∧
    blank w u ∈ A.root.domain ∧
    rawMean w.F.energy (blank w u) + rawMean A (blank w u) +
      (∫ t in Set.Ici start, work w t) ≤ C * price w.L ∧
    ∀ v : A.root.domain,
      rawMean w.F.energy v / 2 - C * price w.L * ‖(v : w.H.E)‖^2 ≤ rawMean A v ∧
      rawMean A v ≤ 2 * rawMean w.F.energy v + C * price w.L * ‖(v : w.H.E)‖^2) ∧
  (∀ t ≥ start, ∀ v : w.F.energy.root.domain,
    wait w start t v ∈ w.F.energy.root.domain ∧
    rawMean w.F.energy (wait w start t v) ≤ C*(1+x t^(-1/10:ℝ))*
      (rawMean w.F.energy v + price w.L * ‖(v : w.H.E)‖^2)) ∧
  ∀ f, highBand w.high f →
    (∀ t ≥ start, physical w t f = w.F.D f) ∧
    ∀ s ∈ future, ∀ t ∈ future, ∀ v, w.U s t (w.F.D f v) =
      w.F.D (freeFlight (t-s) f) (w.U s t v)

def removal (d : Family c) :=
  planar d.p ∧ fitLimit d ∧ ∃ C > 0, ∀ᶠ L in atTop,
    (d.world L).L = L ∧ countLimit (d.world L) ∧ prices (d.world L) C ∧
    ∀ t ≥ start, Weyl (physical (d.world L) t)

end DS

end QG.ScalarModel
