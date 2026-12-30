import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutADM
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxPhysicalCoordinates

/-! The canonical source coordinates of a developed slice.
The scalar and tensor momentum are computed from the full reduced first
jet. The offer time is the canonical time, with entrance date -1. -/

noncomputable section
open Filter Matrix MeasureTheory Set QG.ScalarModel QG.Canonical QG.Scalar.Geometry
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- The developed configuration used by the coefficients of the stationary density. -/
def developedDensityValues (z : ReducedComponent → ℝ) : DensityValues :=
  let g := reducedMetric z
  ⟨spatialBlock g, ADM.blockLapse g - 1, shiftOf g⟩

/-- The exact canonical density entries of the developed first jet. The
canonical scalar momentum here includes both the shift and lapse. -/
def developedDensityRates (c : Constants) (z : ReducedComponent → ℝ)
    (r : Index → ReducedComponent → ℝ) : DensityRates :=
  let H := developedDensityValues z
  let N := ADM.blockLapse (reducedMetric z)
  let V := H.shift
  let h := H.metric
  let dV (i j : Axis) := fderiv ℝ (fun v => shiftOf (reducedMetric v) j) z (r i.succ)
  let K : Mat3 := Matrix.of fun i j =>
    (r 0 (.inl (i.succ,j.succ)) -
      ∑ k, (V k * r k.succ (.inl (i.succ,j.succ)) + h k j * dV i k + h i k * dV j k)) / (2 * N)
  { metricGrad := fun k i j => r k.succ (.inl (i.succ,j.succ))
    momentum := (Real.sqrt h.det / c.gamma) • (h⁻¹ * K * h⁻¹ - dot3 h⁻¹ K • h⁻¹)
    scalarMomentum := Real.sqrt h.det / N * (r 0 (.inr ()) - ∑ i, V i * r i.succ (.inr ()))
    scalarGrad := fun i => r i.succ (.inr ())
    lapseGrad := fun i => fderiv ℝ (fun v => ADM.blockLapse (reducedMetric v)) z (r i.succ)
    shiftGrad := dV }

/-- A canonical offer date is elapsed time from the entrance at -1. -/
def CarrierUncutEvolution.canonicalDevelopment {c : Constants} {P : ReducedTaylorData c}
    {M : ReducedMassTaylor} {Q ρ : ℝ} {a : ReducedComponent → HarmonicLp 1}
    {v₀ : ReducedRate → CylinderL2} (U : CarrierUncutEvolution c P M Q ρ a v₀)
    (θ : ℝ) : Development :=
  (fun p => (U.development θ).1 (p.1+1,p.2), fun p => (U.development θ).2 (p.1+1,p.2))

private theorem d4_translateEntrance (f : Function4) (k : Index) (p : Four) :
    d4 (fun q : Four => f (q.1+1,q.2)) k p = d4 f k (p.1+1,p.2) := by
  have h := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := p) ((1, 0) : Four)
  have he (q : Four) : q + ((1, 0) : Four) = (q.1+1,q.2) := by
    ext <;> simp
  simp only [he] at h
  exact congrArg (fun L : Four →L[ℝ] ℝ => L (unit4 k)) h

/-- The readouts of the reduced comparison state give the same value and
rate slots as the developed ADM chart on the canonical offer slice. -/
theorem CarrierUncutComparison.developedDensity_selects_actual
    {c : Constants} {P : ReducedTaylorData c} {M : ReducedMassTaylor}
    {Q ρ S B : ℝ} {a : ReducedComponent → HarmonicLp 1} {v₀ : ReducedRate → CylinderL2}
    {U : CarrierUncutEvolution c P M Q ρ a v₀} {u : ℕ → ℝ → CylinderReducedState}
    (C : CarrierUncutComparison S B U u)
    (ha : ∀ (i : Axis) j l, (fun ξ => v₀ (i.succ,j) (l,ξ)) =ᵐ[volume]
      phaseModeDerivative Q i (sourceDensity 2 (a j)) l)
    (θ t : ℝ) (x : Space3) (ht : t+1 ∈ Ioo (-ρ) ρ)
    (hAdm : ∀ p ∈ Ioo (-ρ) ρ ×ˢ (univ : Set Space3),
        let g := (U.development θ).1 p
        (spatialBlock g).PosDef ∧ 0 < ADM.blockLapse g ∧
          g = assemble (spatialBlock g) (ADM.blockLapse g) (shiftOf g))
    (hDiffN : DifferentiableAt ℝ (fun v => ADM.blockLapse (reducedMetric v))
      (fun j => U.configurationField θ j (t+1,x)))
    (hDiffV : ∀ i, DifferentiableAt ℝ (fun v => shiftOf (reducedMetric v) i)
      (fun j => U.configurationField θ j (t+1,x))) :
    let z := fun j => U.configurationField θ j (t+1,x)
    let r (k : Index) (j : ReducedComponent) :=
      (evalMode Q (fun l ξ => U.state (t+1) (.inr (k,j)) (l,ξ)) θ x).re
    let Z := U.canonicalDevelopment θ
    let p : Four := (t,x)
    developedDensityValues z = ⟨spatialBlock (Z.1 p), lapseOf (Z.1 p) - 1, shiftOf (Z.1 p)⟩ ∧
    developedDensityRates c z r =
      ⟨(fun k i j => d4 (fun q => Z.1 q i.succ j.succ) k.succ p),
        densitized c Z.1 p, scalarPi Z p, (fun i => d4 Z.2 i.succ p),
        (fun i => d4 (fun q => lapseOf (Z.1 q)) i.succ p),
        (fun i j => d4 (fun q => shiftOf (Z.1 q) j) i.succ p)⟩ := by
  dsimp only
  let J : Set Four := Ioo (-ρ) ρ ×ˢ univ
  let F (p : Four) (j : ReducedComponent) := U.configurationField θ j p
  let q : Four := (t+1,x)
  let z := F q
  let r (k : Index) (j : ReducedComponent) :=
    (evalMode Q (fun l ξ => U.state (t+1) (.inr (k,j)) (l,ξ)) θ x).re
  let Z := U.canonicalDevelopment θ
  let p : Four := (t,x)
  have hJ : IsOpen J := isOpen_Ioo.prod isOpen_univ
  have hq : q ∈ J := ⟨ht, mem_univ _⟩
  have hJets (j : ReducedComponent) := C.configuration_contDiffOn_two ha θ j
  have hFj (j : ReducedComponent) : DifferentiableAt ℝ (fun p => F p j) q :=
    ((hJets j).1.contDiffAt (hJ.mem_nhds hq)).differentiableAt (by decide)
  have hF : DifferentiableAt ℝ F q := differentiableAt_pi.mpr hFj
  have hr (k : Index) (j : ReducedComponent) : d4 (fun p => F p j) k q = r k j :=
    (hJets j).2.1 q hq k
  have hFRead (k : Index) : (fderiv ℝ F q) (unit4 k) = r k := by
    funext j
    let L : (ReducedComponent → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
    have hd := L.hasFDerivAt.comp q hF.hasFDerivAt
    change (L.comp (fderiv ℝ F q)) (unit4 k) = _
    rw [← hd.fderiv]
    exact hr k j
  have hLapse : ∀ y ∈ J, lapseOf ((U.development θ).1 y) =
      ADM.blockLapse (reducedMetric (F y)) := by
    intro y hy
    let g := (U.development θ).1 y
    obtain ⟨hh, hN, hG⟩ := hAdm y hy
    have he := congrArg lapseOf hG
    rw [Energy.lapseOf_assemble _ _ _ hh hN] at he
    exact he
  have hNEq : (fun y => lapseOf ((U.development θ).1 y)) =ᶠ[𝓝 q]
      fun y => ADM.blockLapse (reducedMetric (F y)) := by
    filter_upwards [hJ.mem_nhds hq] with y hy
    exact hLapse y hy
  have hGradN (k : Index) : d4 (fun y => lapseOf (Z.1 y)) k p =
      fderiv ℝ (fun v => ADM.blockLapse (reducedMetric v)) z (r k) := by
    rw [show (fun y => lapseOf (Z.1 y)) =
        (fun y : Four => lapseOf ((U.development θ).1 (y.1+1,y.2))) from rfl,
      d4_translateEntrance (fun y => lapseOf ((U.development θ).1 y)) k p]
    change fderiv ℝ (fun y => lapseOf ((U.development θ).1 y)) q (unit4 k) = _
    rw [hNEq.fderiv_eq]
    change fderiv ℝ ((fun v => ADM.blockLapse (reducedMetric v)) ∘ F) q (unit4 k) = _
    rw [fderiv_comp q hDiffN hF, ContinuousLinearMap.comp_apply, hFRead]
  have hGradV (k : Index) (i : Axis) : d4 (fun y => shiftOf (Z.1 y) i) k p =
      fderiv ℝ (fun v => shiftOf (reducedMetric v) i) z (r k) := by
    rw [show (fun y => shiftOf (Z.1 y) i) =
        (fun y : Four => shiftOf ((U.development θ).1 (y.1+1,y.2)) i) from rfl,
      d4_translateEntrance (fun y => shiftOf ((U.development θ).1 y) i) k p]
    change fderiv ℝ ((fun v => shiftOf (reducedMetric v) i) ∘ F) q (unit4 k) = _
    rw [fderiv_comp q (hDiffV i) hF, ContinuousLinearMap.comp_apply, hFRead]
  have hGradG (k a b : Index) : d4 (fun y => Z.1 y a b) k p = r k (.inl (a,b)) := by
    rw [show (fun y => Z.1 y a b) =
        (fun y : Four => (U.development θ).1 (y.1+1,y.2) a b) from rfl,
      d4_translateEntrance (fun y => (U.development θ).1 y a b) k p]
    change fderiv ℝ (fun y => flat4 a b + F y (.inl (a,b))) q (unit4 k) = _
    rw [fderiv_const_add]
    exact hr k (.inl (a,b))
  have hGradS (k : Index) : d4 Z.2 k p = r k (.inr ()) := by
    exact (d4_translateEntrance (U.development θ).2 k p).trans (hr k (.inr ()))
  have hN : lapseOf (Z.1 p) = ADM.blockLapse (reducedMetric z) := hLapse q hq
  have hK : Kslice Z.1 p = Matrix.of (fun i j =>
    (r 0 (.inl (i.succ,j.succ)) -
      ∑ k, (shiftOf (reducedMetric z) k * r k.succ (.inl (i.succ,j.succ)) +
        spatialBlock (reducedMetric z) k j *
          fderiv ℝ (fun v => shiftOf (reducedMetric v) k) z (r i.succ) +
        spatialBlock (reducedMetric z) i k *
          fderiv ℝ (fun v => shiftOf (reducedMetric v) k) z (r j.succ))) /
      (2 * ADM.blockLapse (reducedMetric z))) := by
    simp only [Kslice, hN, hGradG, hGradV]
    rfl
  change developedDensityValues z = ⟨spatialBlock (Z.1 p), lapseOf (Z.1 p) - 1, shiftOf (Z.1 p)⟩ ∧
    developedDensityRates c z r =
      ⟨(fun k i j => d4 (fun q => Z.1 q i.succ j.succ) k.succ p),
        densitized c Z.1 p, scalarPi Z p, (fun i => d4 Z.2 i.succ p),
        (fun i => d4 (fun q => lapseOf (Z.1 q)) i.succ p),
        (fun i j => d4 (fun q => shiftOf (Z.1 q) j) i.succ p)⟩
  constructor
  · simp only [developedDensityValues, hN]
    rfl
  · simp only [developedDensityRates, developedDensityValues, densitized, scalarPi, hK,
      hN, hGradG, hGradV, hGradN, hGradS]
    rfl

end QG.Scalar.Geometry.AuxiliaryPrice
