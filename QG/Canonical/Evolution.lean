import QG.ScalarModel.Causal
import QG.Canonical.FirstOrder
import QG.Canonical.Gradient
import QG.Canonical.CommonDevelopment
import QG.Canonical.RegularSlices
import QG.Canonical.SmallBranch
import QG.Canonical.TangentBuffer

/-! Theorem 3 · Einstein evolution on the chosen chart, with a first-order action and the
sampled scalar gradient in the finite readings. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
open scoped Classical Matrix.Norms.Frobenius
namespace QG.Canonical
open QG.ScalarModel

section Histories
variable {c : Constants} {x : Realized c}

structure Evolution (C : Chart c) where
  radius : ℝ
  small : ℝ
  time : ℝ
  bound : ℝ
  positive : 0 < radius ∧ 0 < small ∧ 0 < time ∧ 1 ≤ bound ∧ bound * small < radius
  E : Amp → ℝ
  grad : Amp → Amp
  lift : Amp → Aux
  flow : Amp → ℝ → Amp
  buffer : TangentBuffer.Flow c radius small time grad lift flow
  strongAnalytic : SmallBranch.AnalyticExtension radius E grad
  stationaryBranch : SmallBranch.StationaryClass c radius lift
  analytic : ∀ y, inBall radius y → X 2 (grad y) ∧
    |E y| + xNorm 2 (grad y) ≤ bound * xNorm 2 y ∧
    ∀ n (v : Fin n → Amp), (∀ i, X 2 (v i)) →
      AnalyticAt ℝ (fun a : Fin n → ℝ => E (y + ∑ i, a i • v i)) 0
  slope : ∀ y, inBall radius y → ∀ w, X 2 w →
    HasDerivAt (fun s : ℝ => E (y + s • w)) (2 * (pairAmp (grad y) w).re) 0 ∧
    ∃ v, L2Limit (𝓝[≠] (0 : ℝ)) (fun h => h⁻¹ • (grad (y + h • w) - grad y)) v ∧
      normAmp (v - w) ≤ bound * xNorm 2 y * normAmp w
  agrees : ∀ z, smallData C.radius z → inBall radius (energyData c z) →
    E (energyData c z) = C.energy z
  constrained : ∀ y, inBall radius y → SmoothEnergy y →
    Energy.Stationary c y 0 (lift y) ∧ InverseBound (Energy.action c y 0) (lift y) bound ∧
    E y = Energy.action c y 0 (lift y) ∧ (y =ᵐ[volume] 0 → lift y = 0)
  liftDescends : RegularSlices.Descends radius lift
  regularSlices : ∀ y δ, SmoothEnergy y → xNorm 6 y ≤ δ → δ ∈ Set.Ioc 0 small →
    RegularSlices.Reconstructs c lift (flow y) (time / δ)
  evolution : ∀ y δ, SmoothEnergy y → xNorm 6 y ≤ δ → δ ∈ Set.Ioc 0 small →
    solves radius grad y (flow y) (time / δ) ∧
    (∀ f, solves radius grad y f (time / δ) → ∀ t, |t| ≤ time / δ → f t =ᵐ[volume] flow y t) ∧
    ∀ t, |t| ≤ time / δ →
      xNorm 6 (flow y t) ≤ bound * δ ∧ E (flow y t) = E y ∧ flux (flow y t) = flux y ∧
      ∀ r, fieldEq c (metricPath c lift (flow y)) (scalarPath (flow y)) (t,r) = 0

abbrev Background (x : Realized c) := Evolution x.Q.cutoff.chart

variable {C : Chart c} (e : Evolution C)

def follow (d : History) (z : Amp := 0) : Amp :=
  d.foldl (fun y a => e.flow (y + energyData c a.1) a.2) z

def restart (d : History) (i : ℕ) : Amp :=
  follow e (d.take i) + energyData c (d[i]?.getD (0,0)).1

def validStarts (d : History) (margin : ℝ) : Prop :=
  ∀ i : Fin d.length, SmoothEnergy (restart e d i) ∧
    ∃ δ : ℝ, 0 < δ ∧ xNorm 6 (restart e d i) ≤ δ ∧ δ + margin ≤ e.small ∧
      |d[i].2| * δ + margin ≤ e.time

def Regular (d : History) : Prop := validStarts e d 0

def CompactHistories (D : Set History) : Prop :=
  (∃ n, ∃ K : Set (Fin n → Label × ℝ), IsCompact K ∧ D = List.ofFn '' K) ∧
  (∃ η : ℝ, 0 < η ∧ ∀ d ∈ D, validStarts e d η) ∧
  ∀ m, ∃ B, ∀ d ∈ D, ∀ h, Mark d h → uniformData m B (follow e h)

def GoodFamily (D : Set History) : Prop :=
  CompactHistories e D ∨ ∃ d, Regular e d ∧ D = {d}

def TangentRestarts (d : History) (z : Label) : Prop :=
  ∀ i < d.length, ∃ δ ∈ Set.Ioc (0 : ℝ) e.small,
    xNorm 6 (restart e d i) ≤ δ ∧ |waitTime d i| ≤ e.time / δ ∧
    Nonempty (TangentBuffer.Neighbourhood c e.radius e.grad e.lift e.flow
      (fun u : ℝ => follow e (d.take i) (u • energyData c z) +
        energyData c (d[i]?.getD (0,0)).1) 0 Set.univ δ (e.time/δ))

def Linearizes (S : History → Tangent) : Prop :=
  ∀ h, Regular e h → ∀ z, TangentRestarts e h z ∧ L2Limit (𝓝[≠] (0 : ℝ))
    (fun t => toAmp c (t⁻¹ • (follow e h (t • energyData c z) - follow e h)))
    ((S h).direct (amplitude c.hbar z))

def segment (d : History) (i : ℕ) := e.flow (restart e d i)
def waitMetric (d : History) (i : ℕ) := metricPath c e.lift (segment e d i)
def waitScalar (d : History) (i : ℕ) := scalarPath (segment e d i)

theorem Evolution.actualCauchyAtStart {y : Amp} {δ : ℝ}
    (hy : SmoothEnergy y) (hsize : xNorm 6 y ≤ δ) (hδ : δ ∈ Set.Ioc 0 e.small) :
    CommonDevelopment.cauchyData c (e.lift (e.flow y 0)) (e.flow y 0) =
      CommonDevelopment.cauchyData c (e.lift y) y := by
  have hsol := (e.evolution y δ hy hsize hδ).1
  have hT : 0 ≤ e.time / δ := (div_pos e.positive.2.2.1 hδ.1).le
  obtain ⟨hb, hs, _⟩ := hsol.2 0 ⟨neg_nonpos.mpr hT, hT⟩
  have hby := (RegularSlices.inBall_congr hsol.1).mp hb
  exact RegularSlices.cauchyData_congr c hsol.1
    (e.liftDescends _ _ hb hby hs hy hsol.1)

/-- A stored wait fits in a two-sided solved development, with the
complete Cauchy data of the restart at its opening. -/
theorem Evolution.regularOpening {d : History} {i : ℕ} (hd : Regular e d)
    (hi : i < d.length) :
    ∃ δ ∈ Set.Ioc (0 : ℝ) e.small,
      xNorm 6 (restart e d i) ≤ δ ∧
      (0 : ℝ) ∈ Set.Ioo (-(e.time/δ)) (e.time/δ) ∧
      ScalarModel.interior d i ⊆ Set.Ioo (-(e.time/δ)) (e.time/δ) ∧
      RegularSlices.Reconstructs c e.lift (segment e d i) (e.time / δ) ∧
      CommonDevelopment.cauchyData c (e.lift (segment e d i 0)) (segment e d i 0) =
        CommonDevelopment.cauchyData c (e.lift (restart e d i)) (restart e d i) := by
  obtain ⟨hy, δ, hδ, hsize, hsmall, hwait⟩ := hd ⟨i,hi⟩
  have hδ' : δ ∈ Set.Ioc (0 : ℝ) e.small := ⟨hδ, by simpa using hsmall⟩
  have hT : 0 < e.time / δ := div_pos e.positive.2.2.1 hδ
  have hwin : |waitTime d i| ≤ e.time / δ := by
    rw [le_div_iff₀ hδ]
    simpa [waitTime, hi] using hwait
  obtain ⟨lo, up⟩ := abs_le.mp hwin
  refine ⟨δ, hδ', hsize, ⟨neg_lt_zero.mpr hT, hT⟩, ?_,
    e.regularSlices _ δ hy hsize hδ', e.actualCauchyAtStart hy hsize hδ'⟩
  intro t ht
  change min 0 (waitTime d i) < t ∧ t < max 0 (waitTime d i) at ht
  exact ⟨(le_min (neg_nonpos.mpr hT.le) lo).trans_lt ht.1,
    ht.2.trans_le (max_le hT.le up)⟩

theorem Evolution.onBranch {y : Amp} (hy : inBall e.radius y) (hs : SmoothEnergy y) :
    TangentBuffer.OnBranch e.stationaryBranch y :=
  ⟨hy, hs, (e.constrained y hy hs).1, e.stationaryBranch.chosen y hy hs⟩

theorem emptyRegular : Regular e [] := by
  intro i
  exact Fin.elim0 i

end Histories

section Motion
variable {c : Constants} {x : Realized c} (w : Field x) (e : Background x)

def Moves (L ε : ℝ) (d : History) (f : Amp) : Prop :=
  ∀ h, Mark d h →
    let v := run w L h x.o
    let y := follow e h
    rms (w.Φ (responseProbe L f)) v (ell c f y) ε ∧
    chargeRms x v (L • (e.E y, flux y)) (L * ε) ∧ rms x.F.energy v (L * normAmp y ^ 2) (L * ε)

def WordsAt (S : History → Tangent) (L ε : ℝ) (s : List (History × Amp)) : Prop :=
  let g := s.map fun a => (S a.1).inverse a.2
  let phase := (s.map fun a => cis (ell c a.2 (follow e a.1))).prod
  ‖(s.map (fun a => macroscopic w L a.1 a.2)).prod x.o - phase • x.o‖ < ε ∧
  ‖ev x.o (s.map (fluctuation w L)).prod - gaussianWord g‖ < ε ∧
  ∃ u v, QG.Targets.Evaluates (s.flatMap (centered w L)) x.o u ∧
    QG.Targets.Evaluates (g.map fun f => (w.freeΦ f).operator) x.o v ∧
    ‖⟪x.o, u⟫_ℂ - ⟪x.o, v⟫_ℂ‖ < ε

def Trajectories (S : History → Tangent) : Prop :=
  Linearizes e S ∧ ∀ D, GoodFamily e D →
    (∀ f, Probe c f → ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop, ∀ d ∈ D, Moves w e L ε d f) ∧
    ∀ F : List Amp, (∀ f ∈ F, Probe c f) → ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop,
      ∀ d ∈ D, ∀ h : List History, h.length = F.length → (∀ a ∈ h, Mark d a) →
        WordsAt w e S L ε (h.zip F)

def classicalResponse (s : TestsAtMarks) (b : ℝ) :=
  cis ((s.map fun a => ell c (amplitude c.hbar a.2) (follow e (scaled b a.1))).sum)

def residual (s : TestsAtMarks) (D : ℝ → x.H.E → x.H.E) (L b : ℝ) (v : x.H.E) :=
  (b ^ 2)⁻¹ • (quantumResponse w s L b v - quantumResponse w s L 0 v - b • D L v) -
    (iteratedDeriv 2 (classicalResponse e s) 0 / 2) • v

def Response : Prop :=
  ∀ s, FixedList s → ContDiffAt ℝ 2 (classicalResponse e s) 0 ∧
    ∃ D, (∀ L : ℝ, 1 ≤ L → SlopeAt w s L (D L)) ∧
    ∀ L b, SmallSignal L b →
      let T := fun n => residual w e s D (L n) (b n)
      (∀ p : ℝ, 46/15 ≤ p → ∀ u ∈ Set.Icc (0 : ℝ) p,
        ∃ B, (∀ᶠ n in atTop, FormExtension (x := x) (T n) p u (B n)) ∧
          (p = 46/15 → AmplifiedStrong B) ∧ (46/15 < p → Tendsto B atTop (𝓝 0))) ∧
      (∀ ρ, moment x.F.energy ρ (46/15) < ⊤ → ResponseMean (x := x) T (fun _ => ρ)) ∧
      ∀ ρ : ℕ → Density x.H.E, (∃ p > (46/15 : ℝ), (⨆ n, moment x.F.energy (ρ n) p) < ⊤) →
        ResponseMean (x := x) T ρ

end Motion

section MetricRead
variable {c : Constants} {x : Realized c} {n : ℕ}

variable (w : Field x) (e : Background x) (b : ℕ → Amp)

def finiteRead (φ : Function4) (p : Four) (a : Sampling n) (u : SampleSpace a) (r : Reading) :=
  let g := fun z => ∑ j, (a.weight j * φ (z - (p + a.offset j))) •
    liftMetric c (combination b (u j)) (e.lift (combination b (u j))) (p + a.offset j).2
  let f := fun z => ∑ j, a.weight j * φ (z - (p + a.offset j)) *
    position (combination b (u j)) sc (p + a.offset j).2
  let d : Form4 := fun i => ∑ j,
    let y := combination b (u j)
    a.weight j * φ (p - (p + a.offset j)) *
      scalarGradient c y (e.lift y) (p + a.offset j).2 i
  sampledComponent g f p d r

def Interpolates (D : Set History) (i : ℕ) (p : Four) (φ : Function4)
    {a : Sampling n} (r : Reading) (P : PolynomialRead a) : Prop :=
  ∃ K : Set (SampleSpace a), IsCompact K ∧
    (∀ d ∈ D, (fun j k => ell c (coordinate c b k.val) (segment e d i (p + a.offset j).1)) ∈
      _root_.interior K) ∧
    (∀ u ∈ K, ∀ j, TangentBuffer.OnBranch e.stationaryBranch (combination b (u j))) ∧
    (∃ F : SampleSpace a → ℝ, HasCompactSupport F ∧ (∀ m : ℕ, ContDiff ℝ m F) ∧
      ∀ u ∈ K, F u = finiteRead e b φ p a u r) ∧
    ∀ u ∈ K, ‖FourierRead P u - finiteRead e b φ p a u r‖ ≤ ((n : ℝ) + 1)⁻¹

def Reconstruction : Prop :=
  ∀ D, GoodFamily e D → ∀ i K, Inside D i K → XBasis b →
    ∃ φ : ℝ → Function4, (∀ ρ > 0, Mollifier ρ (φ ρ)) ∧
    ∃ (A : ℝ → ∀ n, Sampling n)
      (P : ∀ ρ n, Four → Reading → PolynomialRead (A ρ n)),
      (∀ ρ > 0, Quadrature ρ (A ρ)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop,
        (∀ p ∈ K, ∀ r, Interpolates e b D i p (φ ρ) r (P ρ n p r)) ∧
        ∀ᶠ L in atTop, ∀ d ∈ D, ∀ p ∈ K,
          let O := fun r => quantizeRead w b L d i p (P ρ n p r)
          (∀ r : Reading,
            ‖O r x.o - r.value (waitMetric e d i) (waitScalar e d i) p • x.o‖ < ε) ∧
          ∀ a j, ‖(O (.einstein a j) - (8 * Real.pi * c.G) • O (.matter a j)) x.o‖ < ε

end MetricRead

section StressSource
variable {c : Constants} {x : Realized c} {n : ℕ}
variable (w : Field x) (e : Background x) (b : ℕ → Amp)

def orientedStress (m : Metric4) (d : History) (i : ℕ) :=
  let g := waitMetric e d i
  let T := stress g (waitScalar e d i)
  ∫ t in (0 : ℝ)..(waitTime d i), ∫ r,
    contract (m (t,r)) (raise (g (t,r)) (T (t,r))) * massElement (g (t,r))

def Perturbation (m : Metric4) (D : Set History) (i : ℕ) (η : ℝ)
    (A : ℝ → ℝ → (Fin n → ℝ) → ℝ) : Prop :=
  ∃ χ : (Fin n → ℝ) → ℝ, HasCompactSupport χ ∧ (∀ k : ℕ, ContDiff ℝ k χ) ∧
    (∀ d ∈ D, ∀ t ∈ interior d i, ∀ᶠ u in 𝓝 (fun j : Fin n =>
      ell c (coordinate c b j) (segment e d i t)), χ u = 1) ∧
    ∀ t u,
      let y := combination b u
      (χ u = 0 → ∀ a, A a t u = 0) ∧
      (χ u ≠ 0 → TangentBuffer.OnBranch e.stationaryBranch y ∧ ∃ v : ℝ → Aux, v 0 = e.lift y ∧
        (∀ r, ContinuousOn (fun a => liftMetric c y (v a) r) (Set.Ioo (-η) η)) ∧
        ∀ a, |a| < η →
          let ma := fun r => a • m (t,r)
          Energy.Stationary c y ma (v a) ∧
          SmallBranch.smallAux e.stationaryBranch.auxRadius (v a) ∧ InverseBound (Energy.action c y ma) (v a) η⁻¹ ∧
          A a t u = χ u * (Energy.action c y ma (v a) - e.E y))

def StressTest : Prop :=
  ∀ D, GoodFamily e D → ∀ i m, MetricSource m → Inside D i (tsupport m) → XBasis b →
    ∃ η > (0 : ℝ), ∃ q, Slow b c q ∧
    ∃ (A : ∀ L, ℝ → ℝ → (Fin (q L) → ℝ) → ℝ) (U : ℝ → ℝ → ℝ → Unitary x.H x.H)
      (R : ℝ → ℝ → Op x.H),
      (∀ᶠ L in atTop, Perturbation e b m D i η (A L) ∧ SourceFlight w b L η (A L) (U L) ∧
        ∀ t v, HasDerivAt (fun a => (U L 0 t).symm (U L a t v))
          ((Complex.I * (L ^ 2 / (2 * c.hbar) : ℝ)) • R L t v) 0) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop, ∀ d ∈ D,
        let T := R L (waitTime d i)
        let ψ := run w L (atDate d i 0) x.o
        ‖T ψ - (ev x.o T + orientedStress e m d i) • ψ‖ < ε

end StressSource

section Causal
variable {c : Constants} {x : Realized c}

def comparisonTimes (e : Background x) (δ : ℝ) :=
  Set.Ioo (-(e.time / δ)) (e.time / δ)

def comparisonWait (e : Background x) (y : Amp) (δ t : ℝ)
    (ht : t ∈ comparisonTimes e δ) : CommonDevelopment.Wait where
  metric := metricPath c e.lift (e.flow y)
  scalar := scalarPath (e.flow y)
  times := comparisonTimes e δ
  time := t
  time_mem := ht
  cauchy := CommonDevelopment.cauchyData c (e.lift (e.flow y t)) (e.flow y t)

def FiniteDependence (e : Background x) : Prop :=
  ∀ y δ, SmoothEnergy y → xNorm 6 y ≤ δ → δ ∈ Set.Ioc 0 e.small →
    ∀ z ε, SmoothEnergy z → xNorm 6 z ≤ ε → ε ∈ Set.Ioc 0 e.small →
      ∀ t (ht : t ∈ comparisonTimes e δ) s (hs : s ∈ comparisonTimes e ε),
        CommonDevelopment.Agrees (comparisonWait e y δ t ht) (comparisonWait e z ε s hs)

def SliceDual (e : Background x) (d : History) (i : ℕ) (J : Source) (f : ℝ → Amp) : Prop :=
  ∀ t ∈ interior d i, Amplitude (f t) ∧
    ∀ z, let y := segment e d i t
         let g := fun u => liftMetric c u (e.lift u)
         (∀ᶠ a : ℝ in 𝓝 0, TangentBuffer.OnBranch e.stationaryBranch (y + a • energyData c z)) ∧
         HasDerivAt (fun a : ℝ => ∫ r,
           let v := y + a • energyData c z
           (contract (J.1 (t,r)) (g v r) + J.2 (t,r) * position v sc r) *
             massElement (g y r))
           (2 * c.hbar * (pairAmp (amplitude c.hbar z) (f t)).im) 0

variable (w : Field x) (e : Background x)

def CausalPhase : Prop :=
  FiniteDependence e ∧ ∀ d, Regular e d → ∀ i, i < d.length →
    let g := waitMetric e d i
    let φ := waitScalar e d i
    let I := interior d i
    ∀ J K, CompleteSource g φ I J → CompleteSource g φ I K →
      ∃ f h r a, SliceDual e d i J f ∧ SliceDual e d i K h ∧
        Green c g φ I K r true ∧ Green c g φ I K a false ∧
        PhaseTest w d i f h (sourcePair g J (r - a)) ∧
        ((∀ p ∈ locus J, ∀ q ∈ locus K, ¬ Reaches g I p q ∧ ¬ Reaches g I q p) →
          sourcePair g J (r - a) = 0)

def EinsteinLimit (S : History → Tangent) : Prop :=
  Trajectories w e S ∧ RelativeEnergy w ∧ Response w e ∧
    (∃ b, XBasis b) ∧ (∀ b, Reconstruction w e b ∧ StressTest w e b) ∧ CausalPhase w e

end Causal

end QG.Canonical
