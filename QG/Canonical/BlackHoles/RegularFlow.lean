import QG.ScalarModel.BlackHoles.LaunchPair
import QG.Canonical.FirstOrder
import QG.Geometry.Constraints.LocalGenerator
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Volume IV, regular Hamiltonian approximation. Use the stationary branch in the Hamilton
equation and reconstruct the full ADM evolution on an open slab containing the segment.
Flow and its variations act on Lebesgue a.e. classes in the Fourier coordinates. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology ComplexConjugate Classical

namespace QG.Canonical.BH.RegularFlow
open ScalarModel ScalarModel.BH QG.Geometry

abbrev Phase := Component → Lp ℂ 2 (volume : Measure Space3)

/-- The weighted square-integrable coordinates, with the finite component
product norm equivalent to the energy norm `xNorm`. -/
def coordinates (j : ℕ) (z : Amp) : Phase := fun i =>
  if h : MemLp (fun k => xWeight j z k i) 2 volume then
    h.toLp (fun k => xWeight j z k i)
  else 0

abbrev Solver := ℝ → Amp → Aux
abbrev Propagator := ℝ → ℝ → Amp → Amp
abbrev Bilinear := Phase →L[ℝ] Phase →L[ℝ] ℝ

def admissible (y : Amp) (d : ℝ) (z : Amp) : Prop :=
  SmoothEnergy z ∧ xNorm 6 (z-y) < d

def ray (y v : Amp) (u : ℝ) := y + u • toEnergy units v

/-- The four temporal equations use the spatial metric, the contravariant
momentum density, the scalar configuration and the scalar density from the
same stationary lift. -/
def adm (f : ℝ → Amp) (solve : Solver) (t : ℝ) (x : Space3) : Prop :=
  let z := fun s => Energy.data (f s)
  let a := fun s => solve s (f s)
  let p := fun s => Energy.potentials (a s)
  let H := Hamiltonian.generator units (z t) (p t) (1 + (a t).2.1) (a t).2.2 x
  (∀ i j, HasDerivAt (fun s => (z s).metric units (p s) x i j) (H.metric i j) t ∧
    HasDerivAt (fun s => (z s).momentum units (p s) x i j) (H.momentum i j) t) ∧
  HasDerivAt (fun s => (z s).phi x) H.phi t ∧
  HasDerivAt (fun s => (z s).pi x) H.pi t

def hamilton (f : ℝ → Amp) (solve : Solver) (t : ℝ) : Prop :=
  ∀ v : Label, ∃ d : ℝ,
    HasDerivAt (fun u : ℝ => let z := f t + u • energyData units v
                            Energy.action units z 0 (solve t z)) d 0 ∧
    HasDerivAt (fun s => ell units (amplitude 1 v) (f s)) d t

def slab (I : Set ℝ) (y : ℝ → Amp) (d : ℝ) (f : ℝ → Amp) (solve : Solver) : Prop :=
  let metric : Metric4 := fun p => liftMetric units (f p.1) (solve p.1 (f p.1)) p.2
  let spacetime := I ×ˢ (Set.univ : Set Space3)
  (∀ n : ℕ,
    (∀ i j, ContDiffOn ℝ n (fun p => metric p i j) spacetime) ∧
    (∀ i : ℕ, ContDiffOn ℝ n (fun p : ScalarModel.Four =>
      ((auxFields (solve p.1 (f p.1)))[i]?.getD (0 : Function3)) p.2) spacetime) ∧
    ∀ c, ContDiffOn ℝ n (fun p : ScalarModel.Four => position (f p.1) c p.2) spacetime ∧
      ContDiffOn ℝ n (fun p : ScalarModel.Four => velocity (f p.1) c p.2) spacetime) ∧
  ∀ t ∈ I,
    admissible (y t) d (f t) ∧ Energy.Stationary units (f t) 0 (solve t (f t)) ∧
    hamilton f solve t ∧ ∀ x, adm f solve t x ∧ fieldEq units metric (scalarPath f) (t,x) = 0

/-- The first variation extends to the ordinary amplitude Hilbert space
through the supplied symplectic tangent. The actual annular readings on
smooth finite planes have a second differential extending to a bounded
bilinear form on the order-six energy coordinates. -/
structure Jets (y : Amp) (f : Amp → Amp) (S : Tangent) (C : Amp → ℝ) : Prop where
  first : ∀ v, Amplitude v → SmoothEnergy (toEnergy units v) →
    L2Limit (𝓝[≠] (0 : ℝ))
      (fun u => toAmp units (u⁻¹ • (f (ray y v u) - f y))) (S.direct v)
  readingFirst : ∀ v, Amplitude v → SmoothEnergy (toEnergy units v) → ∀ b, Annular b →
    HasDerivAt (fun u => ell units b (f (ray y v u))) (2 * (pairAmp (S.direct v) b).im) 0
  readingSecond : ∀ b, Annular b → ∃ L : Bilinear, ‖L‖ ≤ C b ∧
    (∀ v, Amplitude v → SmoothEnergy (toEnergy units v) →
      let F := fun u => ell units b (f (ray y v u))
      ContDiffAt ℝ 2 F 0 ∧ iteratedDeriv 2 F 0 =
        L (coordinates 6 (toEnergy units v)) (coordinates 6 (toEnergy units v))) ∧
    ∀ n (v : Fin n → Amp), (∀ i, SmoothEnergy (v i)) →
      let F := fun u : Fin n → ℝ => ell units b (f (y + ∑ i, u i • v i))
      ContDiffAt ℝ 2 F 0 ∧ ∀ q r : Fin n → ℝ,
        iteratedFDeriv ℝ 2 F 0 ![q, r] =
          L (coordinates 6 (∑ i, q i • v i)) (coordinates 6 (∑ i, r i • v i))

/-- There is one solution map for every regular slice. The entrance radius
is uniform on the compact date set and its flow remains in the larger
stationary chart on the buffered slab. -/
def Motion (y : ℝ → Amp) (a : ℝ → Aux) (flow : Propagator) (solve : Solver)
    (tangent : ℝ → ℝ → Tangent) (chart : Set ℝ → ℝ → Prop) : Prop :=
  ∀ K : Set ℝ, IsCompact K → ∃ I : Set ℝ, IsOpen I ∧ Set.OrdConnected I ∧ K ⊆ I ∧
    ∃ B > (0 : ℝ), ∃ C : Amp → ℝ, ∃ d > (0 : ℝ), ∃ ε > (0 : ℝ), ε ≤ d ∧
      chart I d ∧
      (∀ s ∈ I, solve s (y s) = a s) ∧
      (∀ s ∈ I, ∀ z w, admissible (y s) d z → admissible (y s) d w → z =ᵐ[volume] w →
        solve s z = solve s w) ∧
      ∀ t ∈ K,
        (∀ s ∈ I, flow t s (y t) =ᵐ[volume] y s) ∧
        TimeFamily (y t) (flow t) K (tangent t) B ∧
        (∀ s ∈ K, Jets (y t) (flow t s) (tangent t s) C) ∧
        (∀ z, admissible (y t) ε z →
          flow t t z =ᵐ[volume] z ∧ slab I y d (fun s => flow t s z) solve) ∧
        ∀ z w, admissible (y t) ε z → admissible (y t) ε w → z =ᵐ[volume] w →
          ∀ s ∈ I, flow t s z =ᵐ[volume] flow t s w

theorem Motion.jetsAt {y : ℝ → Amp} {a : ℝ → Aux} {flow : Propagator}
    {solve : Solver} {tangent : ℝ → ℝ → Tangent}
    {chart : Set ℝ → ℝ → Prop} (M : Motion y a flow solve tangent chart) (t s : ℝ) :
    ∃ C, Jets (y t) (flow t s) (tangent t s) C := by
  have compact : IsCompact ({t,s} : Set ℝ) := ((Set.finite_singleton s).insert t).isCompact
  obtain ⟨_, _, _, _, _, _, C, _, _, _, _, _, _, _, _, h⟩ := M {t,s} compact
  exact ⟨C, (h t (by simp)).2.2.1 s (by simp)⟩

theorem pair_congr_left {y z : Amp} (h : y =ᵐ[volume] z) (b : Amp) :
    pairAmp y b = pairAmp z b := by
  unfold pairAmp
  apply integral_congr_ae
  filter_upwards [h] with k hk
  rw [hk]

theorem reading_congr {y z : Amp} (h : y =ᵐ[volume] z) (b : Amp) :
    ell units b y = ell units b z := by
  simp only [ell, pair_congr_left h]

theorem ray_null (y : Amp) {v : Amp} (hv : v =ᵐ[volume] 0) (u : ℝ) :
    ray y v u =ᵐ[volume] y := by
  filter_upwards [hv] with k hk
  simp [ray, toEnergy, weightedAmp, hk]

theorem admissible_congr {y z w : Amp} {d : ℝ} (h : z =ᵐ[volume] w)
    (hw : admissible y d w) : admissible y d z := by
  refine ⟨fun m => ⟨?_, ?_⟩, ?_⟩
  · intro i
    apply ((hw.1 m).1 i).ae_eq
    filter_upwards [h] with k hk
    simp only [xWeight, weightedAmp, hk]
  · filter_upwards [h, (hw.1 m).2] with k hk hkw
    simpa only [xWeight, weightedAmp, hk] using hkw
  · have he : xWeight 6 (z-y) =ᵐ[volume] xWeight 6 (w-y) := by
      filter_upwards [h] with k hk
      simp only [xWeight, weightedAmp, Pi.sub_apply, hk]
    have hn : pairAmp (xWeight 6 (z-y)) (xWeight 6 (z-y)) =
        pairAmp (xWeight 6 (w-y)) (xWeight 6 (w-y)) := by
      unfold pairAmp
      apply integral_congr_ae
      filter_upwards [he] with k hk
      rw [hk]
    simpa only [xNorm, normAmp, hn] using hw.2

theorem ray_null_reading {y : ℝ → Amp} {a : ℝ → Aux} {flow : Propagator}
    {solve : Solver} {tangent : ℝ → ℝ → Tangent}
    {chart : Set ℝ → ℝ → Prop} (M : Motion y a flow solve tangent chart)
    {t s : ℝ} (hy : SmoothEnergy (y t))
    {v : Amp} (hv : v =ᵐ[volume] 0) (b : Amp) (u : ℝ) :
    ell units b (flow t s (ray (y t) v u)) = ell units b (flow t s (y t)) := by
  have compact : IsCompact ({t,s} : Set ℝ) := ((Set.finite_singleton s).insert t).isCompact
  obtain ⟨I, _, _, hI, _, _, _, _, _, ε, hε, _, _, _, _, h⟩ := M {t,s} compact
  obtain ⟨_, _, _, _, descend⟩ := h t (by simp)
  have hy' : admissible (y t) ε (y t) := by
    refine ⟨hy, ?_⟩
    simpa [xNorm, xWeight, weightedAmp, normAmp, pairAmp] using hε
  have he := ray_null (y t) hv u
  exact reading_congr (descend _ _ (admissible_congr he hy') hy' he s (hI (by simp))) b

theorem ray_null_derivatives {y : ℝ → Amp} {a : ℝ → Aux} {flow : Propagator}
    {solve : Solver} {tangent : ℝ → ℝ → Tangent}
    {chart : Set ℝ → ℝ → Prop} (M : Motion y a flow solve tangent chart)
    {t s : ℝ} (hy : SmoothEnergy (y t))
    {v : Amp} (hv : v =ᵐ[volume] 0) (b : Amp) :
    let F := fun u => ell units b (flow t s (ray (y t) v u))
    HasDerivAt F 0 0 ∧ iteratedDeriv 2 F 0 = 0 := by
  have h : (fun u => ell units b (flow t s (ray (y t) v u))) =
      fun _ : ℝ => ell units b (flow t s (y t)) := by
    funext u
    exact ray_null_reading M hy hv b u
  dsimp only
  rw [h]
  exact ⟨hasDerivAt_const _ _, by simp [iteratedDeriv_const]⟩

end QG.Canonical.BH.RegularFlow
