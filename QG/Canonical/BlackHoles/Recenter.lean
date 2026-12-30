import QG.Canonical.BlackHoles.Launch
import QG.ScalarModel.BlackHoles.CompositeRead
import QG.ScalarModel.BlackHoles.Harvest

/-! Volumes IV and V · Use a finite signed decomposition of the real covariance difference.
Both contractions below use that same tensor. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Canonical.BH.Calibration
open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Composite

variable {c : Constants} {x : Realized c} {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {w : ScalarModel.Field x} {A : Continuation g J} {a : ℝ} {p : Prior} {n : ℕ}

def signal (v f : Amp) := 2 * (pairAmp v f).im

/-- The projection is made at the prior date in flat coordinates. The
rank bound refers to the realification of the two copies of its range. -/
structure Difference (p : Prior) (n : ℕ) (S : Tangent) where
  size : ℕ
  rank : size ≤ 4 * p.count n
  dir : Fin size → Amp
  weight : Fin size → ℝ
  regular : ∀ i, Amplitude (dir i) ∧ SmoothEnergy (toEnergy units (dir i))
  square : ∀ f, Amplitude f → gaussian p n S f - normAmp f^2 =
    ∑ i, weight i * signal (dir i) f ^ 2

variable {S : Tangent} (H : Difference p n S)

def Difference.contract (b : Amp → ℝ) := ∑ i, H.weight i * b (H.dir i)

def packet (y u : Amp) (t : ℝ) := y + t • toEnergy units u

/-- Take the Hessian along the stationary branch. Merely holding the
auxiliary variables fixed gives only the first variation. -/
structure Branch (y : Amp) (z : Aux) where
  lift : Amp → Aux
  base : lift y = z
  stationarity : ∃ d > (0:ℝ), ∀ b, SmoothEnergy b → xNorm 6 (b-y) < d →
    Energy.Stationary units b 0 (lift b)
  smooth : ∀ u, Amplitude u → SmoothEnergy (toEnergy units u) →
    ContDiffAt ℝ 2 (fun t => let b := packet y u t
                             Energy.action units b 0 (lift b)) 0

variable {y : Amp} {z : Aux} (M : Branch y z)

def Branch.energy (b : Amp) := Energy.action units b 0 (M.lift b)

def Branch.hessian (v : Amp) := iteratedDeriv 2 (M.energy ∘ packet y v) 0

def multiplier := -(H.contract M.hessian) / (2 * M.energy y)

theorem energyCancellation (hm : 0 < M.energy y) :
    multiplier H M * M.energy y + H.contract M.hessian / 2 = 0 := by
  unfold multiplier
  field_simp
  ring

theorem blank (h : ∀ i, H.weight i = 0) : multiplier H M = 0 := by
  simp [multiplier, Difference.contract, h]

/-- In physical momentum variables the deterministic white translation
is -whiteAxis. The minus sign implements -i after rotating the scalar
coordinate by i. The diagonal primitive is the cubic divided by six. -/
def cubic (x : Realized c) (R : ℝ) (v : Amp) :=
  let u := -Body.whiteAxis (dilate (length c R) v)
  primitive c x.θ.boundary.cut.cut (white c.hbar u)

def shearPair (x : Realized c) (R : ℝ) (v f : Amp) :=
  (cubic x R (f+v) + cubic x R (f-v) - 2 * cubic x R f) / 2

/-- This is s_B/R already, in comoving amplitudes. Include the Planck
factor from the Weyl generator on the actual cut. -/
def recentered (x : Realized c) (R : ℝ) (s : Amp) :=
  Amplitude s ∧ SmoothEnergy (toEnergy units s) ∧
    ∀ f, Annular f → signal s f = H.contract (fun v => shearPair x R v f) / c.hbar

def loadOrder (w : ScalarModel.Field x) (R : ℝ) (y s b : Amp) :=
  let scale := dilate (length c R)
  let D := x.F.D (scale s)
  let W := w.W (R • scale (toAmp units y))
  ((D.trans x.J).trans W).trans (w.W (scale (R⁻¹ • b)))

/-- The physical scaling changes the linearized shear at order R⁻². Undo it before testing
the exact Gaussian. The old Table.initial only undid the macroscopic displacement. -/
structure Control (p : Prior) (w : ScalarModel.Field x) (A : Continuation g J) (a : ℝ) (n : ℕ) where
  ρ : ℝ → State x.H
  diff : Difference p n (A.tangent a p.date)
  mass : Branch (A.y a) (A.a a)
  velocity : Amp

/-- Use the chart solution on the covariance rays of the actual control.
An equality at the centre alone would leave the Hessian unspecified. -/
def Control.agrees (T : Control p w A a n) (solve : Amp → Aux) :=
  ∀ i, T.mass.lift ∘ packet (A.y a) (T.diff.dir i) =ᶠ[𝓝 0]
    solve ∘ packet (A.y a) (T.diff.dir i)

theorem Control.onChart (T : Control p w A a n) {solve : Amp → Aux}
    {d : ℝ} {B : ℕ → ℝ} (h : onBranch (A.y a) (A.a a) 6 d B solve)
    (ha : T.agrees solve) :
    let mass := fun y => Energy.action units y 0 (solve y)
    multiplier T.diff T.mass = -(T.diff.contract (fun v =>
      iteratedDeriv 2 (mass ∘ packet (A.y a) v) 0)) / (2 * mass (A.y a)) := by
  intro mass
  have base : T.mass.energy (A.y a) = mass (A.y a) := by
    simp only [Branch.energy, mass, T.mass.base, h.1]
  have same (i) : T.mass.energy ∘ packet (A.y a) (T.diff.dir i) =ᶠ[𝓝 0]
      mass ∘ packet (A.y a) (T.diff.dir i) := by
    filter_upwards [ha i] with t ht
    simp only [Branch.energy, mass, Function.comp_apply] at ht ⊢
    rw [ht]
  unfold multiplier
  rw [base]
  congr 2
  exact Finset.sum_congr rfl fun i _ => congrArg (T.diff.weight i * ·) ((same i).iteratedDeriv_eq 2)

def meanChange (T : Control p w A a n) (R t : ℝ) (f : Amp) :=
  R * (firstMoment (linear w a R t f (T.ρ R)) id - R * ell units f (A.y t))

/-- Specify the ordinary state by its characteristic, after pulling back
the complete preparation. There is no freely chosen mean on the moving
annuli. The second term is the physical scaling displacement. -/
def prepared (T : Control p w A a n) (B : Difference p n (A.tangent a p.date))
    (N : Branch (A.y a) (A.a a)) (v : Amp) (R : ℝ) :=
  ∃ s, recentered B x R s ∧
    ∀ f, Amplitude f →
      let L := loadOrder w R (A.y a) s (multiplier B N • v)
      let op := unitaryOp (x.F.D (dilate (length c R) f))
      (T.ρ R).read (pullOp L.symm op) =
        Complex.exp (-(gaussian p n (A.tangent a p.date) f / 2 : ℝ) : ℂ)

def entry (T : Control p w A a n) (B : Difference p n (A.tangent a p.date))
    (N : Branch (A.y a) (A.a a)) (v : Amp) :=
  let y := A.y a
  scaleGen (toAmp units y) v ∧ SmoothEnergy (toEnergy units v) ∧
  (normAmp y = 0 → (∀ i, B.weight i = 0) ∧ v =ᵐ[volume] 0) ∧
  (normAmp y ≠ 0 → 0 < N.energy y ∧
    HasDerivAt (N.energy ∘ packet y v) (N.energy y) 0) ∧
  (∀ᶠ R in atTop, prepared T B N v R) ∧
  ∀ f, Annular f → Tendsto (fun R => meanChange T R a f) atTop (𝓝 (multiplier B N * signal v f))

theorem unshifted {T : Control p w A a n} {B : Difference p n (A.tangent a p.date)}
    {N : Branch (A.y a) (A.a a)} {v : Amp}
    (h : entry T B N v) (h₀ : ∀ i, B.weight i = 0) {f : Amp} (hf : Annular f) :
    Tendsto (fun R => meanChange T R a f) atTop (𝓝 0) := by
  simpa only [blank B N h₀, zero_mul] using h.2.2.2.2.2 f hf

def energyError (T : Control p w A a n) (R : ℝ) :=
  R * (rawMean x.D.energy (fresh w R (A.y a)) - firstMoment (moments (T.ρ R) x.D.energy) id)

def physical (T : Control p w A a n) (R : ℝ) :=
  prepared T T.diff T.mass T.velocity R ∧
  Integrable id (moments (T.ρ R) x.D.energy) ∧
  fresh w R (A.y a) ∈ x.D.energy.root.domain

def fixedStep (T : Control p w A a n) :=
  entry T T.diff T.mass T.velocity ∧
  (∀ᶠ R in atTop, physical T R) ∧ Tendsto (energyError T) atTop (𝓝 0)

theorem signal_energy (y f : Amp) :
    signal (toAmp units y) f = ell units f y := by
  unfold signal ell pairAmp
  congr 2
  apply integral_congr_ae
  filter_upwards with k
  apply Finset.sum_congr rfl
  intro i _
  simp [toAmp, weightedAmp, mul_left_comm, mul_comm]

end QG.Canonical.BH.Calibration
