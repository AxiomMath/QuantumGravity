import QG.ScalarModel.CollisionLaw
import QG.Boson.Coordinates
import Mathlib.Analysis.Fourier.LpSpace

/-! Volumes I and II · The close-position tests and the two-sided active restrictions for
the radial comparison. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology FourierTransform SchwartzMap Classical
namespace QG.Canonical.RadialDelay
open ScalarModel Recognition

structure UpperMesh where
  B : ℝ
  low : 0 < B
  edge : ℕ → ℝ
  first : edge 0 = B
  ordered : StrictMono edge
  unbounded : Tendsto edge atTop atTop
  ε : ℝ
  positive : 0 < ε
  ratios : ∀ j, edge (j+1) ≤ 2 * edge j
  localWidth : ∀ j, let u := edge (j+1)
    u - edge j ≤ ε * u * Real.exp (-u - u⁻¹)
  fineWidth : ∀ᶠ j in atTop, let u := edge (j+1)
    u - edge j ≤ Real.exp (-Real.exp ((1+u)^501))

def UpperMesh.cell (M : UpperMesh) (j : ℕ) := Set.Ico (M.edge j) (M.edge (j+1))

structure Bump where
  g : 𝓢(Space3, ℝ)
  bounds : ∀ z, g z ∈ Set.Icc (0 : ℝ) 1
  origin : g 0 = 1
  radial : ∀ y z, ‖y‖ = ‖z‖ → g y = g z
  frequency : HasCompactSupport (𝓕 (fun z => (g z : ℂ)))

structure Windows where
  high : ℝ
  positive : 0 < high
  δ : ℝ
  ratio : δ ∈ Set.Ioo (0 : ℝ) 1
  stage : ℝ → ℕ
  increasing : Monotone stage
  unbounded : Tendsto stage atTop atTop
  slow : ∀ᶠ r in atTop, (stage r : ℝ) ≤ 1 + Real.log (1 + r)
  fastStart : ℕ

def spacing (n : ℕ) : ℝ := (n : ℝ) ^ (-(1/2 : ℝ))

def fast (W : Windows) (n : ℕ) (u : ℝ) : Prop :=
  (if n < W.fastStart then (spacing n) ^ (3/2 : ℝ)
    else spacing n * Real.exp (-Real.sqrt (Real.log n))) ≤ u

def energy (c : Constants) {n : ℕ} (k : Shell n) : ℝ := (freeTotal c.hbar k).1 / c.mass

def legEnergy (c : Constants) (k : Space3) : ℝ := c.hbar * ‖k‖ / c.mass

def fastLegs (c : Constants) (W : Windows) {n : ℕ} (k : Shell n) : Finset (Fin n) :=
  Finset.univ.filter fun i => fast W n (legEnergy c (k i))

def windowSet (c : Constants) (W : Windows) (n : ℕ) : Set (Shell n) :=
  {k | let E := energy c k
       let d := spacing n
       let l := Real.log (Real.exp 1 + n)
       let ℓ := Real.log (Real.exp 1 + E)
       let u := fun i => legEnergy c (k i)
       let S := fastLegs c W k
       5 ≤ n ∧ W.high ≤ E ∧
       E^2 / n ∈ Set.Icc (1 / (1 + (W.stage ((n : ℝ) ^ (1/4 : ℝ)) : ℝ))) ℓ ∧
       (∀ i, n * u i / E ≤ ℓ) ∧
       (∃ b₁ b₂ : ℝ, 0 ≤ b₁ ∧ 0 ≤ b₂ ∧
         ∀ i ∈ S, min |n * u i / E - b₁| |n * u i / E - b₂| ≤ E ^ (-(1/2 : ℝ))) ∧
       (∃ a₁ a₂ : ℝ, 0 ≤ a₁ ∧ 0 ≤ a₂ ∧
         (∑ i ∈ S, min ((u i - a₁)^2) ((u i - a₂)^2)) ≤ n * d^4 * l ∧
         (n : ℝ) / l ≤ ((S.filter fun i => |u i - a₁| ≤ d^2*l).card : ℝ) ∧
         (n : ℝ) / l ≤ ((S.filter fun i => |u i - a₂| ≤ d^2*l).card : ℝ))}

def pieceSet (c : Constants) (W : Windows) (n : ℕ) (a : ℤ) : Set (Shell n) :=
  {k ∈ windowSet c W n | Real.log ((energy c k)^2 / n) / (2 * Real.log (1 + W.δ)) -
    n * Real.sqrt 2 ∈ Set.Ico (a : ℝ) (a + 1)}

structure Design (c : Constants) (M : UpperMesh) where
  windows : Windows
  pieceBorel : ∀ n a, MeasurableSet (pieceSet c windows n a)
  g : Bump
  d : ℕ → ℝ
  D : ℕ → ℝ
  d_bounds : ∀ n : ℕ, d n ∈ Set.Ioc (0 : ℝ) ((2 : ℝ)^(-(n : ℝ)))
  D_bounds : ∀ n : ℕ, (2 : ℝ)^(4*n) ≤ D n

/-- The active variables are physical momenta in the invariant pair coordinates.
The total number includes spectators. -/
def Q₂ (c : Constants) (W : Windows) (n : ℕ) (p : Shell 2) : Prop :=
  let M := invariantMass (total p) / c.mass
  let E := (total p).1 / c.mass
  min (1/2) (M ^ (1/4 : ℝ)) ≤ M / E ∧
    ∀ j, fast W n (‖p j‖ / c.mass)

def restrictPair (c : Constants) (W : Windows) (n : ℕ) (v : Sector 2) : Sector 2 :=
  fun p i => if Q₂ c W n p then v p i else 0

def activePair (c : Constants) (W : Windows) (n : ℕ)
    (T : Sector 2 → Sector 2) (v : Sector 2) : Sector 2 :=
  restrictPair c W n (T (restrictPair c W n v))

def onSpectators {c : Constants} (x : Realized c) (W : Windows) {n : ℕ}
    (T : Sector 2 → Sector 2) (v : x.H.E) (k : Shell n) (s : Spins n) : Sector 2 :=
  activePair c W (2+n) T (spectator x v k s)

abbrev Position (n : ℕ) := EuclideanSpace ℝ (Fin n × Axis)

private def curry (n : ℕ) := MeasurableEquiv.curry (Fin n) Axis ℝ

private theorem curry_preserving (n : ℕ) : MeasurePreserving (curry n) := by
  have h : MeasurePreserving (curry n).symm := by
    refine ⟨(curry n).symm.measurable, ?_⟩
    symm
    apply Measure.pi_eq
    intro S hS
    have hpre : (curry n).symm ⁻¹' (Set.pi Set.univ S) =
        Set.pi Set.univ (fun i => Set.pi Set.univ (fun j => S (i,j))) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_univ_pi]
      exact ⟨fun h i j => h (i,j), fun h p => h p.1 p.2⟩
    rw [Measure.map_apply (curry n).symm.measurable (MeasurableSet.univ_pi hS), hpre,
      volume_pi_pi, Fintype.prod_prod_type]
    simp only [volume_pi_pi]
  exact h.symm (curry n).symm

private def toShell {n : ℕ} (z : Position n) : Shell n :=
  fun i => WithLp.toLp 2 (fun a => z.ofLp (i,a))

private theorem toShell_preserving (n : ℕ) : MeasurePreserving (@toShell n) :=
  (volume_preserving_pi fun _ : Fin n => PiLp.volume_preserving_toLp Axis).comp
    ((curry_preserving n).comp (PiLp.volume_preserving_ofLp (Fin n × Axis)))

private def sectors {c : Constants} (x : Realized c) : QG.Boson.Sectors x.H :=
  ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩

private def momentumCoord {c : Constants} (x : Realized c) {n : ℕ} (s : Spins n) :
    x.H.E →L[ℂ] Lp ℂ 2 (volume : Measure (Shell n)) :=
  let A := sectors x
  (A.coordinate ⟨n,s⟩).mkContinuous 1 fun v => by
    rw [one_mul]
    have h := A.coordinate_sum v
    have hv := h.summable.sum_le_tsum {⟨n,s⟩} (fun _ _ => sq_nonneg _)
    rw [Finset.sum_singleton, h.tsum_eq] at hv
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hv

private def positionCoord {c : Constants} (x : Realized c) {n : ℕ} (s : Spins n) :
    x.H.E →L[ℂ] Lp ℂ 2 (volume : Measure (Position n)) :=
  let F := (Lp.fourierTransformₗᵢ (Position n) ℂ).symm.toLinearIsometry.toContinuousLinearMap
  let C := (Lp.compMeasurePreservingₗᵢ ℂ toShell (toShell_preserving n)).toContinuousLinearMap
  F.comp (C.comp (momentumCoord x s))

private def lpMultiplier {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    (b : Z → ℂ) (hb : IsBoundedBorel b) (h₁ : ∀ z, ‖b z‖ ≤ 1) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  let u : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := fun v => sqRep μ (b * ⇑v)
      map_add' := by
        intro v w
        apply Lp.ext
        filter_upwards [sqCoe (bbTimes hb (Lp.memLp (v+w))),
          sqCoe (bbTimes hb (Lp.memLp v)), sqCoe (bbTimes hb (Lp.memLp w)),
          Lp.coeFn_add v w, Lp.coeFn_add (sqRep μ (b * ⇑v)) (sqRep μ (b * ⇑w))]
          with z hsum hv hw hadd hmap
        rw [hsum]
        change (b * ⇑(v + w)) z =
          ((sqRep μ (b * ⇑v) + sqRep μ (b * ⇑w) : Lp ℂ 2 μ) : Z → ℂ) z
        rw [hmap]
        change (b * ⇑(v + w)) z = (sqRep μ (b * ⇑v) : Z → ℂ) z + (sqRep μ (b * ⇑w) : Z → ℂ) z
        rw [hv, hw, Pi.mul_apply, hadd, Pi.mul_apply, Pi.mul_apply]
        simp only [Pi.add_apply, mul_add]
      map_smul' := by
        intro a v
        apply Lp.ext
        filter_upwards [sqCoe (bbTimes hb (Lp.memLp (a • v))), sqCoe (bbTimes hb (Lp.memLp v)),
          Lp.coeFn_smul a v, Lp.coeFn_smul a (sqRep μ (b * ⇑v))]
          with z hsv hv hsmul hmap
        change (sqRep μ (b * ⇑(a • v)) : Z → ℂ) z =
          ((a • sqRep μ (b * ⇑v) : Lp ℂ 2 μ) : Z → ℂ) z
        rw [hsv, hmap]
        change (b * ⇑(a • v)) z = a • (sqRep μ (b * ⇑v) : Z → ℂ) z
        rw [hv, Pi.mul_apply, hsmul, Pi.mul_apply]
        simp [smul_eq_mul, mul_left_comm] }
  u.mkContinuous 1 fun v => by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [sqCoe (bbTimes hb (Lp.memLp v))] with z hz
    change ‖(sqRep μ (b * ⇑v) : Z → ℂ) z‖ ≤ 1 * ‖v z‖
    rw [hz, Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_right (h₁ z) (norm_nonneg _)

def closeWeight (c : Constants) (g : Bump) {n : ℕ} (D : ℝ) (z : Position n) : ℝ :=
  1 - ∏ p ∈ (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2),
    (1 - g.g ((2 * Real.pi / (c.length * D)) • (toShell z p.1 - toShell z p.2)))

private theorem closeWeight_bounds (c : Constants) (g : Bump) {n : ℕ} (D : ℝ) (z : Position n) :
    closeWeight c g D z ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · apply sub_nonneg.mpr
    exact Finset.prod_le_one₀ (fun _ _ => sub_nonneg.mpr (g.bounds _).2)
      (fun _ _ => sub_le_self _ (g.bounds _).1)
  · apply sub_le_self
    exact Finset.prod_nonneg fun _ _ => sub_nonneg.mpr (g.bounds _).2

private theorem closeWeight_measurable (c : Constants) (g : Bump) {n : ℕ} (D : ℝ) :
    Measurable (fun z : Position n => (closeWeight c g D z : ℂ)) := by
  apply Complex.continuous_ofReal.measurable.comp
  apply measurable_const.sub
  apply Finset.measurable_prod
  intro p _
  have hm (i : Fin n) : Measurable (fun z : Position n => toShell z i) :=
    (measurable_pi_apply i).comp (toShell_preserving n).measurable
  exact measurable_const.sub (g.g.continuous.measurable.comp
    (((hm p.1).sub (hm p.2)).const_smul (2 * Real.pi / (c.length * D))))

/-- One sector of the ambient position operation, compressed back by the adjoints
of the actual screened and symmetrized Fock coordinates. -/
def B {c : Constants} (x : Realized c) (g : Bump) (n : ℕ) (D : ℝ) : Op x.H :=
  let b := fun z : Position n => (closeWeight c g D z : ℂ)
  let h (z : Position n) : ‖b z‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (closeWeight_bounds c g D z).1]
    exact (closeWeight_bounds c g D z).2
  let M := lpMultiplier b ⟨closeWeight_measurable c g D, 1, h⟩ h
  ∑ s : Spins n, (positionCoord x s).adjoint.comp (M.comp (positionCoord x s))

/-- The momentum multiplication defining the occupied piece of the actual sector. -/
def Pna {c : Constants} (x : Realized c) {M : UpperMesh} (A : Design c M)
    (n : ℕ) (a : ℤ) : Op x.H :=
  let S := pieceSet c A.windows n a
  let h (z : Shell n) : ‖ind S z‖ ≤ 1 := by by_cases hz : z ∈ S <;> simp [ind, hz]
  let P := lpMultiplier (ind S) (indBB (A.pieceBorel n a)) h
  ∑ s : Spins n, (momentumCoord x s).adjoint.comp (P.comp (momentumCoord x s))

def Lna {c : Constants} (x : Realized c) {M : UpperMesh} (A : Design c M)
    (n : ℕ) (a : ℤ) : Op x.H :=
  Pna x A n a * B x A.g n (A.D n) * Pna x A n a

def cellProjection {c : Constants} (x : Realized c) (M : UpperMesh) (j : ℕ) : Op x.H :=
  x.F.energy.P ((fun e => e / c.mass) ⁻¹' M.cell j)

def LI {c : Constants} (x : Realized c) {M : UpperMesh} (A : Design c M) (j : ℕ) : Op x.H :=
  let P := cellProjection x M j
  let u := M.edge (j+1)
  P * (∑ n ∈ Finset.Icc 5 ⌊(1+u)^4⌋₊, B x A.g n (A.D n)) * P

end QG.Canonical.RadialDelay
