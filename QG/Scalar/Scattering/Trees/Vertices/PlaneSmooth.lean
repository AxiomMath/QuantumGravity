import QG.Canonical.Scattering
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open scoped Matrix.Norms.Frobenius ContDiff

namespace QG.Scalar.Scattering
open ScalarModel

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem contDiffAt_matrix_iff {m n V : Type} [Fintype m] [Fintype n]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {x : X} {f : X → Matrix m n V} :
    ContDiffAt ℝ ∞ f x ↔ ∀ i j, ContDiffAt ℝ ∞ (fun y => f y i j) x := by
  let e : Matrix m n V ≃L[ℝ] (m → n → V) :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv.symm
  calc
    _ ↔ ContDiffAt ℝ ∞ (e ∘ f) x := e.comp_contDiffAt_iff.symm
    _ ↔ _ := contDiffAt_pi.trans (forall_congr' fun _ => contDiffAt_pi)

private theorem contDiffAt_minkowski {x : X} {p q : X → Four}
    (hp : ContDiffAt ℝ ∞ p x) (hq : ContDiffAt ℝ ∞ q x) :
    ContDiffAt ℝ ∞ (fun y => minkowski (p y) (q y)) x :=
  (hp.fst.neg.mul hq.fst).add (hp.snd.inner ℝ hq.snd)

/-- The plane-wave insertion is smooth in momenta, mode, coefficients and position. -/
theorem smooth_insertWave {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Finset ι) {x : X} {k : X → ι → Four} {u : X → Mode}
    {t : X → ι → ℝ} {z : X → Four}
    (hk : ContDiffAt ℝ ∞ k x) (hu : ContDiffAt ℝ ∞ u x)
    (ht : ContDiffAt ℝ ∞ t x) (hz : ContDiffAt ℝ ∞ z x) :
    ContDiffAt ℝ ∞ (fun y => insertWave (k y) A (u y) (t y) (z y)) x := by
  have hsum : ContDiffAt ℝ ∞ (fun y => ∑ i ∈ A, k y i) x :=
    ContDiffAt.sum fun i _ => contDiffAt_pi.mp hk i
  have hprod : ContDiffAt ℝ ∞ (fun y => ∏ i ∈ A, t y i) x :=
    contDiffAt_prod fun i _ => contDiffAt_pi.mp ht i
  have hphase : ContDiffAt ℝ ∞ (fun y => cis (minkowski (∑ i ∈ A, k y i) (z y))) x := by
    unfold cis
    have hreal := Complex.ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_minkowski hsum hz)
    exact (contDiffAt_const.mul hreal).cexp
  exact hprod.smul (hphase.smul hu)

/-- The propagator is smooth wherever its scalar denominator is nonzero. -/
theorem smooth_deDonder {x : X} {p : X → ℝ} {u : X → Mode}
    (hp : ContDiffAt ℝ ∞ p x) (hu : ContDiffAt ℝ ∞ u x) (hp₀ : p x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => deDonder (p y) (u y)) x := by
  have htrace : ContDiffAt ℝ ∞ (fun y => traceWith eta (u y).1) x :=
    ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      contDiffAt_const.mul (contDiffAt_matrix_iff.mp hu.fst i j)
  have hmatrix : ContDiffAt ℝ ∞
      (fun y => eta * (u y).1 * eta - (traceWith eta (u y).1 / 2) • eta) x :=
    ((contDiffAt_const.mul hu.fst).mul contDiffAt_const).sub ((htrace.div_const 2).smul_const eta)
  exact (hp.inv hp₀).smul (hmatrix.prodMk hu.snd)

/-- The Minkowski square of the total momentum is smooth on all leg lists. -/
theorem smooth_squareMass {ι : Type} [Fintype ι] [DecidableEq ι] (A : Finset ι) :
    ContDiff ℝ ∞ (fun k : ι → Four => squareMass k A) := by
  refine contDiff_iff_contDiffAt.mpr fun k => ?_
  have hsum : ContDiffAt ℝ ∞ (fun q : ι → Four => ∑ i ∈ A, q i) k :=
    ContDiffAt.sum fun i _ => contDiffAt_pi.mp contDiffAt_id i
  exact contDiffAt_minkowski hsum hsum

/-- The scalar and projected tensor modes are smooth at every nonzero momentum. -/
theorem smooth_basisMode {p : Space3} (hp : p ≠ 0) (a : Component) :
    ContDiffAt ℝ ∞ (fun k => basisMode k a) p := by
  rcases a with ⟨i, j⟩ | a
  · let A : Mat3 := Matrix.of fun b c => (kr i b * kr j c + kr i c * kr j b) / 2
    have coord (i : Axis) : ContDiffAt ℝ ∞ (fun k : Space3 => k i) p :=
      (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Axis => ℝ) i).contDiff.contDiffAt
    have hnorm : ContDiffAt ℝ ∞ (fun k : Space3 => ‖k‖ ^ 2) p :=
      contDiffAt_id.norm_sq ℝ
    have hP : ContDiffAt ℝ ∞ Project p := by
      apply contDiffAt_matrix_iff.mpr
      intro b c
      exact contDiffAt_const.sub (((coord b).mul (coord c)).div hnorm
        (pow_ne_zero _ (norm_ne_zero_iff.mpr hp)))
    have hPA : ContDiffAt ℝ ∞ (fun k => Project k * A) p :=
      hP.mul contDiffAt_const
    have htrace : ContDiffAt ℝ ∞ (fun k => (Project k * A).trace) p :=
      ContDiffAt.sum fun b _ => contDiffAt_matrix_iff.mp hPA b b
    have htt : ContDiffAt ℝ ∞ (fun k => TTproject k A) p :=
      (hPA.mul hP).sub ((htrace.div_const 2).smul hP)
    have hspatial : ContDiffAt ℝ ∞ (fun k => (spatialPolarization (TTproject k A)).1) p := by
      apply contDiffAt_matrix_iff.mpr
      intro b c
      refine Fin.cases ?_ (fun b => ?_) b
      · exact contDiffAt_const
      · refine Fin.cases ?_ (fun c => ?_) c
        · exact contDiffAt_const
        · exact Complex.ofRealCLM.contDiff.contDiffAt.comp p (contDiffAt_matrix_iff.mp htt b c)
    exact hspatial.prodMk contDiffAt_const
  · exact contDiffAt_const

/-- The signed null lifts are smooth where every individual leg is nonzero. -/
theorem smooth_signedLegs {r s : ℕ} (z : Shell r × Shell s)
    (hp : ∀ i, z.1 i ≠ 0) (hq : ∀ j, z.2 j ≠ 0) :
    ContDiffAt ℝ ∞ (fun y : Shell r × Shell s => signedLegs y.1 y.2) z := by
  apply contDiffAt_pi.mpr
  rintro (i | j)
  · have h : ContDiffAt ℝ ∞ (fun y : Shell r × Shell s => y.1 i) z :=
      contDiffAt_pi.mp contDiffAt_fst i
    exact (h.norm ℝ (hp i)).prodMk h
  · have h : ContDiffAt ℝ ∞ (fun y : Shell r × Shell s => y.2 j) z :=
      contDiffAt_pi.mp contDiffAt_snd j
    exact ((h.norm ℝ (hq j)).prodMk h).neg

end QG.Scalar.Scattering
