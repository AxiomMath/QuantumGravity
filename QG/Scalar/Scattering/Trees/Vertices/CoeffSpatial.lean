import QG.Scalar.Scattering.Trees.Vertices.Coefficients
import QG.Scalar.Scattering.Trees.Vertices.ActionSmooth

/-! Spatial differentiation of the square-free coefficients. -/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace QG.Scalar.Scattering
open ScalarModel

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem fderiv_parameter_slice {G : (ι → ℝ) × Four → ℂ} {t : ι → ℝ} {X : Four}
    (h : DifferentiableAt ℝ G (t, X)) (v : ι → ℝ) :
    fderiv ℝ (fun s => G (s, X)) t v = fderiv ℝ G (t, X) (v, 0) := by
  have hs := (hasFDerivAt_id (𝕜 := ℝ) t).prodMk (hasFDerivAt_const (𝕜 := ℝ) X t)
  exact congrArg (fun d : (ι → ℝ) →L[ℝ] ℂ => d v) (h.hasFDerivAt.comp t hs).fderiv

omit [DecidableEq ι] in
private theorem fderiv_spatial_slice {G : (ι → ℝ) × Four → ℂ} {t : ι → ℝ} {X : Four}
    (h : DifferentiableAt ℝ G (t, X)) (w : Four) :
    fderiv ℝ (fun Y => G (t, Y)) X w = fderiv ℝ G (t, X) (0, w) := by
  have hs := (hasFDerivAt_const (𝕜 := ℝ) t X).prodMk (hasFDerivAt_id (𝕜 := ℝ) X)
  exact congrArg (fun d : Four →L[ℝ] ℂ => d w) (h.hasFDerivAt.comp X hs).fderiv

private theorem coordinateDerivative_complexD (j : ι) (i : Index)
    {F : (ι → ℝ) → Four → ℂ} {t : ι → ℝ} {X : Four}
    (h : ContDiffAt ℝ 2 (Function.uncurry F) (t, X)) :
    coordinateDerivative j (fun s => complexD (F s) i X) t =
      complexD (fun Y => coordinateDerivative j (fun s => F s Y) t) i X := by
  let G := Function.uncurry F
  let v : (ι → ℝ) × Four := (Pi.single j 1, 0)
  let w : (ι → ℝ) × Four := (0, unit4 i)
  have hdiff : ∀ᶠ p in 𝓝 (t, X), DifferentiableAt ℝ G p :=
    (h.eventually (by simp)).mono fun _ hp => hp.differentiableAt (by simp)
  have hparameter : Tendsto (fun s : ι → ℝ => (s, X)) (𝓝 t) (𝓝 (t, X)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hspatial : Tendsto (fun Y : Four => (t, Y)) (𝓝 X) (𝓝 (t, X)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hw : (fun s => complexD (F s) i X) =ᶠ[𝓝 t] fun s => fderiv ℝ G (s, X) w :=
    (hparameter.eventually hdiff).mono fun _ hp => fderiv_spatial_slice hp (unit4 i)
  have hv : (fun Y => coordinateDerivative j (fun s => F s Y) t) =ᶠ[𝓝 X]
      fun Y => fderiv ℝ G (t, Y) v :=
    (hspatial.eventually hdiff).mono fun _ hp => fderiv_parameter_slice hp (Pi.single j 1)
  have hd : DifferentiableAt ℝ (fderiv ℝ G) (t, X) :=
    (h.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)
  have happly (a b : (ι → ℝ) × Four) :
      fderiv ℝ (fun p => fderiv ℝ G p b) (t, X) a = fderiv ℝ (fderiv ℝ G) (t, X) a b := by
    rw [fderiv_clm_apply hd (differentiableAt_const b)]
    simp [fderiv_const_apply]
  change fderiv ℝ _ t (Pi.single j 1) = fderiv ℝ _ X (unit4 i)
  rw [hw.fderiv_eq, hv.fderiv_eq,
    fderiv_parameter_slice (hd.clm_apply (differentiableAt_const w)),
    fderiv_spatial_slice (hd.clm_apply (differentiableAt_const v)), happly, happly]
  exact (h.isSymmSndFDerivAt (by simp)).eq v w

private theorem contDiffAt_foldr_parameter (l : List ι)
    {F : (ι → ℝ) → Four → ℂ} {t : ι → ℝ} {X : Four} {m : ℕ∞ω}
    (h : ContDiffAt ℝ (m + (l.length : ℕ∞ω)) (Function.uncurry F) (t, X)) :
    ContDiffAt ℝ m (Function.uncurry fun s Y =>
      l.foldr coordinateDerivative (fun u => F u Y) s) (t, X) := by
  induction l generalizing m with
  | nil => simpa using h
  | cons j l ih =>
    have htail : ContDiffAt ℝ (m + 1) (Function.uncurry fun s Y =>
        l.foldr coordinateDerivative (fun u => F u Y) s) (t, X) :=
      ih (by simpa [Nat.cast_succ, add_right_comm, add_assoc] using h)
    have hfamily : ContDiffAt ℝ (m + 1)
        (Function.uncurry fun (p : (ι → ℝ) × Four) s =>
          l.foldr coordinateDerivative (fun u => F u p.2) s) ((t, X), t) :=
      htail.comp ((t, X), t) (contDiffAt_snd.prodMk contDiffAt_fst.snd)
    exact (hfamily.fderiv_succ (g := Prod.fst) contDiffAt_fst).clm_apply contDiffAt_const

private theorem foldr_coordinateDerivative_complexD (l : List ι)
    {F : (ι → ℝ) → Four → ℂ} (i : Index) {t : ι → ℝ} {X : Four}
    (h : ContDiffAt ℝ ((l.length : ℕ∞ω) + 1) (Function.uncurry F) (t, X)) :
    l.foldr coordinateDerivative (fun s => complexD (F s) i X) t =
      complexD (fun Y => l.foldr coordinateDerivative (fun s => F s Y) t) i X := by
  induction l generalizing t with
  | nil => rfl
  | cons j l ih =>
    let H : (ι → ℝ) → Four → ℂ := fun s Y => l.foldr coordinateDerivative (fun u => F u Y) s
    have hlocal : ∀ᶠ p in 𝓝 (t, X),
        ContDiffAt ℝ ((l.length : ℕ∞ω) + 1) (Function.uncurry F) p :=
      (h.of_le (by simp [Nat.cast_succ])).eventually (by simp)
    have hparameter : Tendsto (fun s : ι → ℝ => (s, X)) (𝓝 t) (𝓝 (t, X)) :=
      (continuous_id.prodMk continuous_const).continuousAt
    have he : l.foldr coordinateDerivative (fun s => complexD (F s) i X) =ᶠ[𝓝 t]
        fun s => complexD (H s) i X :=
      (hparameter.eventually hlocal).mono fun _ hs => ih hs
    have hH : ContDiffAt ℝ 2 (Function.uncurry H) (t, X) :=
      contDiffAt_foldr_parameter l (by simpa [Nat.cast_succ, add_comm, add_left_comm,
        add_assoc, one_add_one_eq_two] using h)
    calc
      _ = coordinateDerivative j (fun s => complexD (H s) i X) t :=
        congrArg (fun d : (ι → ℝ) →L[ℝ] ℂ => d (Pi.single j 1)) he.fderiv_eq
      _ = _ := coordinateDerivative_complexD j i hH

/-- Finite smoothness suffices for commuting a spatial derivative with the
square-free coefficient. -/
theorem coefficient_complexD_finite {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Finset ι) (F : (ι → ℝ) → Four → ℂ) (i : Index) {X : Four}
    (h : ContDiffAt ℝ ((A.toList.length : ℕ∞ω) + 1) (Function.uncurry F) (0, X)) :
    coefficient A (fun t => complexD (F t) i X) =
      complexD (fun Y => coefficient A (fun t => F t Y)) i X :=
  foldr_coordinateDerivative_complexD A.toList i h

/-- The spatial derivative commutes with taking a square-free coefficient. -/
theorem coefficient_complexD {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Finset ι) (F : (ι → ℝ) → Four → ℂ) (i : Index) {X : Four}
    (h : ContDiffAt ℝ ∞ (Function.uncurry F) (0, X)) :
    coefficient A (fun t => complexD (F t) i X) =
      complexD (fun Y => coefficient A (fun t => F t Y)) i X :=
  coefficient_complexD_finite A F i (h.of_le (by simp))

end QG.Scalar.Scattering
