import QG.Scalar.Scattering.Trees.Vertices.SoftCurrentResidue
import QG.Scalar.Scattering.Radial.SoftPoleSmooth
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Uniform first variations on compact sets with nonvanishing hard
pair squares. Zero soft momentum belongs to the smooth domain. -/

noncomputable section
open Filter
open scoped Matrix.Norms.Frobenius ContDiff Topology

namespace QG.Scalar.Scattering
open ScalarModel Finset
open private contDiffAt_matrix_iff from QG.Scalar.Scattering.Trees.Vertices.PlaneSmooth

private theorem smooth_softContract {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {J V : X → Mode} {x : X} (hJ : ContDiffAt ℝ ∞ J x) (hV : ContDiffAt ℝ ∞ V x) :
    ContDiffAt ℝ ∞ (fun z => softContract (J z) (V z)) x :=
  (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    (contDiffAt_matrix_iff.mp hJ.fst i j).mul (contDiffAt_matrix_iff.mp hV.fst i j)).add
      (hJ.snd.mul hV.snd)

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- One compact set contains both the nominal and recoiling configurations.
Hard fields and currents are evaluated after deleting the mark. -/
theorem softCurrent_bounds (c : Constants) (e : ι ↪ κ) (b : κ)
    {K : Set ((κ → Four) × (κ → Mode))} (hK : IsCompact K)
    (hreg : ∀ y ∈ K, ∀ A : Finset ι, A.card = 2 → squareMass (y.1 ∘ e) A ≠ 0) :
    ∃ C ≥ (0 : ℝ), ∀ y ∈ K,
      ‖softCurrentContact c e b y.1 y.2‖ ≤ C ∧
      ∀ a : ι, |(y.1 (e a)).1| ≤ C ∧
        ‖softContract
          (wardEuler c (y.1 ∘ e) (wardPartial c (y.1 ∘ e) (y.2 ∘ e) 1) (univ \ {a}))
          (y.2 (e a))‖ ≤ C ∧
        ∀ z ∈ K, ‖softCurrentResidue c e b a y.1 y.2 -
          softCurrentResidue c e b a z.1 z.2‖ ≤ C * dist y z := by
  let X := (κ → Four) × (κ → Mode)
  let project (y : X) := (y.1 ∘ e, y.2 ∘ e)
  let J (y : X) := wardEuler c (project y).1 (wardPartial c (project y).1 (project y).2 1)
  let F (y : X) := (softCurrentContact c e b y.1 y.2,
    (fun a => softContract (J y (univ \ {a})) (y.2 (e a))),
    (fun a => softCurrentResidue c e b a y.1 y.2))
  have hf (y) (hy : y ∈ K) : ContDiffAt ℝ ∞ F y := by
    have hp : ContDiffAt ℝ ∞ project y :=
      (contDiffAt_pi.mpr fun a => contDiffAt_pi.mp contDiffAt_fst (e a)).prodMk
        (contDiffAt_pi.mpr fun a => contDiffAt_pi.mp contDiffAt_snd (e a))
    have hJ (B : Finset ι) : ContDiffAt ℝ ∞ (fun y => J y B) y :=
      (softPoleSmooth_current c B (project y) (hreg y hy)).comp y hp
    have hu (a : κ) : ContDiffAt ℝ ∞ (fun y : X => y.2 a) y :=
      contDiffAt_pi.mp contDiffAt_snd a
    exact (smooth_softContract (hJ univ) (hu b)).prodMk
      ((contDiffAt_pi.mpr fun a => smooth_softContract (hJ (univ \ {a})) (hu (e a))).prodMk
        (contDiffAt_pi.mpr fun a => smooth_softContract (hJ (univ \ {a}))
          (softPoleSmooth_seed c {e a,b} y)))
  have hl : LocallyLipschitzOn K F := by
    intro y hy
    obtain ⟨L,t,ht,hL⟩ := ((hf y hy).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith
    exact ⟨L,t,mem_nhdsWithin_of_mem_nhds ht,hL⟩
  obtain ⟨L,hL⟩ := hl.exists_lipschitzOnWith_of_compact hK
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn
    (f := F) fun y hy => (hf y hy).continuousAt.continuousWithinAt
  obtain ⟨A,hA⟩ := hK.isBounded.exists_norm_le
  let C := max L.val (max A B)
  have hlC : L.val ≤ C := le_max_left _ _
  have haC : A ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hbC : B ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,L.coe_nonneg.trans hlC,?_⟩
  intro y hy
  have hby : ‖F y‖ ≤ C := (hB y hy).trans hbC
  refine ⟨(norm_fst_le (F y)).trans hby,?_⟩
  intro a
  refine ⟨(norm_fst_le (y.1 (e a))).trans ((norm_le_pi_norm y.1 (e a)).trans
    ((norm_fst_le y).trans ((hA y hy).trans haC))),?_⟩
  refine ⟨(norm_le_pi_norm (F y).2.1 a).trans
    ((norm_fst_le (F y).2).trans ((norm_snd_le (F y)).trans hby)),?_⟩
  intro z hz
  have hd : ‖F y - F z‖ ≤ C * dist y z := by
    rw [← dist_eq_norm]
    exact (hL.dist_le_mul y hy z hz).trans (mul_le_mul_of_nonneg_right hlC dist_nonneg)
  exact (norm_le_pi_norm (F y - F z).2.2 a).trans
    ((norm_snd_le (F y - F z).2).trans ((norm_snd_le _).trans hd))

end QG.Scalar.Scattering
