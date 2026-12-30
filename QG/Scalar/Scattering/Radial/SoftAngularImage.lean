import QG.Scalar.Scattering.Radial.SoftPoleLimit
import QG.Scalar.Scattering.Radial.SoftAngularMoment
import QG.Scalar.Scattering.Collision.Generators.BlockMeasurable
import QG.Scalar.Scattering.Trees.Vertices.TreeMeasurable

/-! The two-body angular action at the total including the mark.
The physical packet and the three-body phase density supply √3 a³
after division by the order of the observed transition. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

/-- Three-body output in the observation chart, with the angular input
in hard units. The same definition applies to each angular band. -/
def softScaledBlock (B : KernelRS 2 3) (a : ℝ) : KernelRS 2 3 :=
  fun p k i j => ((Real.sqrt 3 * a^3 : ℝ) : ℂ) * B (a • p) (a • softRecoilShell a k) i j

def softResidueBlock (c : Constants) : KernelRS 2 3 :=
  fun p k i j => softResidue c p (firstTwo k) (k 2) i j / (‖k 2‖ : ℂ)

def softAngularSum (B : KernelRS 2 3) (a : ℝ) (u : Sector 2) (k : Shell 3)
    (j : Spins 3) (n : Angle) : ℂ :=
  let p := softPolePair a k n
  ∑ i, B p k i j * u p i

def softAngularImage (B : KernelRS 2 3) (a : ℝ) (u : Sector 2) : Sector 3 :=
  fun k j => ∫ n, softAngularSum B a u k j n ∂phaseTwo

theorem softScaledBlock_pole (A : CollisionData) (c : Constants) {a : ℝ} (ha : 0 < a)
    (p : Shell 2) (k : Shell 3) (hk : k 2 ≠ 0) (i : Spins 2) (j : Spins 3) :
    softScaledBlock (prescribedBlock A c true 2 3) a p k i j =
      softPoleValue A c a p (softRecoilShell a k) i j / (‖k 2‖ : ℂ) := by
  have he : softRecoilShell a k 2 = a ^ 5 • k 2 := Fin.snoc_last _ _
  have hne := norm_pos_iff.mpr hk
  have hs : Real.sqrt 3 * ‖softRecoilShell a k 2‖ / a ^ 2 =
      Real.sqrt 3 * a ^ 3 * ‖k 2‖ := by
    rw [he,norm_smul,Real.norm_of_nonneg (pow_pos ha 5).le]
    field_simp
  rw [softScaledBlock,softPoleValue,hs,Complex.ofReal_mul _ ‖k 2‖,
    mul_right_comm, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hne.ne')]

theorem softPolePair_zero (k : Shell 3) (n : Angle) :
    softPolePair 0 k n = boostedRestPair (total (firstTwo k)) n := by
  simp only [softPolePair,softRecoilShell,zero_pow (by decide : 5 ≠ 0),zero_smul,
    total_shell_snoc,show nullVec 0 = 0 by simp [nullVec],add_zero]

/-- This normalization recovers the stationary prediction before any
restriction on the test, including at a zero radial argument. -/
theorem softAngularImage_residue (c : Constants) (u : Sector 2) (a : ℝ) :
    softAngularImage (softResidueBlock c) 0 (symmetrize u) = formed c a none u := by
  funext k j
  simp only [softAngularImage,softAngularSum,softPolePair_zero,softResidueBlock,
    softResidue_formed c _ _ _ _ _ a,formed,Option.map_none]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun n => ?_)
  dsimp only
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (mul_assoc _ _ _).trans
    (congrArg (fun w => ((c.vertex / (2 * ‖k 2‖) : ℝ) : ℂ) * w) (mul_right_comm _ _ _))

theorem softFirstTwo_measurable : Measurable (firstTwo : Shell 3 → Shell 2) := by
  apply measurable_pi_iff.mpr
  intro i
  fin_cases i
  · exact measurable_pi_apply (0 : Fin 3)
  · exact measurable_pi_apply (1 : Fin 3)

theorem softRecoilShell_measurable (a : ℝ) : Measurable (softRecoilShell a) :=
  (measurable_shell_snoc 2).comp (softFirstTwo_measurable.prodMk
    ((measurable_pi_apply (2 : Fin 3)).const_smul (a ^ 5)))

theorem softPolePair_measurable (a : ℝ) :
    Measurable (fun z : Shell 3 × Angle => softPolePair a z.1 z.2) := by
  have ht : Measurable (total (n := 3)) := by unfold total nullVec; fun_prop
  have hp : Measurable (fun z : Shell 3 × Angle => (total (softRecoilShell a z.1),z.2)) :=
    (ht.comp ((softRecoilShell_measurable a).comp measurable_fst)).prodMk measurable_snd
  simpa only [softPolePair,Function.comp_def] using measurable_boostedRestPair.comp hp

theorem softScaledBlock_measurable {B : KernelRS 2 3}
    (hB : ∀ i j, Measurable (fun z : Shell 2 × Shell 3 => B z.1 z.2 i j))
    (a : ℝ) (i : Spins 2) (j : Spins 3) :
    Measurable (fun z : Shell 2 × Shell 3 => softScaledBlock B a z.1 z.2 i j) :=
  measurable_const.mul ((hB i j).comp ((measurable_fst.const_smul a).prodMk
    (((softRecoilShell_measurable a).comp measurable_snd).const_smul a)))

theorem softResidueBlock_measurable (c : Constants) (i : Spins 2) (j : Spins 3) :
    Measurable (fun z : Shell 2 × Shell 3 => softResidueBlock c z.1 z.2 i j) := by
  have hq : Measurable (fun z : Shell 2 × Shell 3 => firstTwo z.2) :=
    softFirstTwo_measurable.comp measurable_snd
  have hl : Measurable (fun z : Shell 2 × Shell 3 => z.2 2) :=
    (measurable_pi_apply (2 : Fin 3)).comp measurable_snd
  have hT := measurable_softTrace c 0 none (j 2)
  have he := (measurable_treeEntry c i (firstTwo j)).comp (measurable_fst.prodMk hq)
  simp only [softResidueBlock,softResidue_formed c _ _ _ _ _ 0]
  have hf : Measurable (fun z : Shell 2 × Shell 3 => ((c.vertex / (2 * ‖z.2 2‖) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (measurable_const.div (measurable_const.mul hl.norm))
  have ht := (hT.comp (measurable_fst.prodMk hl)).sub (hT.comp (hq.prodMk hl))
  simpa only [Function.comp_def, Pi.mul_def, Pi.sub_def] using hf.mul ((he.div_const 2).mul ht)

theorem softAngularSum_measurable {B : KernelRS 2 3} {u : Sector 2}
    (hB : ∀ i j, Measurable (fun z : Shell 2 × Shell 3 => B z.1 z.2 i j))
    (hu : ∀ i, Measurable (fun p => u p i)) (a : ℝ) (j : Spins 3) :
    Measurable (fun z : Shell 3 × Angle => softAngularSum B a u z.1 j z.2) := by
  have h := softPolePair_measurable a
  unfold softAngularSum
  refine Finset.measurable_sum _ fun i _ => ?_
  simpa only [Function.comp_def, Pi.mul_def] using
    ((hB i j).comp (h.prodMk measurable_fst)).mul ((hu i).comp h)

end QG.Scalar.Scattering
