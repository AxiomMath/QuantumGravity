import QG.Scalar.Scattering.LateTime.Angles.LateAngularModel
import QG.Scalar.Scattering.LateTime.Angles.LatePairFrame
import QG.Scalar.Scattering.Collision.Occupation.MarkedRestPermutation

/-! Match the nearer of the two orderings in the unit rest frame.
The choice commutes with the moving rotation, even at the tie. -/

noncomputable section
open Filter Set MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel QG.Scalar.Binding Canonical LogMass ActiveBands
open private lateAxisChart_pair from QG.Scalar.Scattering.LateTime.Angles.LateAxisChart
open private measurable_rawRestShape from QG.Scalar.Scattering.Collision.Occupation.MarkedRestPermutation

variable {u v p q : Shell 2} {K : KernelRS 2 2} {κ ρ : ℝ}

def latePoleOrder (b : Bool) : Equiv.Perm (Fin 2) :=
  if b then Equiv.swap 0 1 else Equiv.refl _

def latePoleSide (u v : Shell 2) : Bool :=
  if ‖u-v‖ ≤ ‖u+v‖ then false else true

def latePoleKernel (b : Bool) (K : KernelRS 2 2) : KernelRS 2 2 :=
  fun p q i j => if latePoleSide (restShape p) (restShape q) = b then K p q i j else 0

theorem late_pole_measurable (b : Bool) {i j : Spins 2}
    (h : Measurable (fun z : Shell 2 × Shell 2 => K z.1 z.2 i j)) :
    Measurable (fun z : Shell 2 × Shell 2 => latePoleKernel b K z.1 z.2 i j) := by
  have hs : Measurable (fun z : Shell 2 × Shell 2 => restShape z.1) :=
    (measurable_rawRestShape 2).comp measurable_fst
  have ht : Measurable (fun z : Shell 2 × Shell 2 => restShape z.2) :=
    (measurable_rawRestShape 2).comp measurable_snd
  have hm := measurableSet_le (hs.sub ht).norm (hs.add ht).norm
  apply Measurable.ite _ h measurable_const
  cases b
  · simpa [latePoleSide,Function.comp_def] using hm
  simpa [latePoleSide,Function.comp_def] using measurableSet_lt (hs.add ht).norm (hs.sub ht).norm

theorem late_pole_floor (b : Bool) (h : LateLabFloor κ K) :
    LateLabFloor κ (latePoleKernel b K) := by
  intro p q ht hp he i j hk
  apply h p q ht hp he i j
  intro hz
  exact hk (by simp [latePoleKernel,hz])

private theorem late_pole_norm {w : Shell 2} (hw : w 1 = -w 0) : ‖w‖ = ‖w 0‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_) (norm_le_pi_norm w 0)
  intro i
  fin_cases i
  · exact le_rfl
  change ‖w 1‖ ≤ _
  rw [hw,norm_neg]

theorem late_pole_rotate_sub (T : VacancyRotation) (u v : Shell 2) :
    ‖T.val ∘ u - T.val ∘ v‖ = ‖u-v‖ := by
  have hn (w : Shell 2) : ‖T.val ∘ w‖ = ‖w‖ := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro a
      exact (T.val.norm_map _).trans_le (norm_le_pi_norm w a)
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro a
    exact (T.val.norm_map _).symm.trans_le (norm_le_pi_norm (T.val ∘ w) a)
  have hd : T.val ∘ u - T.val ∘ v = T.val ∘ (u-v) := by ext i : 1; simp
  rw [hd,hn]

theorem late_pole_rotate (T : VacancyRotation) (u v : Shell 2) :
    latePoleSide (T.val ∘ u) (T.val ∘ v) = latePoleSide u v := by
  have ha : ‖T.val ∘ u + T.val ∘ v‖ = ‖u+v‖ := by
    have hn : T.val ∘ (-v) = -(T.val ∘ v) := by funext i; simp
    simpa only [hn,sub_neg_eq_add] using late_pole_rotate_sub T u (-v)
  rw [latePoleSide,late_pole_rotate_sub,ha]
  rfl

private theorem late_pole_nearer (hu : total u = (1,0)) (hv : total v = (1,0)) :
    ‖u-v ∘ latePoleOrder (latePoleSide u v)‖^2 ≤
      1 - ⟪(2:ℝ) • u 0,(2:ℝ) • v 0⟫_ℝ^2 := by
  obtain ⟨hu₁,hun⟩ := lateAxisChart_pair hu
  obtain ⟨hv₁,hvn⟩ := lateAxisChart_pair hv
  have hs : v ∘ Equiv.swap (0:Fin 2) 1 = -v := by
    funext a
    fin_cases a <;> simp [hv₁]
  have hd : ‖u-v‖ = ‖u 0-v 0‖ := late_pole_norm (w:=u-v) (by simp [hu₁,hv₁,sub_eq_add_neg,add_comm])
  have ha : ‖u+v‖ = ‖u 0+v 0‖ := late_pole_norm (w:=u+v) (by simp [hu₁,hv₁,add_comm])
  have h := (originalDistance_comparable ((2:ℝ) • u 0) ((2:ℝ) • v 0)
    (by rw [norm_smul,hun]; norm_num) (by rw [norm_smul,hvn]; norm_num)).1
  rw [← smul_sub,← smul_add,norm_smul,norm_smul,← hd,← ha,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
  refine le_trans ?_ h
  apply le_div_iff₀ (by norm_num : (0:ℝ) < 2) |>.mpr
  by_cases h' : ‖u-v‖ ≤ ‖u+v‖
  · rw [latePoleSide,ite_eq_left h']
    change ‖u-v‖^2 * 2 ≤ _
    exact le_min (by nlinarith) (by nlinarith [pow_le_pow_left₀ (norm_nonneg _) h' 2])
  rw [latePoleSide,ite_eq_right h']
  change ‖u-v ∘ Equiv.swap (0:Fin 2) 1‖^2 * 2 ≤ _
  rw [hs,sub_neg_eq_add]
  exact le_min (by nlinarith [pow_le_pow_left₀ (norm_nonneg _) (le_of_not_ge h') 2])
    (by nlinarith)

private theorem late_pole_axis {P : Four} (hP : P ∈ futureCone) (a : Angle) :
    (2:ℝ) • restShape (boostedRestPair P a) 0 = a.val := by
  rw [restShape,total_boostedRestPair P hP,rest_boostedRestPair_spatial P hP]
  let m := invariantMass P
  have hm : 0 < m := invariantMass_pos_of_future _ hP
  change (2:ℝ) • (m⁻¹ • ((m/2) • a.val)) = _
  rw [smul_smul,smul_smul,show (2:ℝ)*m⁻¹*(m/2) = 1 by field_simp,one_smul]

theorem late_pole_distance (hp : total p ∈ futureCone) (ht : total p = total q)
    (i j : Spins 2) :
    ‖restShape p - restShape q ∘ latePoleOrder (latePoleSide (restShape p) (restShape q))‖^2 ≤
      pairDistance p q i j := by
  have h := late_pole_nearer (total_restShape _ hp) (total_restShape _ (ht ▸ hp : total q ∈ futureCone))
  refine h.trans_eq ?_
  obtain ⟨a,ha⟩ := pair_has_restAngle p hp
  obtain ⟨b,hb⟩ := pair_has_restAngle q (ht ▸ hp)
  rw [← ht] at hb
  let P := total p
  change p = boostedRestPair P a at ha
  change q = boostedRestPair P b at hb
  have hP : P ∈ futureCone := hp
  rw [ha,hb,late_pole_axis hP,late_pole_axis hP,pairDistance,
    ← sq_abs,← sq_abs (pairCos _ _ i j),abs_pairCos_boostedRestPair P hP]

end QG.Scalar.Scattering
