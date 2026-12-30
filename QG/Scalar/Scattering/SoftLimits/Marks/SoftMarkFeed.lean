import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkImage
import QG.Scalar.Scattering.Shifts.SoftShiftTravel
import QG.Scalar.Scattering.SoftLimits.Packets.SoftHardMargins

/-! Pointwise location of the ordered marked wave before two cubics.
A nonzero active sample forces the first two legs into an arbitrarily
small enlargement of the incident hard support. -/

noncomputable section
open Filter Set
open scoped Topology Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift
open private softSliceClose_smooth_symmetrize from QG.Scalar.Scattering.SoftLimits.Packets.SoftSliceClose
open private fastFive_mem_of_smooth_ne_zero from QG.Scalar.Scattering.Trees.Vertices.FastFiveSupport

variable {c : Constants} {P Q U : Set (Shell 2)} {F : Set (Sector 2)}
    {B δ : ℝ}

/-- Cartesian incident column for the two operations on the outgoing end. -/
def softMarkFeed (c : Constants) (B a t : ℝ) (u : Sector 2) : Sector 3 :=
  cartesian c (hardShiftFreeMarked c B c.mass t (rescalePacket a (symmetrize u)))

theorem softMark_enlarge (hard : Hard U Q) (hf : SmoothPackets c F U) :
    ∃ δ > (0 : ℝ), ∃ P, Hard P Q ∧ SmoothPackets c F P ∧
      ∀ q ∈ U, ∀ y, dist y q ≤ δ → y ∈ P := by
  obtain ⟨δ,hδ,P,Q',hPQ,hP,hQ,_⟩ := softHardMargins hard
  obtain ⟨hP',_,d,hd,h₁,h₂,h₃⟩ := hPQ
  have hsub : Q ⊆ Q' := fun q hq => hQ q hq q ((dist_self _).trans_le hδ.le)
  refine ⟨δ,hδ,P,⟨hP',hard.2.1,d,hd,h₁,fun q hq => h₂ q (hsub hq),
    fun p hp q hq => h₃ p hp q (hsub hq)⟩,⟨?_,hf.2⟩,hP⟩
  intro u hu
  obtain ⟨⟨ho,hs⟩,hm⟩ := hf.1 u hu
  exact ⟨⟨ho,hs.mono fun q hq h => hq fun h' => h (hP q h' q ((dist_self _).trans_le hδ.le))⟩,hm⟩

private theorem feed_active {k : Shell 3} {t : ℝ} {v : Sector 2} {l : Spins 3}
    (h : hardShiftFreeMarked c B c.mass t v k l ≠ 0) :
    massShell k ∧ hardShiftMask c B (arguments k) ≠ 0 ∧
      ∃ i z, activeSample k z ∧ ∃ b, v (incoming c k i z.1 z.2) b ≠ 0 := by
  by_cases hk : massShell k ∧ hardShiftMask c B (arguments k) ≠ 0 ∧ energy k ≤ c.mass
  · refine ⟨hk.1,hk.2.1,?_⟩
    by_contra! hz
    apply h
    rw [hardShiftFreeMarked,ite_eq_left hk]
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro i _
    apply mul_eq_zero_of_right
    apply MeasureTheory.integral_eq_zero_of_ae
    refine .of_forall fun z => ?_
    dsimp only [sample,Pi.zero_apply]
    split_ifs with hs
    · simp only [hz i z hs.1,mul_zero,Finset.sum_const_zero]
    · simp
  exact (h (by simp only [hardShiftFreeMarked,ite_eq_right hk])).elim

theorem softMark_feed_cut (hB : 0 < B) (hb : B ≤ c.mass/2) (hard : Hard U Q)
    (hf : SmoothPackets c F U) (hδ : 0 < δ)
    (hP : ∀ q ∈ U, ∀ y, dist y q ≤ δ → y ∈ P) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u ∈ F, ∀ t k i, softMarkFeed c B a t u k i ≠ 0 →
      a⁻¹ • firstTwo k ∈ softMarkPairCut c P := by
  have hU := (hard_permutedShellSet hard).1
  have htot : Continuous (fun q : Shell 2 => (total q).1) := by
    unfold total nullVec
    fun_prop
  obtain ⟨M,hM⟩ := hU.bddAbove_image htot.continuousOn
  let C := max M 1
  have hC : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  have hF := softSliceClose_smooth_symmetrize hard.1 hf
  filter_upwards [self_mem_nhdsWithin,softShift_travel c hB hb (mul_pos two_pos hC) hδ]
    with a ha ht u hu t k i hn
  have ha' : 0 < a := ha
  let y := c.hbar • k
  obtain ⟨hy,hm,j,z,hz,l,hl⟩ := feed_active
    (show hardShiftFreeMarked c B c.mass t (rescalePacket a (symmetrize u)) y i ≠ 0 by
      intro he; exact hn (by rw [softMarkFeed,cartesian,he,zero_div]))
  let p := incoming c y j z.1 z.2
  have hp : a⁻¹ • p ∈ permutedShellSet U := by
    apply fastFive_mem_of_smooth_ne_zero hU.isClosed hF (mem_image_of_mem _ hu) (i := l)
    intro he
    exact hl (by rw [rescalePacket,he,mul_zero])
  have hpE : (total (a⁻¹ • p)).1 ≤ C :=
    (hM (mem_image_of_mem _ hp)).trans (le_max_left _ _)
  rw [total_smul _ (inv_pos.mpr ha').le,Prod.smul_fst,smul_eq_mul,inv_mul_le_iff₀ ha'] at hpE
  have hE : energy y ≤ 2*C*a := by
    have hbound : energy y/2 ≤ (total p).1 :=
      (hardShiftMask_incomingBand c hB hb hy hm j hz.1 z.2).2.2.1
    linarith only [hbound,hpE]
  obtain ⟨σ,hσ⟩ := hp
  refine ⟨σ,hP _ hσ _ ((dist_pi_le_iff hδ.le).mpr fun b => ?_)⟩
  have he : (c.hbar • (a⁻¹ • firstTwo k)) (σ b) = a⁻¹ • y (σ b).castSucc := by
    rw [smul_comm c.hbar a⁻¹]
    have hleg : (c.hbar • firstTwo k) = fun i : Fin 2 => y i.castSucc := by
      funext d; fin_cases d <;> rfl
    rw [hleg]
    rfl
  simp only [Function.comp_apply,he,Pi.smul_apply]
  rw [dist_smul₀,Real.norm_of_nonneg (inv_pos.mpr ha').le,inv_mul_le_iff₀ ha',mul_comm a δ,
    dist_comm]
  exact ht y hy hm hE j z hz (σ b)

end QG.Scalar.Scattering
