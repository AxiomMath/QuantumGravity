import QG.Scalar.Scattering.Trees.Vertices.SoftCurrentRecoil
import QG.Scalar.Scattering.SoftLimits.Packets.SoftHardMargins
import QG.Scalar.Scattering.SoftLimits.Marks.SoftNominalPair
import QG.Scalar.Scattering.Collision.Occupation.MarkedLorentz
import QG.Scalar.Scattering.Trees.Vertices.TreeScale

/-! Embed the hard pair labels and separate the soft direction from
its four-momentum. This chart is smooth at zero marked momentum. -/

noncomputable section
open Filter Set
open scoped Topology ContDiff Matrix.Norms.Frobenius InnerProductSpace

namespace QG.Scalar.Scattering.SoftPoleChart
open ScalarModel

local notation "I₄" => PairIndex 2 2
local notation "I₅" => PairIndex 2 3
local notation "X" => (Shell 2 × Shell 2) × Space3 × Four
local notation "Y" => (I₅ → Four) × (I₅ → Mode)

private def hard : I₄ ↪ I₅ where
  toFun := Sum.map id Fin.castSucc
  inj' := by
    rintro (a | a) (b | b) <;> simp

private theorem image_hard :
    Finset.univ.map hard = Finset.univ.erase (Sum.inr (2 : Fin 3)) := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx
    apply Finset.mem_erase.mpr
    refine ⟨?_,Finset.mem_univ _⟩
    rcases a with a | a
    · exact Sum.inl_ne_inr
    · exact fun h => Fin.ne_of_lt (Fin.castSucc_lt_last a) (Sum.inr.inj h)
  · rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp [PairIndex]

private def chart (i : Spins 2) (j : Spins 3) (x : X) : Y :=
  (Sum.elim (nullVec ∘ x.1.1)
    (Fin.snoc (fun b => -nullVec (x.1.2 b)) (-x.2.2)),
   Sum.elim (fun b => basisMode (x.1.1 b) (i b))
    (Fin.snoc (fun b => basisMode (x.1.2 b) (firstTwo j b)) (basisMode x.2.1 (j 2))))

private theorem restrict (i : Spins 2) (j : Spins 3) (x : X) :
    (chart i j x).1 ∘ hard = signedLegs x.1.1 x.1.2 ∧
    (chart i j x).2 ∘ hard = Sum.elim
      (fun b => basisMode (x.1.1 b) (i b)) (fun b => basisMode (x.1.2 b) (firstTwo j b)) := by
  constructor <;> funext a <;> rcases a with a | a
  · rfl
  · fin_cases a <;> rfl
  · rfl
  · fin_cases a <;> rfl

private theorem smooth (i : Spins 2) (j : Spins 3) (x : X)
    (hp : ∀ a, x.1.1 a ≠ 0) (hq : ∀ b, x.1.2 b ≠ 0) (hl : x.2.1 ≠ 0) :
    ContDiffAt ℝ ∞ (chart i j) x := by
  have h₁ : ContDiffAt ℝ ∞ (fun y : X => y.1.1) x := contDiffAt_fst.fst
  have h₂ : ContDiffAt ℝ ∞ (fun y : X => y.1.2) x := contDiffAt_fst.snd
  refine ContDiffAt.prodMk (contDiffAt_pi.mpr ?_) (contDiffAt_pi.mpr ?_)
  · rintro (a | b)
    · have h := contDiffAt_pi.mp h₁ a
      exact (h.norm ℝ (hp a)).prodMk h
    · cases b using Fin.lastCases with
      | last =>
        simp only [Sum.elim_inr,Fin.snoc_last]
        exact contDiffAt_snd.snd.neg
      | cast b =>
        simp only [Sum.elim_inr,Fin.snoc_castSucc]
        have h := contDiffAt_pi.mp h₂ b
        exact ((h.norm ℝ (hq b)).prodMk h).neg
  · rintro (a | b)
    · exact (smooth_basisMode (hp a) (i a)).fun_comp x (f := fun y : X => y.1.1 a)
        (contDiffAt_pi.mp h₁ a)
    · cases b using Fin.lastCases with
      | last =>
        simp only [Sum.elim_inr,Fin.snoc_last]
        exact (smooth_basisMode hl (j 2)).fun_comp x (f := fun y : X => y.2.1) contDiffAt_snd.fst
      | cast b =>
        simp only [Sum.elim_inr,Fin.snoc_castSucc]
        exact (smooth_basisMode (hq b) (firstTwo j b)).fun_comp x (f := fun y : X => y.1.2 b)
          (contDiffAt_pi.mp h₂ b)

private theorem actual (p : Shell 2) (q : Shell 3) (i : Spins 2) (j : Spins 3) (hm : q 2 ≠ 0) :
    chart i j ((p, firstTwo q), unitDirection (q 2), nullVec (q 2)) =
      (signedLegs p q,
        Sum.elim (fun b => basisMode (p b) (i b)) (fun b => basisMode (q b) (j b))) := by
  have hdir := basisMode_dilate _ (inv_pos.mpr (norm_pos_iff.mpr hm)) (q 2) (j 2)
  apply Prod.ext <;> funext a <;> rcases a with a | b
  · rfl
  · fin_cases b <;> rfl
  · rfl
  · fin_cases b
    · rfl
    · rfl
    · exact hdir

private theorem nominal (p q : Shell 2) (l : Space3) (i : Spins 2) (j : Spins 3)
    (hp : ∀ a, p a ≠ 0) (hq : ∀ b, q b ≠ 0) (hl : l ≠ 0) :
    let z := chart i j ((p,q),l,0)
    (∀ a, minkowski (z.1 a) (z.1 a) = 0) ∧
    (∀ a, CovariantScreen (z.1 a) (z.2 a).1) ∧
    z.1 (.inr 2) = 0 ∧ z.2 (.inr 2) = basisMode l (j 2) := by
  intro z
  let w : Shell 3 := ![q 0,q 1,l]
  have hw : ∀ b, w b ≠ 0 := by
    intro b
    fin_cases b
    · exact hq 0
    · exact hq 1
    · exact hl
  have hs := signed_basisMode_covariantScreen p w i j hp hw
  have hn := signedLegs_null_on_pairTriple p w
  have hz : z.1 (.inr 2) = 0 := by
    change - (0 : Four) = 0
    exact neg_zero
  refine ⟨?_,?_,hz,rfl⟩
  · rintro (a | b)
    · exact hn (.inl a)
    · fin_cases b
      · exact hn (.inr 0)
      · exact hn (.inr 1)
      · change minkowski (z.1 (.inr 2)) (z.1 (.inr 2)) = 0
        simp [hz,minkowski]
  · rintro (a | b)
    · exact hs (.inl a)
    · fin_cases b
      · exact hs (.inr 0)
      · exact hs (.inr 1)
      · refine ⟨(hs (.inr 2)).1,(hs (.inr 2)).2.1,?_⟩
        have hz' : at4 0 = 0 := by
          funext t
          exact Fin.cases rfl (fun _ => rfl) t
        simp [hz,hz']

private def domain (P Q : Set (Shell 2)) (δ : ℝ) : Set X :=
  ((P ×ˢ Q) ∩ {z | dist (total z.1) (total z.2) ≤ δ}) ×ˢ
    Metric.sphere (0 : Space3) 1 ×ˢ Metric.closedBall (0 : Four) 1

private theorem bounds {P Q : Set (Shell 2)} (h : Hard P Q) {δ : ℝ}
    (hreg : ∀ p ∈ P, ∀ q ∈ Q, dist (total p) (total q) ≤ δ →
      ∀ A : Finset I₄, A.card = 2 → squareMass (signedLegs p q) A ≠ 0) :
    ∃ K : Set Y, IsCompact K ∧
      (∀ y ∈ K, ∀ A : Finset I₄, A.card = 2 → squareMass (y.1 ∘ hard) A ≠ 0) ∧
      ∃ C ≥ (0 : ℝ), ∀ i j, ∀ x ∈ domain P Q δ, chart i j x ∈ K ∧
        ∀ z ∈ domain P Q δ, dist (chart i j x) (chart i j z) ≤ C * dist x z := by
  let D := domain P Q δ
  let F (x : X) (b : Spins 2 × Spins 3) := chart b.1 b.2 x
  have htotal : Continuous (total : Shell 2 → Four) := by unfold total nullVec; fun_prop
  have hD : IsCompact D :=
    ((h.1.prod h.2.1).inter_right (isClosed_le
      ((htotal.comp continuous_fst).dist (htotal.comp continuous_snd)) continuous_const)).prod
      ((isCompact_sphere _ _).prod (isCompact_closedBall _ _))
  obtain ⟨d,hd,hP,hQ,_⟩ := h.2.2
  have hf (x) (hx : x ∈ D) : ContDiffAt ℝ ∞ F x := by
    apply contDiffAt_pi.mpr
    intro b
    exact smooth b.1 b.2 x
      (fun a => norm_pos_iff.mp (hd.trans_le ((hP _ hx.1.1.1).1 a)))
      (fun a => norm_pos_iff.mp (hd.trans_le ((hQ _ hx.1.1.2).1 a)))
      (norm_pos_iff.mp ((mem_sphere_zero_iff_norm.mp hx.2.1).symm ▸ zero_lt_one))
  have hl : LocallyLipschitzOn D F := by
    intro x hx
    obtain ⟨L,t,ht,hL⟩ := ((hf x hx).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith
    exact ⟨L,t,mem_nhdsWithin_of_mem_nhds ht,hL⟩
  obtain ⟨C,hC⟩ := hl.exists_lipschitzOnWith_of_compact hD
  let K := ⋃ b : Spins 2 × Spins 3, (fun x => F x b) '' D
  have hK : IsCompact K := isCompact_iUnion fun b => hD.image_of_continuousOn
    ((continuous_apply b).comp_continuousOn hC.continuousOn)
  refine ⟨K,hK,?_,C,C.coe_nonneg,?_⟩
  · intro y hy
    obtain ⟨b,x,hx,rfl⟩ := mem_iUnion.mp hy
    rw [show (F x b).1 ∘ hard = _ from (restrict b.1 b.2 x).1]
    exact hreg _ hx.1.1.1 _ hx.1.1.2 hx.1.2
  intro i j x hx
  refine ⟨mem_iUnion.mpr ⟨(i,j),x,hx,rfl⟩,?_⟩
  intro z hz
  refine le_trans ?_ (hC.dist_le_mul x hx z hz)
  rw [dist_eq_norm,dist_eq_norm]
  exact norm_le_pi_norm (F x - F z) (i,j)

set_option maxHeartbeats 1400000 in
/-- Linear control for an arbitrary conserving reference pair, including
the drift of all the hard polarizations. Only the true four gaps appear. -/
theorem entry (c : Constants) {P Q : Set (Shell 2)} (h : Hard P Q) {δ : ℝ} (hd : 0 < δ)
    (hreg : ∀ p ∈ P, ∀ q ∈ Q, dist (total p) (total q) ≤ δ →
      ∀ A : Finset I₄, A.card = 2 → squareMass (signedLegs p q) A ≠ 0) :
    ∃ C ≥ (0 : ℝ), ∀ p ∈ P, ∀ q : Shell 3, firstTwo q ∈ Q → total p = total q →
      q 2 ≠ 0 → ‖q 2‖ ≤ min 1 δ →
      (∀ A : Finset I₅, A.card = 2 → squareMass (signedLegs p q) A ≠ 0) →
      ∀ y ∈ Q, total y = total q → ∀ L ≥ (0 : ℝ), (∀ a, a ≠ Sum.inr 2 →
        let k := signedLegs p q a
        |(k.1 - ⟪k.2,unitDirection (q 2)⟫_ℝ)⁻¹| ≤ L) →
      ∀ (i : Spins 2) (j : Spins 3) (u v : Axis), j 2 = .inl (u,v) →
        let T := fun z : Shell 2 => ∑ a, Tsoft (nullVec (z a)) (unitDirection (q 2)) u v
        ‖(‖q 2‖ : ℂ) * treeEntry c p q i j -
          ((c.vertex / 2 * (T p - T y) : ℝ) : ℂ) * treeEntry c p y i (firstTwo j)‖ ≤
          C * (‖q 2‖ + L * max (dist y (firstTwo q)) ‖q 2‖) := by
  obtain ⟨K,hK,hsq,M,hM,hchart⟩ := bounds h hreg
  obtain ⟨B,hB,hcost⟩ := softCurrent_recoil c hard _ image_hard (by decide) hK hsq
  obtain ⟨e,he,hP,hQ,_⟩ := h.2.2
  refine ⟨B * (1 + M), by positivity, ?_⟩
  intro p hp q hq ht hm hδ htrue y hy hty L hL hgap i j u v hj T
  let l := unitDirection (q 2)
  let x : X := ((p,firstTwo q),l,nullVec (q 2))
  let z : X := ((p,y),l,0)
  have hl : ‖l‖ = 1 := by
    rw [show l = ‖q 2‖⁻¹ • q 2 from rfl, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hm)]
  have hl' : l ∈ Metric.sphere (0 : Space3) 1 := mem_sphere_zero_iff_norm.mpr hl
  have hq₂ : ‖nullVec (q 2)‖ = ‖q 2‖ := by simp [nullVec,Prod.norm_def]
  have hx : x ∈ domain P Q δ := by
    refine ⟨⟨⟨hp,hq⟩,?_⟩,hl',mem_closedBall_zero_iff.mpr (hq₂.trans_le
      (hδ.trans (min_le_left _ _)))⟩
    change dist (total p) (total (firstTwo q)) ≤ δ
    rw [ht, dist_eq_norm, show total q - total (firstTwo q) = nullVec (q 2) by
      simp [total,firstTwo,Fin.sum_univ_two,Fin.sum_univ_three], hq₂]
    exact hδ.trans (min_le_right _ _)
  have hz : z ∈ domain P Q δ := by
    refine ⟨⟨⟨hp,hy⟩,?_⟩,hl',Metric.mem_closedBall_self zero_le_one⟩
    change dist (total p) (total y) ≤ δ
    rw [ht,hty,dist_self]
    exact hd.le
  have hp₀ (a) := norm_pos_iff.mp (he.trans_le ((hP p hp).1 a))
  have hy₀ (a) := norm_pos_iff.mp (he.trans_le ((hQ y hy).1 a))
  have hq₀ (b) : q b ≠ 0 := by
    fin_cases b
    · exact norm_pos_iff.mp (he.trans_le ((hQ _ hq).1 0))
    · exact norm_pos_iff.mp (he.trans_le ((hQ _ hq).1 1))
    · exact hm
  have hmodes := signed_basisMode_covariantScreen p q i j hp₀ hq₀
  have ha := actual p q i j hm
  obtain ⟨hn,hs,hzero,hspin⟩ := nominal p y l i j hp₀ hy₀ (norm_pos_iff.mp (hl.symm ▸ zero_lt_one))
  obtain ⟨hxK,hLip⟩ := hchart i j x hx
  have hzK := (hchart i j z hz).1
  have htotal : ∑ a, signedLegs p q a = 0 := by rw [signedLegs_sum_eq, ht, sub_self]
  have htotal' : ∑ a, (chart i j z).1 (hard a) = 0 := by
    change ∑ a, ((chart i j z).1 ∘ hard) a = 0
    rw [(restrict i j z).1, signedLegs_sum_eq]
    exact sub_eq_zero.mpr (ht.trans hty.symm)
  have hT : (∑ a, Tsoft ((chart i j z).1 (hard a)) l u v) = T p - T y := by
    change (∑ a, Tsoft (((chart i j z).1 ∘ hard) a) l u v) = _
    rw [(restrict i j z).1,Fintype.sum_sum_type]
    simp only [T,z,signedLegs,Function.comp_apply,Sum.elim_inl,Sum.elim_inr,
      softSignedTT_neg,Matrix.neg_apply,Finset.sum_neg_distrib,sub_eq_add_neg,l]
  have hne (a : I₄) : hard a ≠ Sum.inr 2 := by
    have hmem : hard a ∈ Finset.univ.map hard :=
      Finset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩
    rw [image_hard] at hmem
    exact (Finset.mem_erase.mp hmem).1
  change chart i j x = _ at ha
  rw [ha] at hxK
  have price := hcost _ hxK _ hzK (q 2) hm htotal (signedLegs_null_on_pairTriple p q)
    hmodes htrue rfl htotal' hn hs hzero u v (hj ▸ hspin) L hL (fun a => hgap _ (hne a))
  have hdist : dist x z = max (dist y (firstTwo q)) ‖q 2‖ := by
    simp only [x,z,Prod.dist_eq,dist_self,dist_zero_right,hq₂,max_eq_right (dist_nonneg),
      max_eq_right (norm_nonneg _),dist_comm (firstTwo q)]
  have hdist' := hLip z hz
  rw [ha,hdist] at hdist'
  change (∑ a, Tsoft ((chart i j z).1 (hard a)) (unitDirection (q 2)) u v) = _ at hT
  rw [hT,(restrict i j z).1,(restrict i j z).2] at price
  refine price.trans ?_
  rw [mul_assoc B]
  apply mul_le_mul_of_nonneg_left _ hB
  have h₁ := mul_le_mul_of_nonneg_left hdist' hL
  nlinarith only [h₁,mul_nonneg hM (norm_nonneg (q 2)),
    mul_nonneg hL ((norm_nonneg (q 2)).trans (le_max_right (dist y (firstTwo q)) _))]

end QG.Scalar.Scattering.SoftPoleChart
