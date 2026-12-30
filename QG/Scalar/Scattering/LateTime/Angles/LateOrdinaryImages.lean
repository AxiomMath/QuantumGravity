import QG.Scalar.Scattering.LateTime.Angles.LateShellTrack

/-! The entire ordinary contribution has an exact Cartesian first jet.
This includes the ordinary quintic in the two marked orientations. -/

noncomputable section
open Filter Set MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass ActiveBands

open private lateNonpair_inactiveLaw from QG.Scalar.Scattering.LateTime.Angles.LateNonpairPrices

def lateOrdinaryBands (A : CollisionData) (c : Constants) (d : Data)
    (m l : ℕ) : Set (KernelRS (2+m) (2+l)) :=
  {K | ∃ k, (k = 0 ∨ 2 ≤ m+l) ∧ K = block d A c k (2+m) (2+l)}

private theorem late_ordinary_cases {A : CollisionData} {c : Constants} {d : Data}
    {m l : ℕ} {K : KernelRS (2+m) (2+l)} (h : K ∈ lateOrdinaryBands A c d m l) :
    K = 0 ∨ K = ordinaryBlock A c := by
  obtain ⟨k,hk,rfl⟩ := h
  cases k with
  | zero =>
    by_cases hd : 5 ≤ 2+m+(2+l)
    · right
      funext p q i j
      exact ite_eq_left hd
    left
    funext p q i j
    exact ite_eq_right hd
  | succ k =>
    left
    have hL := lateNonpair_inactiveLaw A c (d.angular (k/2))
      (show 2 ≤ 2+m by omega) (show 2 ≤ 2+l by omega) (by omega) (decide (k%2 = 0))
    simpa only [decide_eq_true_eq,ActiveBands.block] using hL

set_option maxHeartbeats 800000 in
theorem late_ordinary_rows (A : CollisionData) (c : Constants) (hR : A.Rs ≤ 1/2)
    (ϑ : Cutoff) (d : Data) (m l n : ℕ) :
    LateBandPrices c ϑ n (lateOrdinaryBands A c d m l) := by
  obtain ⟨κ,hκ,hfloor⟩ := late_lab_floor A c hR
  obtain ⟨a,C,hC,hchart⟩ := late_fixed_chart m l
  obtain ⟨b,H,hH,hjet⟩ := late_ordinary_jet A c (2+m) (2+l) (by omega) (by omega)
  let V := (occupationRestMeasure m).real univ
  let J := C^2 + V*(H*C^2)
  have hV : 0 ≤ V := measureReal_nonneg
  have hJ : 0 ≤ J := by unfold J; positivity
  refine late_lab_exact c ϑ n (b:=b+a*2) hκ (right_mem_Ioc.mpr zero_lt_one) hJ ?_ ?_ ?_
  · rintro _ ⟨k,_,rfl⟩
    exact hfloor d k m l
  · rintro _ ⟨k,_,rfl⟩
    exact measurable_lowerClock_block d A c k (2+m) (2+l) (by omega) (by omega)
  intro δ hδ K hK
  let B := C/δ^a
  let G := H/δ^b*B^2
  have hB : 1 ≤ B := late_one_le_price hδ hC
  have hG : 0 ≤ G := by unfold G; positivity [hδ.1]
  refine hchart hδ le_rfl (B:=B) le_rfl hG ?_ ?_ ?_
  · unfold B
    rw [div_pow,← pow_mul]
    exact late_lab_enlarge hδ (sq_nonneg _) (le_add_of_nonneg_right (by positivity)) (by omega)
  · change V*G ≤ _
    unfold G B
    rw [div_pow,← pow_mul,div_mul_div_comm,← pow_add,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (pow_nonneg hδ.1.le _)
  intro u q _ _ hq p hp hm hleg i j
  rcases late_ordinary_cases hK with rfl | rfl
  · exact LateLabJet.zero (.of_forall fun _ => rfl) hG
  have hK' : LateLabJet (fun z : Shell (2+m) × Shell (2+l) =>
      ordinaryBlock A c z.1 z.2 i j) (p q,q) (H/δ^b) :=
    hjet _ hδ _ _ (hp.symm ▸ hq.future hδ.1) hp (hp.symm ▸ hq.energy)
      (hp.symm ▸ hq.mass) hleg hq.leg i j
  exact LateLabJet.comp (hm.pair_id (one_le_pow₀ hB)) hK' (one_le_pow₀ hB)

def latePositiveBands (A : CollisionData) (c : Constants) (d : Data)
    (m l : ℕ) : Set (KernelRS (2+m) (2+l)) :=
  Set.range (fun k => block d A c (k+1) (2+m) (2+l))

theorem late_rows_of_positive {A : CollisionData} {c : Constants} {ϑ : Cutoff} {d : Data}
    (hR : A.Rs ≤ 1/2) (h : ∀ m l n, m+l ≤ 1 → LateBandPrices c ϑ n
      (latePositiveBands A c d m l)) (m l n : ℕ) : LateRowPrices A c ϑ d m l n := by
  have ho := late_ordinary_rows A c hR ϑ d m l n
  by_cases hm : m+l ≤ 1
  · apply (ho.union (h m l n hm)).rows
    rintro (_ | k)
    · exact Or.inl ⟨0,Or.inl rfl,rfl⟩
    · exact Or.inr ⟨k,rfl⟩
  exact ho.rows (fun k => ⟨k,Or.inr (by omega),rfl⟩)

end QG.Scalar.Scattering
