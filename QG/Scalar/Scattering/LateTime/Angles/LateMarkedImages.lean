import QG.Scalar.Scattering.LateTime.Angles.LateCutPrices
import QG.Scalar.Scattering.LateTime.Angles.LateMarkError
import QG.Scalar.Scattering.LateTime.Angles.LatePairImages

/-! Positive marked bands at all spectator counts. Above the angular
index allowed by the mass floor the exact kernel vanishes. On the
remaining indices the same cut controls both orientations. -/

noncomputable section
open Set MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass ActiveBands

open private lateMark_band_index from QG.Scalar.Scattering.Collision.Occupation.LateMarkPrice

private theorem late_cut_mark_measurable (W : Shell 2 → Shell 3 → Fin 3 → ℝ)
    (hW : ∀ a, Measurable (fun z : Shell 2 × Shell 3 => W z.1 z.2 a)) (a : Fin 3) :
    Measurable (fun z : Shell 2 × Shell 3 => W (latePhysicalRest z.1) (latePhysicalRest z.2) a) := by
  have h := (measurable_latePhysicalRest 2).prodMap (measurable_latePhysicalRest 3)
  exact (hW a).comp h

set_option maxHeartbeats 900000 in
theorem late_marked_cuts (A : CollisionData) (c : Constants)
    (hA : A.ratio = ratio) (hR : A.Rs ≤ 1/2) :
    ∃ κ ∈ Ioc (0 : ℝ) 1, ∃ a b : ℕ, ∃ H ≥ (0 : ℝ), ∃ L ≥ (0 : ℝ),
      ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ ρ ∈ Ioc (0 : ℝ) (δ^2/2), ∀ (k : ℕ) (o : Bool),
        LateCutControl (m:=0) (l:=1) (weightedMark A c o (canonicalActiveBands.angular k))
          κ δ ρ (H/ρ^a) (L*ρ/δ^b) := by
  obtain ⟨κ,hκ,hfloor⟩ := late_marked_floor A c hR
  obtain ⟨D,hD,hindex⟩ := lateMark_band_index A c canonicalActiveBands
  obtain ⟨a,H,hH,hjet⟩ := late_cut_weight_jet A c hA hR D hD
  obtain ⟨b,L,hL,herr⟩ := late_mark_error A c hA hR D hD
  refine ⟨κ,hκ,a,b,H,hH,L,hL,?_⟩
  intro δ hδ ρ hρ k o
  let d := canonicalActiveBands
  let K := weightedMark A c o (d.angular k)
  have hK : LateCutKernel κ K := by
    refine hfloor o (fun p q z => d.angular k (markDistance o p q z)) (fun z => ?_)
    apply (d.smooth k 0).continuous.measurable.comp
    cases o
    · exact measurable_lowerClock_hardDistance z
    · exact measurable_lowerClock_originalDistance z
  by_cases hk : (4 : ℝ)^k ≤ D/δ
  · have hρδ : ρ ≤ δ := hρ.2.trans ((half_le_self (sq_nonneg _)).trans
      (pow_le_of_le_one hδ.1.le hδ.2 (by decide : 2 ≠ 0)))
    have hv : ρ ∈ Ioc (0 : ℝ) 1 := ⟨hρ.1,hρδ.trans hδ.2⟩
    have hidx := hk.trans (div_le_div_of_nonneg_left (zero_le_one.trans hD) hρ.1 hρδ)
    let W := lateCutWeight ρ k o
    refine ⟨hK,lateCutMark A c o k ρ,lateMarkedKernel A c o W,?_,
      late_marked_transport A c o W,?_,herr _ hδ _ hv k hk o⟩
    · exact hfloor o (fun p q => W (latePhysicalRest p) (latePhysicalRest q))
        (late_cut_mark_measurable W (measurable_lateCutWeight ρ k o))
    · exact hjet _ hv _ ⟨le_rfl,hv.2⟩ k hidx o
  apply late_cut_inactive hK (div_nonneg hH (pow_nonneg hρ.1.le _))
  intro p q hp hm i j
  by_contra hn
  apply hk
  by_cases hk₀ : k = 0
  · rw [hk₀,pow_zero]
    exact (one_le_div hδ.1).mpr (hδ.2.trans hD)
  exact (le_div_iff₀ hδ.1).mpr ((mul_le_mul_of_nonneg_left hm (by positivity)).trans
    (hindex k o p q i j (invariantMass_pos_of_future _ hp) hk₀ hn))

theorem late_marked_rows (A : CollisionData) (c : Constants)
    (hA : A.ratio = ratio) (hR : A.Rs ≤ 1/2) (ϑ : Cutoff) (m l n : ℕ) (hml : m+l = 1) :
    LateBandPrices c ϑ n (latePositiveBands A c canonicalActiveBands m l) := by
  obtain ⟨κ,hκ,a,b,H,hH,L,hL,h⟩ := late_marked_cuts A c hA hR
  refine late_cut_prices c ϑ n (a:=a) (b:=b) hκ hH hL ?_
  rintro δ hδ ρ hρ _ ⟨k,rfl⟩
  have h₀ := h _ hδ _ hρ (k/2)
  have hb : ActiveBands.block canonicalActiveBands A c (k+1) =
      if k % 2 = 0 then originalLaw A c (canonicalActiveBands.angular (k/2))
      else otherLaw A c (canonicalActiveBands.angular (k/2)) := rfl
  dsimp only
  rw [hb]
  rcases (show (m = 0 ∧ l = 1) ∨ (m = 1 ∧ l = 0) by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · split
    · exact h₀ true
    · exact h₀ false
  · split
    · exact (h₀ true).reverse
    · exact (h₀ false).reverse

theorem SmoothMixedCollision.late_physical_steps {c : Constants} {x : Realized c}
    {A : CollisionData} {T : ℝ} (D : SmoothMixedCollision c A T)
    (p : Packets x) (ϑ : Cutoff) (L : ℕ) :
    LateWaveSteps p (adjusted A D.adjustment) ϑ canonicalActiveBands L :=
  D.late_marked_steps p (late_marked_rows (adjusted A D.adjustment) c D.ratio_eq D.mark ϑ) L

end QG.Scalar.Scattering
