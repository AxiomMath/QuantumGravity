import QG.Scalar.Scattering.LateTime.Groups.LateLiftJets
import QG.Scalar.Scattering.LateTime.Waves.LateWaveStep

/-! Sum the radial prices at the finite occupation cutoff. At the first
step on a separated wave the jet comparison uses the input itself. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass ActiveBands
open private latePriceFactor from QG.Scalar.Scattering.LateTime.Groups.LateTable

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData} {ϑ : Cutoff}
    {d : Data} {L : ℕ} {B R : ℝ}

private theorem late_table_price (T : LateTable p A ϑ d L B R)
    (hB : B ∈ Ioc (0 : ℝ) 1) (hR : R*B ≤ 1) (z : ↥(lateIndices L))
    {D F : ℝ} (hD : 0 ≤ D) (hF : F ≤ D) :
    lateSpinCost (2+z.val.1) (2+z.val.2.1) z.val.2.2 *
      (F + (∑' j, (T.lift z.val.1 z.val.2.1 z.val.2.2 j).price) * D) / 4 ≤
    (lateSpinCost (2+z.val.1) (2+z.val.2.1) z.val.2.2 + 2) * D := by
  let S := lateSpinCost (2+z.val.1) (2+z.val.2.1) z.val.2.2
  let P := ∑' j, (T.lift z.val.1 z.val.2.1 z.val.2.2 j).price
  have hS : 0 ≤ S := by unfold S lateSpinCost; positivity
  have hP : 0 ≤ P := tsum_nonneg fun j => (T.lift _ _ _ j).nonneg
  have hrad : 1 ≤ occupationRadialBound ϑ := by
    unfold occupationRadialBound radialMultiplierBound
    exact (le_add_of_nonneg_right (mul_nonneg (by positivity)
      (integral_nonneg fun _ => norm_nonneg _))).trans (le_add_of_nonneg_right (norm_nonneg _))
  have hprod : S*P ≤ 2 := by
    calc
      _ ≤ 2*(S*(occupationRadialBound ϑ/2)*P) := by
        rw [show 2*(S*(occupationRadialBound ϑ/2)*P) = S*P*occupationRadialBound ϑ by ring]
        exact le_mul_of_one_le_right (by positivity) hrad
      _ ≤ 2*(R*B^(lateExcess z.val+2)) :=
        mul_le_mul_of_nonneg_left (T.bound z.val z.property) (by norm_num)
      _ = 2*(R*B*B^(lateExcess z.val+1)) := by rw [pow_succ B (_+1)]; ring
      _ ≤ 2 := (mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (pow_nonneg hB.1.le _) hR).trans
          (pow_le_one₀ hB.1.le hB.2)) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (mul_one _)
  change S*(F+P*D)/4 ≤ (S+2)*D
  linarith only [mul_le_mul_of_nonneg_left hF hS,mul_le_mul_of_nonneg_right hprod hD,
    mul_nonneg hS hD,hD]

set_option maxHeartbeats 900000 in
theorem LateTable.approxJets (p : Packets x) (A : CollisionData) (ϑ : Cutoff)
    (d : Data) (L : ℕ) (hR : A.Rs ≤ 1/2) (hp : ∀ m l, LateRestPrices A c d m l) :
    ∃ b : ℕ, ∃ C ≥ (0 : ℝ), ∀ᶠ B in 𝓝[>] (0 : ℝ), ∀ R : ℝ, R*B ≤ 1 →
    ∀ (T : LateTable p A ϑ d L B R) {E μ D : ℝ} {u : x.H.E},
      E < B → μ ∈ Ioc (0 : ℝ) 1 → 0 ≤ D → LateWave x L E μ D u →
      ∀ N, T.ApproxJets N u 0 (C*D/μ^b) := by
  choose b J hJ hj using fun z : ℕ × ℕ × ℕ =>
    late_lift_jets A c ϑ d hR z.1 z.2.1 z.2.2 L (hp _ _)
  let K (z : ℕ × ℕ × ℕ) := (lateSpinCost (2+z.1) (2+z.2.1) z.2.2 + 2)*J z
  have hK (z) : 0 ≤ K z := by unfold K lateSpinCost; positivity [hJ z]
  let C := ∑ z ∈ lateIndices L, K z
  let a := (lateIndices L).sup b
  refine ⟨a,C,Finset.sum_nonneg (fun z _ => hK z),?_⟩
  filter_upwards [Ioo_mem_nhdsGT one_pos,(eventually_all_finset (lateIndices L)).mpr
    (fun z _ => hj z)] with B hB hjet
  intro R hr T E μ D u hE hμ hD hu N z hz
  obtain ⟨F,hF,hs,hf⟩ := hjet z.val z.property (mem_lateIndices.mp z.property).1
    (mem_lateIndices.mp hz).1 hE hμ hD hu (T.lift z.val.1 z.val.2.1 z.val.2.2)
  refine ⟨u,_,F,by simp,hF,hs,?_⟩
  have hc : K z.val ≤ C := Finset.single_le_sum (fun i _ => hK i) z.property
  have ha : b z.val ≤ a := Finset.le_sup z.property
  refine (late_table_price T ⟨hB.1,hB.2.le⟩ hr z (by positivity [hJ z.val,hμ.1]) hf).trans ?_
  rw [← mul_div_assoc,← mul_assoc]
  exact late_wave_price_mono hμ hD (hK z.val) hc ha

/-- The remaining regularity requirement on the conserving principal
terms. No radial differentiation of a newly produced wave is needed here. -/
def LateImageSteps (p : Packets x) (A : CollisionData) (ϑ : Cutoff) (d : Data) (L : ℕ) : Prop :=
  ∃ b : ℕ, ∃ C ≥ (0 : ℝ), ∀ᶠ B in 𝓝[>] (0 : ℝ), ∀ R : ℝ, R*B ≤ 1 →
    ∀ (T : LateTable p A ϑ d L B R) {E μ D : ℝ}, 0 < E → E < B →
      μ ∈ Ioc (0 : ℝ) 1 → 0 ≤ D → ∀ {u : x.H.E}, LateWave x L E μ D u →
      ∀ (N : ℕ) (t : ℝ), ∃ v, ‖(∑ z, T.conserving N t z) u - v‖ ≤ C*D*μ^3 ∧
        LateWave x L E 0 (C*D/μ^b) v

theorem LateImageSteps.wave (h : LateImageSteps p A ϑ d L) (hR : A.Rs ≤ 1/2)
    (hp : ∀ m l, LateRestPrices A c d m l) : LateWaveSteps p A ϑ d L := by
  obtain ⟨a,I,hI,hi⟩ := h
  obtain ⟨b,J,hJ,hj⟩ := LateTable.approxJets p A ϑ d L hR hp
  refine ⟨a+b,I+J,add_nonneg hI hJ,?_⟩
  filter_upwards [hi,hj] with B him hjet
  intro R hr T E μ D hE hB hμ hD u hu N t
  obtain ⟨v,hv,hw⟩ := him R hr T hE hB hμ hD hu N t
  refine ⟨(hjet R hr T hB hμ hD hu N).move (by simp)
    (late_wave_price_mono hμ hD hJ (le_add_of_nonneg_left hI) (by omega)),v,?_,
    hw.mono le_rfl le_rfl (late_wave_price_mono hμ hD hI (le_add_of_nonneg_right hJ) (by omega))⟩
  exact hv.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hJ) hD) (pow_nonneg hμ.1.le _))

end QG.Scalar.Scattering
