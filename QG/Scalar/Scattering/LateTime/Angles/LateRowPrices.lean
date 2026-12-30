import QG.Scalar.Scattering.LateTime.Angles.LateActiveBands
import QG.Scalar.Scattering.LateTime.Angles.LateRowLift
import QG.Scalar.Scattering.LateTime.Groups.LateTableJets

/-! Reduction of the Cartesian image estimate to one scalar integral
at one pair of active arities. The band count uses four of the seven
powers of the separation margin in the norm approximation. -/

noncomputable section
open Filter MeasureTheory Set ContinuousLinearMap
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass ActiveBands

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {ϑ : Cutoff} {d : Data} {m l n L : ℕ}

/-- A single scalar row on the two physical momentum spaces. -/
def LateRowPrices (A : CollisionData) (c : Constants) (ϑ : Cutoff) (d : Data)
    (m l n : ℕ) : Prop :=
  ∃ b : ℕ, ∃ C ≥ (0 : ℝ), ∃ e > (0 : ℝ),
    ∀ {E μ D : ℝ} {U : Sector (2+m+n)}, 0 < E → E ≤ e →
      μ ∈ Ioc (0 : ℝ) 1 → 0 ≤ D → LateWaveJet c U E μ D →
      ∀ (k : ℕ) (t : ℝ) (a : Spins n) (i : Spins (2+m)) (j : Spins (2+l)),
        LateRowApprox c E (C*D*μ^7) (C*D/μ^b)
          (lateConservingRow c ϑ (width d k) t (block d A c k (2+m) (2+l)) a i j U)

private theorem late_row_budget {μ D C J K P V : ℝ} (hμ : 0 < μ)
    (hD : 0 ≤ D) (hC : 0 ≤ C) (hJ : 0 ≤ J) (hK : 0 ≤ K) (hP : 0 ≤ P)
    (hV : V ≤ J/μ^4) (b : ℕ) :
    V * (P * (C*D*μ^7)) ≤ (J*P*(1+K)*C)*D*μ^3 ∧
    V * (P * (K * (C*D/μ^b))) ≤ (J*P*(1+K)*C)*D/μ^(b+4) := by
  constructor
  · calc
      _ ≤ J/μ^4 * (P * (C*D*μ^7)) := mul_le_mul_of_nonneg_right hV (by positivity)
      _ = J*P*1*C*D*μ^3 := by field_simp
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right hK
  calc
    _ ≤ J/μ^4 * (P * (K * (C*D/μ^b))) := mul_le_mul_of_nonneg_right hV (by positivity)
    _ = J*P*K*C*D/μ^(b+4) := by rw [pow_add]; ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_left zero_le_one

set_option maxHeartbeats 800000 in
private theorem late_row_lift (L : ℕ) (h : LateRowPrices A c ϑ d m l n) :
    ∃ b : ℕ, ∃ C ≥ (0 : ℝ), ∀ᶠ B in 𝓝[>] (0 : ℝ),
    ∀ {x : Realized c} {p : Packets x} {N : ℕ} {E μ D : ℝ} {u : x.H.E},
      2+m+n ≤ L → 2+l+n ≤ L → 2+m+n ≤ N → 2+l+n ≤ N →
      0 < E → E < B → μ ∈ Ioc (0 : ℝ) 1 → 0 ≤ D → LateWave x L E μ D u →
      ∀ (H : ∀ k, LateLift p (block d A c k (2+m) (2+l)) B n) (t : ℝ),
        Summable (fun k => (H k).principal ϑ (width d k) N t) →
        LateWaveApprox x L E (C*D*μ^3) (C*D/μ^b)
          ((∑' k, (H k).principal ϑ (width d k) N t) u) := by
  obtain ⟨b,C,hC,e,he,hrow⟩ := h
  obtain ⟨e',he',J,hJ,hbands⟩ := late_conserving_row_finite A c d
  obtain ⟨K,hK,hlift⟩ := LateLift.principal_approx c l n
  let P := lateSpinCost (2+m) (2+l) n
  have hP : 0 ≤ P := by unfold P lateSpinCost; positivity
  refine ⟨b+4,J*P*(1+K)*C,by positivity,?_⟩
  have hcap := mul_pos (planck_pos c) (Real.exp_pos (-((L:ℝ)^2)))
  filter_upwards [Ioo_mem_nhdsGT he,Ioo_mem_nhdsGT he',Ioo_mem_nhdsGT hcap] with B h₁ h₂ h₃
  intro x p N E μ D u hi ho hi' ho' hE hB hμ hD hu H t hsum
  obtain ⟨S,hS,hs⟩ := hbands μ hμ
  obtain ⟨U,hw,hj⟩ := hu.cut hB h₃.2.le hμ.1 (by omega) hi' hi
  have hgate : E ≤ gateActiveCap c B n := by
    rw [late_gate_cap h₃.2.le (by omega)]
    exact hB.le
  let V (k : ℕ) := (H k).principal ϑ (width d k) N t u
  have hmeas (k : ℕ) := measurable_lowerClock_block d A c k (2+m) (2+l) (by omega) (by omega)
  have hz (k : ℕ) (hk : k ∉ S) : V k = 0 :=
    (H k).principal_zero ϑ _ t hw hj hgate (hmeas k)
      (hs (hB.trans h₂.2).le hj k hk ϑ _ t)
  have heq : (∑' k, (H k).principal ϑ (width d k) N t) u = ∑ k ∈ S, V k := by
    have hh : (∑' k, V k) = (∑' k, (H k).principal ϑ (width d k) N t) u :=
      ((ContinuousLinearMap.apply ℂ x.H.E u).hasSum hsum.hasSum).tsum_eq
    exact hh.symm.trans (tsum_eq_sum hz)
  have hv (k : ℕ) (_ : k ∈ S) :
      LateWaveApprox x L E (P*(C*D*μ^7)) (P*(K*(C*D/μ^b))) (V k) :=
    hlift (H k) ϑ _ t (by positivity [hμ.1]) (by positivity [hμ.1]) hB h₃.2.le ho' ho
      hw hj (hmeas k) (hrow hE (hB.trans h₁.2).le hμ hD hj k t)
  obtain ⟨hε,hprice⟩ := late_row_budget hμ.1 hD hC hJ hK hP hS b
  rw [heq]
  exact (LateWaveApprox.sum_const S hv).mono hε hprice

/-- The counts vary over a finite set fixed before the gate, precision
and two dates. All table choices can use the same row estimates. -/
theorem late_image_steps (p : Packets x) (L : ℕ)
    (h : ∀ m l n, LateRowPrices A c ϑ d m l n) :
    LateImageSteps p A ϑ d L := by
  choose b C hC hrow using fun z : ↥(lateIndices L) =>
    late_row_lift L (h z.val.1 z.val.2.1 z.val.2.2)
  let a := Finset.univ.sup b
  let K := ∑ z, C z
  have hK : 0 ≤ K := Finset.sum_nonneg fun z _ => hC z
  refine ⟨a,K,hK,?_⟩
  filter_upwards [eventually_all.mpr hrow] with B hB
  intro R _ T E μ D hE hE' hμ hD u hu N t
  have hv (z : ↥(lateIndices L)) (_ : z ∈ Finset.univ) :
      LateWaveApprox x L E (C z*D*μ^3) (C z*D/μ^a) (T.conserving N t z u) := by
    unfold LateTable.conserving
    split
    next hz =>
      obtain ⟨hi,ho⟩ := mem_lateIndices.mp z.property
      obtain ⟨hi',ho'⟩ := mem_lateIndices.mp hz
      exact (hB z hi ho hi' ho' hE hE' hμ hD hu (T.lift _ _ _) t
        (T.conserving_series _ _ _ N t).1).mono le_rfl
          (late_wave_price_mono hμ hD (hC z) le_rfl (Finset.le_sup (Finset.mem_univ z)))
    rw [zero_apply]
    exact LateWaveApprox.zero (by positivity [hC z,hμ.1]) (by positivity [hC z,hμ.1])
  have hs := LateWaveApprox.sum Finset.univ hv
  rw [← Finset.sum_mul,← Finset.sum_mul,← Finset.sum_div,← Finset.sum_mul] at hs
  rw [sum_apply]
  exact hs

end QG.Scalar.Scattering
