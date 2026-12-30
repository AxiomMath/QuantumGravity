import QG.Scalar.Scattering.LateTime.Waves.LateWaveTrim
import QG.Scalar.Scattering.LateTime.Groups.LateTableSmall

/-! A simultaneous mass cutoff on every pair suffices at each step.
The norm error and the first-jet price then use just one parameter. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass ActiveBands

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData} {ϑ : Cutoff}
    {d : Data} {L : ℕ} {B R : ℝ}

namespace LateTable
variable {T : LateTable p A ϑ d L B R} {N b : ℕ} {C D E : ℝ}

theorem ApproxJets.move {u v : x.H.E} {ε ε' K K' : ℝ}
    (h : T.ApproxJets N v ε K) (he : ‖u-v‖ + ε ≤ ε') (hk : K ≤ K') :
    T.ApproxJets N u ε' K' := by
  intro z hz
  obtain ⟨w,D,F,hv,hj,hs,hp⟩ := h z hz
  exact ⟨w,D,F,(norm_sub_le_norm_sub_add_norm_sub _ v _).trans
    ((add_le_add le_rfl hv).trans he),hj,hs,hp.trans hk⟩

/-- Local inputs for the comparison. The first assertion is on the actual
angular columns. The second only asks for a smooth approximation to the
conserving image, so cones can be removed after the mass floor μ is fixed. -/
def TrimmedStep (T : LateTable p A ϑ d L B R) (b : ℕ) (C : ℝ) : Prop :=
  ∀ {E μ D : ℝ}, 0 < E → E < B → μ ∈ Ioc (0 : ℝ) 1 → 0 ≤ D →
    ∀ {u : x.H.E}, LateWave x L E μ D u → ∀ (N : ℕ) (t : ℝ),
      T.ApproxJets N u 0 (C*D/μ^b) ∧
      ∃ v, ‖(∑ z, T.conserving N t z) u - v‖ ≤ C*D*μ^3 ∧
        LateWave x L E 0 (C*D/μ^b) v

/-- One step with no mass restriction on the input. -/
def WaveStep (T : LateTable p A ϑ d L B R) (b : ℕ) (C : ℝ) : Prop :=
  ∀ {E ε D : ℝ}, 0 < E → E < B → ε ∈ Ioc (0 : ℝ) 1 → 0 ≤ D →
    ∀ {u : x.H.E}, LateWave x L E 0 D u → ∀ (N : ℕ) (t : ℝ),
      T.ApproxJets N u (C*D*ε) (C*D/ε^b) ∧
      ∃ v, ‖(∑ z, T.conserving N t z) u - v‖ ≤ C*D*ε ∧
        LateWave x L E 0 (C*D/ε^b) v

theorem wave_step (x : Realized c) (L : ℕ) (b : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ K ≥ (0 : ℝ), ∀ {p : Packets x} {A : CollisionData} {ϑ : Cutoff} {d : Data}
      {B R : ℝ} {T : LateTable p A ϑ d L B R},
      T.Small → T.TrimmedStep b C → T.WaveStep (8+4*b) K := by
  obtain ⟨J,hJ,htrim⟩ := late_wave_trim x L
  let K := J+C*J
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨K,hK,?_⟩
  intro p A ϑ d B R T hs hstep E ε D hE hB hε hD u hu N t
  obtain ⟨w,hw,hj⟩ := htrim hD hε hu
  have he := hε.1
  have hμ : ε^4 ∈ Ioc (0 : ℝ) 1 := ⟨by positivity,pow_le_one₀ he.le hε.2⟩
  obtain ⟨hjet,v,hv,hv'⟩ := hstep hE hB hμ (by positivity) hj N t
  have hprice : C*(J*D/ε^8)/(ε^4)^b ≤ K*D/ε^(8+4*b) := by
    rw [← pow_mul,pow_add,← mul_div_assoc,← div_mul_eq_div_div,← mul_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hJ) hD) (by positivity)
  refine ⟨hjet.move ?_ hprice,v,?_,hv'.mono le_rfl le_rfl hprice⟩
  · rw [add_zero]
    exact hw.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hD) he.le)
  let Y := ∑ z, T.conserving N t z
  have hy : ‖Y u - Y w‖ ≤ J*D*ε := by
    rw [← map_sub]
    exact (Y.le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (hs N t).2.2.2).trans hw)
  have herror : C*(J*D/ε^8)*(ε^4)^3 ≤ C*J*D*ε := by
    calc
      _ = C*J*D*ε^4 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by simpa using pow_le_pow_of_le_one he.le hε.2 (show 1 ≤ 4 by decide))
        (by positivity)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (Y w) _).trans
    ((add_le_add hy (hv.trans herror)).trans_eq (by unfold K; ring))

end LateTable

/-- A single polynomial price for one separated step at a fixed occupation
ceiling. Neither the exterior supports nor the dates enter its choice. -/
def LateWaveSteps (p : Packets x) (A : CollisionData) (ϑ : Cutoff) (d : Data) (L : ℕ) : Prop :=
  ∃ b : ℕ, ∃ C ≥ (0 : ℝ), ∀ᶠ B in 𝓝[>] (0 : ℝ), ∀ R : ℝ, R * B ≤ 1 →
    ∀ T : LateTable p A ϑ d L B R, T.TrimmedStep b C

end QG.Scalar.Scattering
