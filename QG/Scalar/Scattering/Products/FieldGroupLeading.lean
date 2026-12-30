import QG.Scalar.Scattering.Products.FieldProductLeading
import QG.Scalar.Scattering.Products.FieldGroupFlight
import QG.Scalar.Scattering.Products.FieldPhaseSplit
import QG.Scalar.Scattering.Products.OrderedComparison

/-! The all-singleton coefficient and the complete higher-occupation remainder
of a finite product of spatially modulated fields. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition
open private config_total from QG.Boson.Removal.Extension
open private orderedCount_wave_other from QG.Scalar.Scattering.Products.OrderedPower

variable {c : Constants} {x : Realized c} (p : Packets x) (S : Sectors x.H)
  (hF : x.F = S.fock c.hbar) {r n : ℕ} {v : Fin n → x.H.E}

def fieldGroup (S : Sectors x.H) (r : ℕ) (v : Fin n → x.H.E) (t : ℝ) : x.H.E :=
  fieldProduct S r (fun i => fieldFlight x t (v i)) Finset.univ

include hF in
theorem fieldGroup_low (r : ℕ) (hv : ∀ i, v i ∈ orderedLow S r)
    (h₀ : ∀ i, orderedCount S 0 (v i) = 0) (t : ℝ) (k : ℕ) (hk : k < n) :
    orderedCount S k (fieldGroup (x := x) S r v t) = 0 := by
  have hl (i) := fieldFlight_low S hF t (hv i)
  have hz (i) : ⟪S.vac,fieldFlight x t (v i)⟫_ℂ = 0 := by
    rw [← field_vacuum_zero, fieldFlight_count S hF, h₀, map_zero]
  apply eqByTotal (config_total S)
  intro u
  rw [field_count_test, fieldGroup, fieldProduct_leading S r hl hz _ _ (by simpa using hk.le),
    Finset.card_univ, Fintype.card_fin, ite_eq_right hk.ne, inner_zero_right]

include hF in
theorem fieldGroup_leading (hv : ∀ i, v i ∈ orderedLow S r)
    (h₀ : ∀ i, orderedCount S 0 (v i) = 0)
    {g : Fin n → Amp} (hg : ∀ i, Amplitude (g i))
    (h₁ : ∀ i, orderedCount S 1 (v i) = p.single (g i)) (t : ℝ) :
    orderedCount S n (fieldGroup (x := x) S r v t) =
      Real.sqrt (n.factorial : ℝ) • x.F.free t (p.inject n (invariant c (productLabel g))) := by
  have hl (i) := fieldFlight_low S hF t (hv i)
  have hz (i) : ⟪S.vac,fieldFlight x t (v i)⟫_ℂ = 0 := by
    rw [← field_vacuum_zero, fieldFlight_count S hF, h₀, map_zero]
  apply ordered_free_identify p S hF hg
  intro u
  rw [field_count_test, fieldGroup, fieldProduct_leading S r hl hz _ _ (by simp),
    Finset.card_univ, Fintype.card_fin, ite_eq_left rfl]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← field_count_test, fieldFlight_count S hF, h₁, fieldFlight_single S hF p t (hg i),
    ← field_count_test]
  have he := (single_range p _).mpr ⟨_, freeFlight_valid t (hg i), rfl⟩
  rw [hF] at he
  have hfix : orderedCount S 1 (p.single (freeFlight t (g i))) = p.single (freeFlight t (g i)) := by
    simpa only [orderedCount, Nat.cast_one, Sectors.fock] using he
  rw [hfix]

/-- Positive groups with at least one extra leg, before undoing
the free phase. The same group count is used at every occupation. -/
def FieldExcess (x : Realized c) (n : ℕ) (u : ℝ → x.H.E) : Prop :=
  ∃ N, (∀ t, finiteCount x N (u t)) ∧
    (∀ k ≤ n, ∀ t, x.F.wave k (u t) =ᵐ[volume] 0) ∧
    ∀ k, n < k → FieldPhase c n (fun t => x.F.wave k (u t))

theorem FieldExcess.split {u : ℝ → x.H.E} (h : FieldExcess x n u) :
    SplitOutput x (fun t => x.F.free (-t) (u t)) := by
  obtain ⟨_, hN, hl, hp⟩ := h
  exact fieldPhase_split x hN hl hp

include hF in
theorem fieldPhase_excess {N : ℕ} {u : ℝ → x.H.E}
    (hN : ∀ t, u t ∈ orderedLow S N)
    (hlo : ∀ k < n, ∀ t, orderedCount S k (u t) = 0)
    (h : ∀ k, n < k → FieldPhase c n (fun t => x.F.wave k (u t))) (a : ℝ) :
    FieldExcess x n (fun t => a • (u t - orderedCount S n (u t))) := by
  unfold FieldExcess
  dsimp only
  refine ⟨N, ?_, ?_, ?_⟩
  · intro t
    apply (field_count_iff S hF).mp
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    refine Submodule.smul_mem _ _ ((orderedLow S N).sub_mem (hN t) ?_)
    intro k hk
    rw [orderedCount_count]
    split
    · next he => subst n; exact hN t k hk
    · rfl
  · intro k hk t
    rw [← field_count_wave S hF, RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, map_sub,
      orderedCount_count]
    rcases hk.eq_or_lt with rfl | hkn
    · rw [ite_eq_left rfl, sub_self, smul_zero]
    · rw [ite_eq_right hkn.ne, hlo k hkn t, sub_zero, smul_zero]
  · intro k hk
    refine ((h k hk).smul (a : ℂ)).congr fun t => ?_
    rw [hF]
    change (a : ℂ) • S.wave k (u t) =ᵐ[volume] S.wave k (a • (u t - orderedCount S n (u t)))
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    refine EventuallyEq.trans ?_ (S.wave_smul k _ _).symm
    exact EventuallyEq.const_smul
      (by
        filter_upwards [fock_wave_sub (S.fock c.hbar) k (u t) (orderedCount S n (u t)),
          orderedCount_wave_other S hk.ne' (u t)] with q hq hzero
        change S.wave k _ q = S.wave k (u t) q - S.wave k (orderedCount S n (u t)) q at hq
        rw [hq, show S.wave k (orderedCount S n (u t)) q = 0 from hzero, sub_zero]) _

include hF in
theorem fieldPhase_above {N : ℕ} {u : ℝ → x.H.E}
    (hN : ∀ t, u t ∈ orderedLow S N)
    (hlo : ∀ k < n, ∀ t, orderedCount S k (u t) = 0)
    (h : ∀ k, n < k → FieldPhase c n (fun t => x.F.wave k (u t))) (a : ℝ) :
    SplitOutput x (fun t => x.F.free (-t) (a • (u t - orderedCount S n (u t)))) := by
  exact (fieldPhase_excess S hF hN hlo h a).split

end QG.Scalar.Scattering
