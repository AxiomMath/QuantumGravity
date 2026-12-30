import QG.Scalar.Fields.Probes.Moments.ResponseWeakPlacement
import QG.Scalar.Fields.Returns.Sharp.SharpVacancyChains
import QG.Canonical.BlackHoles.BodyPlacement

/-! The dimensionless support condition at the five placement maps in `sp:II:ends`. R is
fixed before choosing the opening floor. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace
namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH Canonical.BindingRanges Boson Fields

set_option autoImplicit false
set_option maxHeartbeats 500000

variable {c : Constants} {x : Realized c} {R : ℝ} {u v : x.H.E}

def SquareCap (x : Realized c) (R : ℝ) (v : x.H.E) : Prop :=
  Canonical.BodyPlacement.Supported x v (fun _ k _ => ∑ i, frequency c (k i) ^ 2 < R ^ 2)

namespace SquareCap

theorem spectral (S : Sectors x.H) (hF : x.F = S.fock c.hbar) {J : ℝ} (hJ : 0 ≤ J)
    (v : x.H.E) :
    SquareCap x (Real.sqrt (J/2))
      ((responseSquareObservable.spectral S).P (Iio ((J/2)/c.length^2)) v) := by
  have hl : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  intro n
  filter_upwards [responseSquareObservable.spectral_event S _ measurableSet_Iio n v] with k hk σ hn
  have h : responseSquareObservable.value n k < (J/2)/c.length^2 := by
    by_contra h
    rw [hF] at hn
    change S.wave n _ k σ ≠ 0 at hn
    rw [hk, mem_Iio, ite_eq_right h] at hn
    exact hn rfl
  simp only [frequency, mul_pow, ← Finset.mul_sum, Real.sq_sqrt (div_nonneg hJ (by norm_num : (0:ℝ) ≤ 2))]
  exact (mul_comm _ _).trans_lt ((lt_div_iff₀ (sq_pos_of_pos hl)).mp h)

theorem inner (hv : SquareCap x R v)
    (hu : Canonical.BodyPlacement.Supported x u (fun _ k _ => R ^ 2 ≤ ∑ i, frequency c (k i) ^ 2)) :
    ⟪u,v⟫_ℂ = 0 := by
  apply inner_eq_zero_of_wave_disjoint
  intro n
  filter_upwards [hu n, hv n] with k hk h σ hσ
  exact not_ne_iff.mp fun h' => (h σ h').not_ge (hk σ hσ)

theorem inner_leg (hv : SquareCap x R v) (hR : 0 ≤ R)
    (hu : Canonical.BodyPlacement.Supported x u (fun _ k _ => ∃ i, R ≤ frequency c (k i))) :
    ⟪u,v⟫_ℂ = 0 := by
  apply hv.inner
  intro n
  filter_upwards [hu n] with k hk σ hσ
  obtain ⟨i, hi⟩ := hk σ hσ
  exact (pow_le_pow_left₀ hR hi 2).trans
    (Finset.single_le_sum (f := fun i => frequency c (k i) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

theorem vacancy (hv : SquareCap x R v) (hR : 0 ≤ R)
    {U : Set ℝ} (hU : ∀ e ∈ U, 10 * R ≤ e) {V : Vacancy x U} (hu : V.reads u) :
    ⟪u,v⟫_ℂ = 0 := by
  apply hv.inner_leg hR
  have hp {n : ℕ} [NeZero n] {P : Patch n} (h : P.wave x U u) :
      ∀ᵐ k ∂volume, ∀ σ, x.F.wave n u k σ ≠ 0 → ∃ i, R ≤ frequency c (k i) := by
    filter_upwards [h] with k hk σ hσ
    let i : Fin n := 0
    have hE := hU _ (hk σ hσ).1
    have hf := ((hk σ hσ).2.2.2 i).2.1
    have he : 0 < Body.energy c k := by
      by_contra! hneg
      have hz : Body.energy c k = 0 := by linarith
      rw [hz, div_zero] at hf
      norm_num at hf
    exact ⟨i, by linarith [(lt_div_iff₀ he).mp hf]⟩
  intro n
  by_cases h5 : n = 5
  · subst n
    exact hp hu.2.1
  by_cases h6 : n = 6
  · subst n
    exact hp hu.2.2
  filter_upwards [hu.1 n h5 h6] with k hk σ hn
  exact (hn (congrFun hk σ)).elim

end SquareCap
end QG.Scalar.Integration
