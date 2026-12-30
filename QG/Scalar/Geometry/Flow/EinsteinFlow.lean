import QG.Scalar.Geometry.Flow.TameRemainders
import QG.Scalar.Geometry.Flow.SmoothLimit
import QG.Scalar.Geometry.Flow.ChooseFlow
import QG.Scalar.Geometry.Flow.FlowSelection
import QG.Scalar.Geometry.Flow.SolvedSmooth

/-! The untruncated canonical Hamiltonian flow for the stationary Einstein
action. One flow works for every admissible size parameter. The size and
time margins below allow a strictly larger open domain for variations. -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace QG.Scalar.Geometry
open ScalarModel Canonical Canonical.BH.RegularFlow Dirichlet QG.Geometry

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2000000

variable {c : Constants}

/-- The Sobolev flow, with the stationary branch and the estimates on the
same radius. The enlarged interval is included in the construction. -/
structure EinsteinFlow (c : Constants) extends HamiltonianBranch c where
  size : ℝ
  time : ℝ
  growth : ℝ
  sizes : 0 < size ∧ 0 < time ∧ bound ≤ growth ∧ growth * size < radius
  flow : Amp → ℝ → Amp
  solved : ∀ y, SmoothEnergy y → ∀ δ : ℝ, xNorm 6 y ≤ δ → δ ∈ Ioc 0 (2 * size) →
    solves radius gradient.grad y (flow y) (4 * time / δ) ∧
    ∀ t, |t| ≤ 4 * time / δ → xNorm 6 (flow y t) ≤ growth * δ
  uniform : ∀ δ : ℝ, δ ∈ Ioc 0 (2 * size) → ∀ L : ℕ → ℝ, ∃ M : ℕ → ℝ,
    ∀ y, SmoothEnergy y → xNorm 6 y ≤ δ → (∀ m, xNorm m y ≤ L m) →
      ∀ t, |t| ≤ 4 * time / δ → ∀ m, xNorm m (flow y t) ≤ M m

theorem xNorm_eq_of_ae {y z : Amp} (m : ℕ) (he : y =ᵐ[volume] z) :
    xNorm m y = xNorm m z := by
  have hw : xWeight m y =ᵐ[volume] xWeight m z := by
    filter_upwards [he] with k hk
    simp only [xWeight, weightedAmp, hk]
  unfold xNorm normAmp
  rw [Boson.realFrame_pair_congr hw hw]

/-- The frequency cutoffs can be removed on a common macroscopic time
interval. No compactness or derivative-bound assumptions on a sequence
of trajectories are required. -/
theorem einstein_flow_exists (c : Constants) : Nonempty (EinsteinFlow c) := by
  let H := solveHamiltonian c
  obtain ⟨r, hr, _, htame⟩ := H.gradient.tame_remainders
  obtain ⟨ρ, hρ, _, hsol⟩ := H.gradient.smooth_limit hr htame
  let S := strongBranchOf H.gradient (lt_min H.positive hρ)
  have hcap : S.radius ≤ min H.radius ρ := min_le_right _ _
  have hH : S.radius ≤ H.radius := hcap.trans (min_le_left ..)
  have hρ' : S.radius ≤ ρ := hcap.trans (min_le_right ..)
  obtain ⟨C, hC, hstable⟩ := H.stable
  let A : HamiltonianBranch c := {
    toStrongBranch := S
    stable := ⟨C, hC, by
      intro s T M y z u v hs
      exact hstable (hs.trans hH)⟩ }
  obtain ⟨δ₀, hδ₀, τ, hτ, K, hK, _, hex⟩ := hsol S.positive hρ'
  have hex₁ : ∀ y, SmoothEnergy y → ∀ δ : ℝ, xNorm 6 y ≤ δ → δ ∈ Ioc 0 δ₀ →
      ∃ f, solves A.radius A.gradient.grad y f (τ / δ) ∧
        ∀ t, |t| ≤ τ / δ → xNorm 6 (f t) ≤ K * δ := by
    intro y hy δ hd hδ
    obtain ⟨_, h⟩ := hex δ hδ (fun m => xNorm m y)
    obtain ⟨f, hf, hb⟩ := h y hy hd (fun _ => le_rfl)
    exact ⟨f, hf, fun t ht => (hb t ht).1⟩
  obtain ⟨flow, hflow⟩ := A.choose_flow hτ hK hex₁
  let D := max A.bound K
  have hD : 0 < D := zero_lt_one.trans_le (hK.trans (le_max_right ..))
  let size := min (δ₀ / 2) (A.radius / D / 2)
  have hs : 0 < size := lt_min (half_pos hδ₀) (half_pos (div_pos A.positive hD))
  have hs₀ : 2 * size ≤ δ₀ := by linarith [show size ≤ δ₀ / 2 from min_le_left _ _]
  have hsize : D * size < A.radius := by
    rw [mul_comm, ← lt_div_iff₀ hD]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self (div_pos A.positive hD))
  refine ⟨⟨A, size, τ / 4, D, ⟨hs, div_pos hτ (by norm_num), le_max_left .., hsize⟩,
    flow, ?_, ?_⟩⟩
  · intro y hy δ hd hδ
    rw [show 4 * (τ / 4) = τ by ring]
    obtain ⟨hf, hb⟩ := hflow y hy δ hd ⟨hδ.1, hδ.2.trans hs₀⟩
    exact ⟨hf, fun t ht => (hb t ht).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.1.le)⟩
  · intro δ hδ L
    have hδ' : δ ∈ Ioc 0 δ₀ := ⟨hδ.1, hδ.2.trans hs₀⟩
    obtain ⟨M, hM⟩ := hex δ hδ' L
    refine ⟨M, fun y hy hd hL t ht m => ?_⟩
    rw [show 4 * (τ / 4) = τ by ring] at ht
    obtain ⟨f, hf, hb⟩ := hM y hy hd hL
    rw [xNorm_eq_of_ae m (A.unique le_rfl (hflow y hy δ hd hδ').1 hf ht)]
    exact (hb t ht).2 m

def solveEinsteinFlow (c : Constants) : EinsteinFlow c :=
  Classical.choice (einstein_flow_exists c)

namespace EinsteinFlow
variable (F : EinsteinFlow c) {y : Amp} {δ : ℝ}

theorem public_size (hδ : δ ∈ Ioc 0 F.size) : δ ∈ Ioc 0 (2 * F.size) :=
  ⟨hδ.1, hδ.2.trans (by linarith [F.sizes.1])⟩

theorem public_time (hδ : 0 < δ) : F.time / δ < 4 * F.time / δ :=
  div_lt_div_of_pos_right (by linarith [F.sizes.2.1]) hδ

/-- All Hamiltonian conclusions of the evolution clause, on the exact
closed interval specified there. -/
theorem dynamics (hy : SmoothEnergy y) (hd : xNorm 6 y ≤ δ) (hδ : δ ∈ Ioc 0 F.size) :
    solves F.radius F.gradient.grad y (F.flow y) (F.time / δ) ∧
    (∀ f, solves F.radius F.gradient.grad y f (F.time / δ) →
      ∀ t, |t| ≤ F.time / δ → f t =ᵐ[volume] F.flow y t) ∧
    ∀ t, |t| ≤ F.time / δ →
      xNorm 6 (F.flow y t) ≤ F.growth * δ ∧ F.base.E (F.flow y t) = F.base.E y ∧
        flux (F.flow y t) = flux y := by
  obtain ⟨h, hb⟩ := F.solved y hy δ hd (F.public_size hδ)
  have ht := (F.public_time hδ.1).le
  have hf : solves F.radius F.gradient.grad y (F.flow y) (F.time / δ) :=
    ⟨h.1, fun t hmem => h.2 t (Icc_subset_Icc (neg_le_neg ht) ht hmem)⟩
  exact ⟨hf, fun _ hg _ hu => F.unique le_rfl hg hf hu,
    fun t hu => ⟨hb t (hu.trans ht), F.conserved le_rfl hf hu⟩⟩

theorem smooth_time (hy : SmoothEnergy y) (hd : xNorm 6 y ≤ δ) (hδ : δ ∈ Ioc 0 F.size) (m : ℕ) :
    ContDiffOn ℝ ∞ (coordinates m ∘ F.flow y) (Ioo (-(4 * F.time / δ)) (4 * F.time / δ)) :=
  F.gradient.solves_smooth F.subset (F.solved y hy δ hd (F.public_size hδ)).1 m

theorem restart {z : Amp} {ε a b : ℝ} (hy : SmoothEnergy y) (hd : xNorm 6 y ≤ δ)
    (hδ : δ ∈ Ioc 0 F.size) (hz : SmoothEnergy z) (he : xNorm 6 z ≤ ε)
    (hε : ε ∈ Ioc 0 F.size) (ha : |a| ≤ F.time / δ) (hmatch : F.flow y a =ᵐ[volume] z)
    (hab : |a+b| ≤ F.time / δ) (hb : |b| ≤ F.time / ε) :
    F.flow y (a+b) =ᵐ[volume] F.flow z b := by
  have hv := (F.dynamics hz he hε).1
  exact F.solves_autonomy (F.dynamics hy hd hδ).1 hv ha (hmatch.trans hv.1.symm) hab hb

/-- Assemble the certified evolution once the smooth tangent buffer and
the spacetime field equation are available for this same flow. -/
def toEvolution (buffer : TangentBuffer.Flow c F.radius F.size F.time F.gradient.grad F.base.lift F.flow)
    (equation : ∀ y δ, SmoothEnergy y → xNorm 6 y ≤ δ → δ ∈ Ioc 0 F.size →
      ∀ t, |t| ≤ F.time / δ → ∀ r,
        fieldEq c (metricPath c F.base.lift (F.flow y)) (scalarPath (F.flow y)) (t,r) = 0) :
    Canonical.Evolution (einsteinChart c) :=
  F.evolution F.sizes buffer fun y δ hy hd hδ t ht =>
    ⟨((F.dynamics hy hd hδ).2.2 t ht).1, equation y δ hy hd hδ t ht⟩

end EinsteinFlow
end QG.Scalar.Geometry
