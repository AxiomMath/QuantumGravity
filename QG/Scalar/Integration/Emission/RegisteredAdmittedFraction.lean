import QG.Scalar.Integration.Emission.RegisteredHardLegProjection
import QG.Scalar.Integration.Emission.RegisteredInsertedLegs
import QG.Scalar.BlackHoles.Binding.MovingFibres.HardPlaced

/-! Read the largest-leg test at the actual occupied Fock vector.
The chart change of variables is essential because placement is
specified almost everywhere in ordered variables. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw
open Canonical Canonical.PolygonView Canonical.EmissionSpace
open QG.Scalar.Microscopic.PhysicalPolygonRead (IsOccupied orderedWave ordered_sampling chart_push_ae)
open QG.Scalar.Microscopic.PhysicalPolygonReconstruction (determines)
open QG.Scalar.Binding.OccupiedHard (HardFraction)
open private formSectors from QG.Scalar.Integration.Emission.HardPriceForm
open private apply_eq_zero_of_inner from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCompatibility

set_option autoImplicit false
set_option maxHeartbeats 700000

variable {c : Constants} {x : Realized c} {b : Radius} {ε : ℝ}
    {s : IdleLaw.Setting} {μ : Measure Mat3} {shape : Shape41 → Order} {A : Chart s μ shape}

private theorem placed_zero {v : x.H.E} (hocc : IsOccupied A v)
    (h : ∀ odd, ∀ᵐ a ∂rows μ odd, a ∈ A.domain odd →
      ∀ n, ∀ᵐ k : Shell n ∂volume, ∀ σ t,
        orderedWave odd n v (A.momenta a) k σ t ≠ 0 →
        insertMomenta c odd (A.momenta a) k ∉ legEvent c ε (16 + scalarCount odd + n)) :
    legProjection x ε v = 0 := by
  have hz (n : ℕ) : x.F.wave n (0 : x.H.E) =ᵐ[volume] 0 :=
    Fields.wave_zero (formSectors x) n
  have h₀ : IsOccupied A (0 : x.H.E) := by
    intro n
    filter_upwards [hz n] with k hk σ hn
    exact (hn (congrFun hk σ)).elim
  have h₁ : IsOccupied A (legProjection x ε v) := by
    intro n
    filter_upwards [hocc n, legProjection_wave x ε n v] with k hkv hk σ hn
    exact hkv σ (fun he => hn (by rw [hk]; split_ifs <;> simp [he]))
  apply determines A _ _ h₁ h₀
  intro odd
  let T := A.momenta '' A.domain odd
  have hs (n : ℕ) := Measure.ae_ae_of_ae_prod ((ordered_sampling c odd n T).ae
    ((legProjection_wave x ε (16 + scalarCount odd + n) v).and (hz (16 + scalarCount odd + n))))
  filter_upwards [chart_push_ae A (h odd), ae_restrict_mem (A.measurable odd).1,
    ae_all_iff.mpr hs] with q hq hm hS
  have hr : A.momenta (A.read odd q) = q := A.rightInverse odd hm
  rw [hr] at hq
  intro n
  filter_upwards [hq n, hS n] with k hk hw σ t
  unfold orderedWave
  rw [hw.1, hw.2]
  split_ifs with he
  · exact not_ne_iff.mp fun hne => hk σ t hne he
  · rfl

/-- One dyadic cutoff for *all* physical systems, both residual
branches, all copy depths and all shape/radial superpositions. -/
theorem eventually_placed_zero (p : Body.Calibration b) (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ {c : Constants} {x : Realized c} {s : IdleLaw.Setting}
      {μ : Measure Mat3} {shape : Shape41 → Order} {A : Chart s μ shape}
      {initial : ℕ} {e τ C : ℝ} {F : Mat3 × Space3 → x.H.E} {f : ℝ → Shape41 → ℂ} {v : x.H.E},
      s.1 = j → s.2.1 ∈ Icc (0.45 * r j) (2.1 * r j) → C ≤ r j ^ (1/10:ℝ) → τ ≤ 1/2048 →
      Residual x p s μ initial e τ C F → Placed x A f F v → legProjection x ε v = 0 := by
  filter_upwards [eventually_inserted_legs p hε] with j hj
  intro c x s μ shape A initial e τ C F f v hs hmass hC hτ hF hv
  apply placed_zero hv.1
  intro odd
  filter_upwards [QG.Scalar.Binding.HardLarge.placed_wave_support hF hv odd] with a ha hdom n
  filter_upwards [ha hdom n] with k hk σ t hne
  rintro ⟨i, hi⟩
  exact (hj hs hmass hdom hC hτ (hk σ t hne).2 i).not_ge hi

/-- An orthogonal projection supported on hard inverse-placed waves
therefore annihilates all the placed generators, on every copy. -/
theorem eventually_generators_apart (p : Body.Calibration b) (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ {c : Constants} {x : Realized c} {s : IdleLaw.Setting}
      {μ : Measure Mat3} {shape : Shape41 → Order} {A : Chart s μ shape}
      {initial : ℕ} {τ C : ℝ} {d : Mesh s} {y : Packed s} {M : Shapes A y}
      {IZ : Iso x.H x.H} (Z : Copies p initial τ C d M IZ),
      s.1 = j → s.2.1 ∈ Icc (0.45 * r j) (2.1 * r j) → C ≤ r j ^ (1/10:ℝ) → τ ≤ 1/2048 →
      ∀ {Q : Op x.H}, IsSelfAdjoint Q → (∀ w, HardFraction x ε (Q w)) →
      ∀ m v, v ∈ Z.generators m → Q v = 0 := by
  filter_upwards [eventually_placed_zero p hε] with j hj
  intro c x s μ shape A initial τ C d y M IZ Z hs hmass hC hτ Q hQ hHard m v hv
  obtain ⟨_, hF, _, _, _, hV⟩ := hv
  apply apply_eq_zero_of_inner hQ
  exact fun w => legProjection_apart (hj hs hmass hC hτ hF hV) (hHard w)

end QG.Scalar.Integration.RegisteredEmission
