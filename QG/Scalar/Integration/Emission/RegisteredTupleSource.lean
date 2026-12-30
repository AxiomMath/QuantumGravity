import QG.Scalar.Integration.Emission.RegisteredAdmittedBand
import QG.Scalar.Integration.Emission.RegisteredAllowed

/-! Occupation and recoil of the admitted physical tuples before registration. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw
open Canonical.PolygonView Canonical.EmissionSpace
open Canonical.BodyPlacement (Supported)
open Scattering (wave_extensionality)
open private occupied_orderedCover from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonReconstruction
open private all_permutations from QG.Scalar.Integration.Emission.RegisteredAllowed

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {C : ℝ} {N : ℕ} {G : ℕ → ℕ → Set x.H.E}

/-- Every generator has the sixteen inserted tensor legs, including a
non-scalar leg with frequency strictly above one. -/
theorem PhysicalTuples.generator_support (t : PhysicalTuples x C N G)
    (d j : ℕ) (u : x.H.E) (hu : u ∈ G d j) :
    Supported x u (fun n k σ => 16 ≤ n ∧ ∃ a, σ a ≠ sc ∧ 1 < frequency c (k a)) := by
  obtain ⟨_, s, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, placed⟩ := t d j u hu
  intro n
  filter_upwards [placed.1 n] with k hk σ hσ
  obtain ⟨tt, scalar, row, _, htt, _, hparts⟩ := hk σ hσ
  let a := tt 0
  have ha : a ∈ clockParticles c (r s.1) k σ := by
    change a ∈ {l | l ∈ clockParticles c (r s.1) k σ}
    rw [hparts]
    exact Or.inl ⟨0, rfl⟩
  have hspin : σ a ≠ sc := (htt 0).1
  have hn : 16 ≤ n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective tt tt.injective
  have hr : 1 ≤ r s.1 := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hpow : 1 ≤ (r s.1)^(4/5 : ℝ) := Real.one_le_rpow hr (by norm_num)
  rcases (Finset.mem_filter.mp ha).2 with hwide | hscalar
  · exact ⟨hn, a, hspin, hpow.trans_lt hwide.2⟩
  · exact (hspin hscalar.1).elim

private theorem placed_recoil {b : Radius} {s : IdleLaw.Setting} {μ : Measure Mat3}
    {shape : Shape41 → Order} {A : Chart s μ shape} {price : Body.Calibration b}
    {initial : ℕ} {e τ K : ℝ} {F : Mat3 × Space3 → x.H.E}
    {f : ℝ → Shape41 → ℂ} {u : x.H.E}
    (residual : Residual x price s μ initial e τ K F) (placed : Placed x A f F u) :
    QG.Scalar.Binding.RowMomentum.cut x (Metric.closedBall 0 (r s.1 / 50)) u = u := by
  apply wave_extensionality x.F
  intro m
  have hs : ∀ᵐ k : Shell m ∂volume, ∀ (π : Equiv.Perm (Fin m)) σ,
      x.F.wave m u (k ∘ π) (σ ∘ π) = x.F.wave m u k σ :=
    ae_all_iff.mpr fun π => (x.F.valid m u).2.1 π
  filter_upwards [placed.1 m, all_permutations residual placed m, hs,
    QG.Scalar.Binding.RowMomentum.cut_wave x (S := Metric.closedBall 0 (r s.1 / 50))
      Metric.isClosed_closedBall.measurableSet m u] with k hk orders symmetry hCut
  rw [hCut]
  split_ifs with hBall
  · rfl
  · funext σ
    symm
    apply not_ne_iff.mp
    intro hσ
    apply hBall
    rw [Metric.mem_closedBall, dist_zero_right]
    obtain ⟨odd, n, hN, π, hm, j, t, hSpins⟩ := occupied_orderedCover A (hk σ hσ)
    subst m
    change σ ∘ π = insertSpins odd t j at hSpins
    have hNonzero : x.F.wave _ u (k ∘ π) (σ ∘ π) ≠ 0 := by
      rw [symmetry π σ]
      exact hσ
    rw [hSpins] at hNonzero
    have hMomentum : Body.momentum c (k ∘ π) = Body.momentum c k :=
      congrArg (c.length • ·) (Equiv.sum_comp π k)
    rw [← hMomentum]
    calc
      _ ≤ 0.02 * r s.1 := (orders odd n rfl π hm j t hNonzero).1
      _ = r s.1 / 50 := by ring

/-- The full closed dyad span lies in the binding source and in the
physical recoil cut of that dyad. -/
theorem PhysicalTuples.span_source (t : PhysicalTuples x C N G)
    (d j : ℕ) {v : x.H.E} (hv : v ∈ closure (Submodule.span ℂ (G d j) : Set x.H.E)) :
    v ∈ QG.Scalar.Binding.BindingFixedSource.source x ∧
      QG.Scalar.Binding.RowMomentum.cut x (Metric.closedBall 0 (r j / 50)) v = v := by
  constructor
  · apply closure_minimal _ (x.F.number.P (Iio (3 : ℝ))).isClosed_ker hv
    apply Submodule.span_le.mpr
    intro u hu
    apply (QG.Scalar.Binding.BindingFixedSource.mem_source_iff x u).mpr
    intro n hn
    filter_upwards [t.generator_support d j u hu n] with k hk
    funext σ
    exact not_ne_iff.mp fun hσ => by
      have hCount := (hk σ hσ).1
      omega
  · let Q := QG.Scalar.Binding.RowMomentum.cut x (Metric.closedBall 0 (r j / 50))
    have hFix : v ∈ (Q - 1).ker := by
      apply closure_minimal _ (Q - 1).isClosed_ker hv
      apply Submodule.span_le.mpr
      intro u hu
      change Q u - u = 0
      obtain ⟨_, s, _, _, _, _, _, _, _, _, _, hs, _, _, _, _, residual, placed⟩ := t d j u hu
      have h := placed_recoil residual placed
      rw [hs] at h
      exact sub_eq_zero.mpr h
    change Q v - v = 0 at hFix
    exact sub_eq_zero.mp hFix

end QG.Scalar.Integration.RegisteredEmission
