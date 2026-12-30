import QG.Scalar.Fields.Newton.Profiles.NewtonProfileHidden
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitWindow

/-! One singleton row supplies all energy clips, hidden actions and contact tests. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Canonical.RadialDelay
open QG.Scalar.Laboratory
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Scheduled ramp profile profile_spec profile_edges)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries (ActsOnHidden)
open private hidden_projection from QG.Scalar.Fields.Newton.Profiles.NewtonHiddenProjected
open private row_core from QG.Scalar.Fields.Newton.Profiles.NewtonHiddenSeries
open private radialDyad_pos from QG.Scalar.Integration.Operations.DyadicClockMesh
open private spectrum_Iic_tendsto from QG.Scalar.Scattering.Collision.Generators.CoreDense

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000

private theorem broad_shell_energy_ext (c : Constants) {A B : Op completedHilbert}
    (h : ∀ d : ℕ, let P : Op completedHilbert := (base c).F.energy.P (Iic (d : ℝ))
      P * A * P = P * B * P) : A = B := by
  let P (d : ℕ) : Op completedHilbert := (base c).F.energy.P (Iic (d : ℝ))
  have hP (d : ℕ) : (P d).adjoint = P d := (base c).F.energy.symm _ measurableSet_Iic
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  have hLimit (T : Op completedHilbert) :
      Tendsto (fun d => ⟪u, (P d * T * P d) v⟫_ℂ) atTop (𝓝 ⟪u, T v⟫_ℂ) := by
    have hu := spectrum_Iic_tendsto (base c).F.energy u
    have hv := (T.continuous.tendsto v).comp (spectrum_Iic_tendsto (base c).F.energy v)
    refine (hu.inner (𝕜 := ℂ) hv).congr fun d => ?_
    change ⟪P d u, T (P d v)⟫_ℂ = ⟪u, P d (T (P d v))⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_left (P d), hP d]
  exact tendsto_nhds_unique (hLimit A) ((hLimit B).congr fun d => by rw [h d])

/-- The uncompressed row for one shell is coherent across finite counts.
Its hidden action and its contact tests are valid for the same row at
every radial band satisfying the corresponding annulus condition. -/
theorem broad_shell_row {N : ℕ} (c : Constants) (cube : WickVertexCubeFamily N) :
    ∀ᶠ j₀ : ℕ in atTop, ∀ {W : Windows} {w : SplittingWindows N c},
      Scheduled W j₀ w → 25 ≤ w.d →
      ∀ {U}, NewtonColourWindows cube (ramp c) (profile c) w U →
      ∀ i : ℕ, ∃ K : ℕ → Op completedHilbert,
        NewtonColourAt w U (fun _ => 1) (· = i) K ∧
        (∀ D ≥ (0 : ℝ), ∀ n : ℕ,
          let P : Op completedHilbert := (base c).F.energy.P (Iic D)
          P * K n * P = w.datedShell completedSectors (U D) i * newtonHitQ n) ∧
        (∀ n m (v : completedHilbert.E), finiteCount (base c) n v →
          finiteCount (base c) m v → K n v = K m v) ∧
        (∀ (V : Set Space3) (hV : MeasurableSet V),
          (∀ p q : Space3, ‖p‖ = ‖q‖ → (p ∈ V ↔ q ∈ V)) →
          wickVertexDyadic_annulus (r (w.d + i)) (wickVertexDyadicStageLength (w.J i)) ⊆ V →
          ∀ n, ActsOnHidden c hV n (K n)) ∧
        (∀ V : Set Space3, (∀ p q : Space3, ‖p‖ = ‖q‖ → (p ∈ V ↔ q ∈ V)) →
          let ann := wickVertexDyadic_annulus (r (w.d + i)) (wickVertexDyadicStageLength (w.J i))
          (ann ⊆ V ∨ Disjoint ann V) → ∀ n,
            NewtonHitContact V n (newtonHitSpace V n)
              (newtonHitQ (n+1) * K (n+1) * newtonHitQ (n+1))) := by
  filter_upwards [newton_profile_hidden c cube] with j₀ hRows
  intro W w hW hd U hU i
  obtain ⟨K, hK, hClip, _⟩ := hRows hW hd hU i
  let P (D : ℝ) : Op completedHilbert := (base c).F.energy.P (Iic D)
  let S (D : ℝ) := w.datedShell completedSectors (U D) i
  have hCut (D : ℝ) (hD : 0 ≤ D) (n : ℕ) :
      P D * K n * P D = S D * newtonHitQ n := hClip D hD n
  let s := r (w.d + i)
  let ℓ := wickVertexDyadicStageLength (w.J i)
  have hs : 0 < s := radialDyad_pos _
  have hℓ : 1 ≤ ℓ :=
    (wickVertexDyadic_stagePrice (one_le_pow₀ (by norm_num)) (w.stage i).1 (w.stage i).2).1
  refine ⟨K, hK, hCut, ?_, ?_, ?_⟩
  · intro n m v hn hm
    apply tendsto_nhds_unique (hK.strong n v)
    refine (hK.strong m v).congr fun d => ?_
    change (P d * K m * P d) v = (P d * K n * P d) v
    rw [hCut _ (Nat.cast_nonneg d), hCut _ (Nat.cast_nonneg d)]
    change S d (newtonHitQ m v) = S d (newtonHitQ n v)
    exact congrArg (S d) ((show newtonHitQ m v = v from hm).trans
      (show newtonHitQ n v = v from hn).symm)
  · intro V hV hRadial hAnn n
    have hIso (A : Space3 ≃ₗᵢ[ℝ] Space3) (p : Space3) : A p ∈ V ↔ p ∈ V :=
      hRadial (A p) p (A.norm_map p)
    have hShell (D : ℝ) (hD : 0 ≤ D) : NewtonHiddenPair c hV D (S D) := by
      have hPair : NewtonHiddenPair c hV D (U D i) :=
        newton_hidden_window cube c (ramp c) (profile c) hs hℓ (w.I i) (w.meets i)
          (w.cap i) (w.F i) D (U D i) (hU D hD i) hV hAnn
      intro u v y z hu hv hy hz
      exact hidden_projection hPair hIso (w.C₁ / s) (w.C₂ / s^2) hu hv hy hz
    have hKept (j : ℕ) (hj : j = i) (D : ℝ) (hD : 0 ≤ D) :
        NewtonHiddenPair c hV D (w.datedShell completedSectors (U D) j) := by
      subst j
      exact hShell D hD
    exact NewtonHiddenExact.acts (NewtonHiddenCore.exact_count (row_core hK hKept n))
  · intro V hRadial ann hRegion n
    let Q := newtonHitQ (n+1)
    obtain ⟨X, hX, hContact⟩ := newton_hit_window cube c (ramp c) (profile_spec c).1
      (profile_edges c).1 (profile_edges c).2 hs hℓ (w.I i) (w.meets i) n
      (w.cap i) (w.F i) (w.bounded i) (w.C₁ / s) (w.C₂ / s^2)
    have hEq : X = Q * K (n+1) * Q := by
      apply broad_shell_energy_ext c
      intro d
      have hD : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      have hX' : P d * X * P d = Q * S d * Q := hX d (U d i) (hU d hD i)
      have hQ : Q * Q = Q := (newtonHitQ_mul (le_refl (n+1))).1
      have hComm : P d * Q = Q * P d :=
        (newton_hit_count_energy_commute (n+1) c.hbar measurableSet_Iic).eq.symm
      change P d * X * P d = P d * (Q * K (n+1) * Q) * P d
      calc
        _ = Q * S d * Q := hX'
        _ = Q * (S d * Q) * Q := by simp only [mul_assoc, hQ]
        _ = Q * (P d * K (n+1) * P d) * Q := by rw [hCut d hD (n+1)]
        _ = (Q * P d) * K (n+1) * (P d * Q) := by simp only [mul_assoc]
        _ = (P d * Q) * K (n+1) * (Q * P d) :=
          congrArg₂ (fun A B : Op completedHilbert => A * K (n+1) * B) hComm.symm hComm
        _ = _ := by simp only [mul_assoc]
    change NewtonHitContact V n (newtonHitSpace V n) (Q * K (n+1) * Q)
    rw [← hEq]
    rcases hRegion with hSub | hDisj
    · exact hContact V hRadial (newtonHitSpace V n) (Or.inl ⟨hSub, rfl⟩)
    · intro f hf hSupport
      exact (bot_le : (⊥ : Submodule ℂ (Op completedHilbert)) ≤ newtonHitSpace V n)
        (hContact V hRadial ⊥ (Or.inr ⟨hDisj, rfl⟩) hf hSupport)

end QG.Scalar.Dynamics.Radiation
