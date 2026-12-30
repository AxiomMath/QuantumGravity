import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateSourceMatrix
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateHaarMenu
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateHaarBudget
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateSchedule

/-! A common choice for the local effects, exact recoil moments and
kinetic mesh. The trace is always taken on the full marked source
before selecting any of the smaller codes. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.BH QG.Canonical.MovingProduct
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.PrivateModeSelection

open QG.Canonical.BindingRanges (scale)
open PrivateSourceMatrix (axis matrix)
open PrivatePhysicalRange (Source)
open PrivatePhysicalCode (Family limit)
open PrivateStage (cost)
open MovingFillingFamilies (RowCell)
open PrivateTaylor (ball)
open PrivateSchedule (Schedule)

variable {H : Hilbert}

/-- Normalized trace on the original finite rank projection. -/
def mean (S : Submodule ℂ H.E) [FiniteDimensional ℂ S] (T : Op H) : ℝ :=
  (LinearMap.trace ℂ S (S.orthogonalProjectionOnto ∘L T ∘L S.subtypeL).toLinearMap).re /
    (Module.finrank ℂ S : ℝ)

def Tests (A : Finset (Op H)) (bound : ℝ) : Prop :=
  Real.log A.card ≤ bound ∧ ∀ T ∈ A, T.IsPositive ∧ (1 - T).IsPositive

private theorem select (S : Submodule ℂ H.E) [FiniteDimensional ℂ S] (A : Finset (Op H))
    (hA : ∀ T ∈ A, T.IsPositive ∧ (1 - T).IsPositive)
    {d : ℕ} (hd : 0 < d) (hD : d ≤ Module.finrank ℂ S)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hbudget : (A.card : ℝ) * 9^(2*d) *
      (2 * Real.exp (-(Module.finrank ℂ S : ℝ) * ε^2 / 256)) < 1) :
    ∃ W : Submodule ℂ H.E, W ≤ S ∧ Module.finrank ℂ W = d ∧
      ∀ T ∈ A, ∀ u ∈ W, ‖u‖ = 1 → |(⟪u,T u⟫_ℂ).re - mean S T| ≤ ε := by
  obtain ⟨V,hV⟩ := PrivateHaarMenu.exists_iso hd hD (fun i : A => matrix S i.val)
    (fun i => PrivateSourceMatrix.matrix_posSemidef S (hA i i.property).1)
    (fun i => PrivateSourceMatrix.one_sub_matrix_posSemidef S (hA i i.property).2) hε hε₁
    (by simpa only [Fintype.card_coe] using hbudget)
  let W := S.subtypeₗᵢ.comp ((axis S).toLinearIsometry.comp V)
  refine ⟨W.toLinearMap.range,?_,?_,?_⟩
  · rintro _ ⟨u,rfl⟩
    exact (axis S (V u)).property
  · rw [LinearMap.finrank_range_of_inj W.injective]
    simp
  · rintro T hT _ ⟨u,rfl⟩ hu
    have hv : ‖u‖ = 1 := (W.norm_map u).symm.trans hu
    have h := hV ⟨T,hT⟩ u hv
    rw [PrivateSourceMatrix.matrix_quadraticForm, PrivateSourceMatrix.matrix_trace] at h
    exact h

variable {c : Constants} {b : Radius} {x : Realized c} {p : Body.Calibration b}
    {k m : ℕ} {C τ r : ℝ}

def Uniform (F : Family x p C τ r m k) (A : RowCell m → Finset (Op x.H)) (ε : ℝ) : Prop :=
  ∀ i T, T ∈ A i → ∀ u, ‖u‖ = 1 →
    letI := (F.source i).finite
    |(⟪F.code.digit i u,T (F.code.digit i u)⟫_ℂ).re - mean (F.source i).space T| ≤ ε

set_option maxHeartbeats 1200000 in
/-- Simultaneous control on every superposition of every selected
digit. The source, its support and its physical read are retained. -/
theorem eventually_select (x : Realized c) (p : Body.Calibration b)
    (hk : 0 < k) (N M : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ {C τ r : ℝ} (F : Family x p C τ r m k)
      (A : RowCell m → Finset (Op x.H)), (∀ i, Tests (A i) ((scale m)^M)) →
      ∃ G : Family x p C τ r m k, G.source = F.source ∧ Uniform G A (1 / (scale m)^N) := by
  have hs : Tendsto scale atTop atTop :=
    (tendsto_pow_atTop (n := 4) (by decide)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hs.eventually_ge_atTop 1, PrivateHaarBudget.eventually_fits hk N M]
    with m ha hb C τ r F A hA
  have he : 0 < 1 / (scale m)^N := one_div_pos.mpr (pow_pos (zero_lt_one.trans_le ha) _)
  have he' : 1 / (scale m)^N ≤ 1 := one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ ha)
    |>.trans (by norm_num)
  have aux (i : RowCell m) :
      letI := (F.source i).finite
      ∃ W : Submodule ℂ x.H.E, W ≤ (F.source i).space ∧ Module.finrank ℂ W = cost k m + 1 ∧
        ∀ T ∈ A i, ∀ u ∈ W, ‖u‖ = 1 →
          |(⟪u,T u⟫_ℂ).re - mean (F.source i).space T| ≤ 1 / (scale m)^N := by
    let := (F.source i).finite
    obtain ⟨hD,hfit⟩ := hb (Module.finrank ℂ (F.source i).space)
      (by simpa only [Cell.scale, i.property.2.1] using (F.source i).rank)
    exact select (F.source i).space (A i) (hA i).2 (Nat.succ_pos _) hD he he'
      (hfit _ (hA i).1)
  choose W hW heq hvalue using aux
  have hcuts (i : RowCell m) (v) (hv : v ∈ W i) :
      RowMomentum.cut x (ball (limit C τ m)) v = v ∧
        (PrivateMesh.spectrum p x (scale m)).P (Set.Icc 0 (4 * scale m)) v = v := by
    have h := PrivateMarkedCuts.cuts p x i.val ((F.source i).read v (hW i hv)).1.2.2.1
    simpa only [Cell.scale, i.property.2.1, limit] using h
  obtain ⟨Z,hZ⟩ := PrivateHighCode.select p x hk W
    (fun i => (Nat.lt_succ_self _).trans_eq (heq i).symm)
    (fun i v h => (hcuts i v h).1) (fun i v h => (hcuts i v h).2)
  exact ⟨⟨F.source,Z,fun i u => hW i (hZ i u)⟩,rfl,
    fun i T hT u hu => hvalue i T hT _ (hZ i u) ((Z.digit i).norm_map u |>.trans hu)⟩

/-- Include the finite effect tests in the same slow stage choice as
the capacities, the original localization and any further scale floors. -/
theorem exists_schedule (x : Realized c) (p : Body.Calibration b)
    (hτ : 0 < τ) (hτ' : τ ≤ 1/2048) (start N M : ℕ → ℕ)
    (A : ℕ → Cell → Finset (Op x.H))
    (hA : ∀ k : ℕ, 0 < k → ∀ᶠ m : ℕ in atTop, ∀ i : RowCell m,
      Tests (A k i.val) ((scale m)^(M k))) :
    ∃ S : Schedule x p τ, ∀ m, ∀ hm : S.first ≤ m, start (S.stage m) ≤ m ∧
      Uniform (S.family m hm) (fun i => A (S.stage m) i.val)
        (1 / (scale m)^(N (S.stage m))) := by
  have hstage (k : ℕ) : ∃ j : ℕ, 0 < k → ∀ m ≥ j, ∀ {C τ r : ℝ}
      (F : Family x p C τ r m k),
      ∃ G : Family x p C τ r m k,
        Uniform G (fun i => A k i.val) (1 / (scale m)^(N k)) := by
    by_cases hk : 0 < k
    · obtain ⟨j,h⟩ := eventually_atTop.mp ((eventually_select x p hk (N k) (M k)).and (hA k hk))
      refine ⟨j,fun _ m hm _ _ _ F => ?_⟩
      obtain ⟨G,_,hG⟩ := (h m hm).1 F _ (h m hm).2
      exact ⟨G,hG⟩
    · exact ⟨0,fun h => (hk h).elim⟩
  choose floor hfloor using hstage
  obtain ⟨S,hS⟩ := PrivateSchedule.exists_schedule x p hτ hτ' (fun k => max (start k) (floor k))
  have h (m : ℕ) (hm : S.first ≤ m) :=
    hfloor _ (S.pos m) m ((le_max_right _ _).trans (hS m hm)) (S.family m hm)
  choose G hG using h
  exact ⟨{ S with family := G },fun m hm => ⟨(le_max_left _ _).trans (hS m hm),hG m hm⟩⟩

end QG.Scalar.Binding.PrivateModeSelection
