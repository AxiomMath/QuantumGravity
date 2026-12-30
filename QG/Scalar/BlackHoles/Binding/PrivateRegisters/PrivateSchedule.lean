import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivatePhysicalCode
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateSlowStage
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCanonicalRow

/-! A single choice of calibrated physical digits, collar, and working
address boxes on every sufficiently large fourth-power scale. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.BH QG.Canonical.MovingProduct
open scoped Classical Topology InnerProductSpace

namespace QG.Scalar.Binding.PrivateSchedule

open QG.Canonical.BindingRanges (scale)
open QG.Canonical.BodyPlacement (Supported)
open MovingFillingFamilies (RowCell ActiveCell)
open PrivatePhysicalCode (Family limit)
open PrivateStage (radix radix_pos)
open PrivateTaylor (Moment monomial)

variable {c : Constants} {radius : Radius} {x : Realized c}
    {p : Body.Calibration radius} {τ : ℝ}

/-- Data for both the moving product and its high-register operation. -/
structure Schedule (x : Realized c) (p : Body.Calibration radius) (τ : ℝ) where
  C : ℝ
  constant : 3 ≤ C
  width : τ ∈ Set.Ioc (0:ℝ) (1/2048)
  first : ℕ
  large : 10 ≤ first
  stage : ℕ → ℕ
  mono : Monotone stage
  diverges : Tendsto stage atTop atTop
  pos : ∀ m, 0 < stage m
  slow : ∀ m ≥ first, stage m ≤ m ∧ ∀ j ≤ 4*m, stage j ≤ stage m + 1
  collar : ℕ → ℝ
  interior : ∀ k, 0 < k → 0 < collar k ∧ collar k < dagger radius.b
  family : ∀ m, first ≤ m → Family x p C τ (collar (stage m)) m (stage m)
  bands : ∀ a : Cell, first ≤ a.scaleIndex → MovingFilling.Bands p a
  floor : ∀ a : Cell, first ≤ a.scaleIndex → 2+C ≤ a.scale ^ (1/10:ℝ)
  margin : ∀ a : Cell, first ≤ a.scaleIndex →
    C*a.scale^(-1+2*τ:ℝ) ≤ r a.dyad / 2000
  primary : ∀ a : Cell, first ≤ a.scaleIndex → ∀ y σ,
    PrivateFockMarker.wave c true a.scale τ y σ ≠ 0 →
    ‖Body.momentum c y‖ ≤ a.scale^(-1+τ:ℝ)
  full : ∀ m ≥ first, ∀ n d : ℕ, 0 < n → 0 < d →
    Real.log n + Real.log d ≤ (4*Real.pi - 3*(stage m : ℝ)⁻¹)*(scale m)^2 →
    ∀ (σ : Fin 8) (β : ℕ), β < n → PrivateRows.Full (radix (stage m) m) d σ β
  apart : ∀ a b : Cell, first ≤ a.scaleIndex → first ≤ b.scaleIndex →
    a.scaleIndex ≠ b.scaleIndex → ∀ u v : x.H.E,
    Supported x u (fun _ z _ => PrivateScaleApart.pattern p a c z) →
    Supported x v (fun _ z _ => PrivateScaleApart.pattern p b c z) →
    ∀ (L L' : ℝ) {k j : ℕ} (β : Moment k) (γ : Moment j),
      ⟪monomial x L β u, monomial x L' γ v⟫_ℂ = 0

set_option maxHeartbeats 800000 in
/-- Allow any further fixed-stage scale floors in this same diagonal choice. -/
theorem exists_schedule (x : Realized c) (p : Body.Calibration radius)
    (hτ : 0 < τ) (hτ' : τ ≤ 1/2048) (start : ℕ → ℕ) :
    ∃ S : Schedule x p τ, ∀ m ≥ S.first, start (S.stage m) ≤ m := by
  obtain ⟨C,hC,j,hj⟩ := PrivatePhysicalRange.common_price p hτ'
  have hstage (k : ℕ) : ∃ r : ℝ, ∃ i : ℕ, 0 < k → (0 < r ∧ r < dagger radius.b) ∧
      ∀ m ≥ i, Nonempty (Family x p C τ r m k) := by
    by_cases hk : 0 < k
    · obtain ⟨r,hr,hr',i,hS⟩ := PrivatePhysicalRange.eventually_source x p hk hτ hτ' hC hj
      refine ⟨r,i,fun _ => ⟨⟨hr,hr'⟩,fun m hm => PrivatePhysicalCode.select x p hk ?_⟩⟩
      exact fun a => (hS a.val (hm.trans_eq a.property.2.1.symm)).some
    · exact ⟨0,0,fun h => (hk h).elim⟩
  choose collar i hi using hstage
  obtain ⟨k,hmono,hdiv,hpos,hready⟩ :=
    PrivateSlowStage.exists_stage (fun t => max (start t) (i t))
  obtain ⟨j₁,hb⟩ := MovingFilling.uniform_bands p
  obtain ⟨j₂,h10,hf⟩ := MovingCanonicalRow.uniform_floor C
  obtain ⟨j₃,_,hm⟩ := MovingCellGeometry.uniform_recoil_floor (by linarith : 0 < C) hτ'
  obtain ⟨j₄,hfull⟩ := PrivateStageCapacity.uniform_full_rows
  obtain ⟨j₅,ha⟩ := PrivateScaleApart.eventually_monomial_orthogonal p x
  have hs : Tendsto scale atTop atTop :=
    (tendsto_pow_atTop (n := 4) (by decide)).comp tendsto_natCast_atTop_atTop
  obtain ⟨j₆,hprim⟩ := eventually_atTop.mp (hs.eventually
    (PrivateFockMarker.eventually_support c true hτ (hτ'.trans (by norm_num))))
  obtain ⟨j₇,hk⟩ := eventually_atTop.mp hready
  let first := max (max (max j₁ j₂) (max j₃ j₄)) (max (max j₅ j₆) j₇)
  have hbase : j₇ ≤ first := le_trans (le_max_right _ _) (le_max_right _ _)
  have hlarge (m : ℕ) (h : first ≤ m) := hk m (hbase.trans h)
  have hF (m : ℕ) (h : first ≤ m) :=
    ((hi (k m) (hpos m)).2 m ((le_max_right _ _).trans (hlarge m h).1)).some
  refine ⟨⟨C,hC,⟨hτ,hτ'⟩,first,by unfold first; omega,k,hmono,hdiv,hpos,
    fun m h => (hlarge m h).2,collar,fun t ht => (hi t ht).1,hF,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · exact fun a h => hb a ((show j₁ ≤ first by unfold first; omega).trans h)
  · exact fun a h => hf a ((show j₂ ≤ first by unfold first; omega).trans h)
  · exact fun a h => hm a ((show j₃ ≤ first by unfold first; omega).trans h)
  · exact fun a h y σ hn => (hprim a.scaleIndex
      ((show j₆ ≤ first by unfold first; omega).trans h) y σ hn).1
  · intro m h n d hn hd hlog σ β hβ
    exact (hfull m ((show j₄ ≤ first by unfold first; omega).trans h)
      _ (hpos m) (hlarge m h).2.1 n d hn hd hlog σ β hβ).1
  · have hh : j₅ ≤ first := by unfold first; omega
    exact fun a b ha' hb' => ha a b (hh.trans ha') (hh.trans hb')
  · exact fun m h => (le_max_left _ _).trans (hlarge m h).1

variable (S : Schedule x p τ)

def digits (m : ℕ) := radix (S.stage m) m

theorem positive (m : ℕ) : 0 < digits S m := radix_pos (S.pos m) m

theorem entropy :
    Tendsto (fun m : ℕ => Real.log (digits S m : ℝ) / (scale m)^2) atTop (𝓝 (4*Real.pi)) :=
  PrivateSlowStage.tendsto_log_radix S.diverges S.pos

theorem full_permutation {m : ℕ} (hm : S.first ≤ m) (n d : ℕ) (hn : 0 < n) (hd : 0 < d)
    (hlog : Real.log n + Real.log d ≤ (4*Real.pi - 3*(S.stage m : ℝ)⁻¹)*(scale m)^2)
    (σ : Fin 8) (β : ℕ) (hβ : β < n) (i j : Fin d) :
    PrivateIndex.indexPermutation (positive S m) σ (Sum.inl (β,PrivateRows.tag σ i),j) =
      (Sum.inl (β,PrivateRows.tag σ j),i) :=
  PrivateIndex.indexPermutation_row (positive S m) σ (S.full m hm n d hn hd hlog σ β hβ) i j


end QG.Scalar.Binding.PrivateSchedule
