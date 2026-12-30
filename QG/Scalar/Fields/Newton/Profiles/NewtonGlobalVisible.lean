import QG.Scalar.Fields.Newton.Profiles.NewtonGlobalDetector
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitAccurate
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourRates

/-! Uniform nearby tests on the global incident menus and transfer from the replacement to
the physical finite-count column. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Scattering
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Bump)
open QG.Scalar.Integration.RegisteredNearby QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Laboratory
open private hit_columns_near from QG.Scalar.Laboratory.Newton.Probes.NewtonHitAccurate
open private ceil_price from QG.Scalar.Laboratory.Newton.Localizers.NewtonColourRates

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

variable {c : Constants} {visible : ℕ} {K : Bool → ℕ → ℕ → Op completedHilbert}

/-- One distance floor gives the position tests on both placements of every
selected column and on the visible output, throughout the meeting energy range. -/
theorem newton_global_visible (g : Bump) (s : Schedule) (stage : ℕ → ℕ)
    {C : ℝ} (hidden : ∀ i, Hidden c visible (K i) C)
    (acts : ∀ i l, visible ≤ l → ∀ n, ActsOnHidden c (outerHiddenBand_measurable c l) n (K i n l))
    {G : ℕ → ℕ → Set (Op completedHilbert)}
    (hG : ∀ m j, (G m j).Finite ∧ ∀ R ∈ G m j, NewtonHitSelected (newtonGlobalBand c m j) 15 R) :
    ∃ space₀ : ℕ → ℝ, ∀ space : ℕ → ℝ, space₀ ≤ space → ∀ᶠ j : ℕ in atTop,
      ∀ m ≤ j, ∀ n : ℕ, n+1 ≤ ⌊(r j)^5⌋₊ → ∀ i : Bool, ∀ R ∈ G m j,
        ∀ d : ℝ, d/8 ≤ c.mass * r j ∧ c.mass * r j ≤ 8*d → ∀ a : Bool,
          let X := newtonHitPlacement c s j a d * (R * newtonHitQ n)
          let near := nearTest c g space j
          let T := newtonColourVisible c visible stage (K i) d n
          ‖(1-near)*X‖ ≤ ((r j)^10)⁻¹ ∧ ‖(1-near)*(T*X)‖ ≤ ((r j)^10)⁻¹ := by
  have ready : ∀ᶠ j : ℕ in atTop, ∀ᶠ u : ℝ in atTop,
      ∀ m ≤ j, ∀ n : ℕ, n+1 ≤ ⌊(r j)^5⌋₊ → ∀ i : Bool, ∀ R ∈ G m j,
        ∀ d : ℝ, d/8 ≤ c.mass * r j ∧ c.mass * r j ≤ 8*d → ∀ a : Bool,
          let X := newtonHitPlacement c s j a d * (R * newtonHitQ n)
          let near := nearbyLift c (nearBand_measurable c j) g u
          let T := newtonColourVisible c visible stage (K i) d n
          ‖(1-near)*X‖ ≤ ((r j)^10)⁻¹ ∧ ‖(1-near)*(T*X)‖ ≤ ((r j)^10)⁻¹ := by
    filter_upwards [newton_hit_common c visible stage] with j common
    obtain ⟨I, hI, hCommon⟩ := common
    apply (eventually_all_finite (finite_Iic j)).mpr
    intro m _
    have counts : {n : ℕ | n+1 ≤ ⌊(r j)^5⌋₊}.Finite :=
      (finite_Iic ⌊(r j)^5⌋₊).subset (fun _ hn => Nat.le_of_succ_le hn)
    apply (eventually_all_finite counts).mpr
    intro n hn
    apply eventually_all.mpr
    intro i
    apply (eventually_all_finite (hG m j).1).mpr
    intro R hR
    have hV : newtonGlobalBand c m j ⊆ nearBand c j := inter_subset_left
    let X (a : Bool) (d : ℝ) := newtonHitPlacement c s j a d * (R * newtonHitQ n)
    let T := visibleSum c visible stage (K i) I n
    let near (u : ℝ) := nearbyLift c (nearBand_measurable c j) g u
    have replace (a : Bool) (d : ℝ) (hd : d/8 ≤ c.mass * r j ∧ c.mass * r j ≤ 8*d) :
        newtonColourVisible c visible stage (K i) d n * X a d = T * X a d := by
      apply ContinuousLinearMap.ext
      intro v
      apply hCommon (K i) n d hd (X a d v)
      let E : Spectrum completedHilbert := (base c).F.energy
      have hFix : E.P (newtonColourBand d 3) * newtonHitPlacement c s j a d =
          newtonHitPlacement c s j a d := (newton_hit_residual_placements c s j n d a).2.2
      exact DFunLike.congr_fun hFix ((R * newtonHitQ n) v)
    have hδ : 0 < ((r j)^10)⁻¹ := by unfold r; positivity
    have all : ∀ᶠ u : ℝ in atTop, ∀ a d,
        ‖(1-near u)*X a d‖ ≤ ((r j)^10)⁻¹ ∧
          ‖(1-near u)*(T * X a d)‖ ≤ ((r j)^10)⁻¹ := by
      apply eventually_all.mpr
      intro a
      have hX : NewtonHitColumns (newtonGlobalBand c m j) n 15 (X a) :=
        ((hG m j).2 R hR).placement c s j n a
      have hT := hX.dressed stage (hidden i) (acts i) hV I hI
      filter_upwards [hit_columns_near g hV (Nat.le_of_succ_le hn) hX hδ,
        hit_columns_near g hV hn hT hδ] with u hx ht d
      exact ⟨hx d, ht d⟩
    filter_upwards [all] with u hu d hd a
    change ‖(1-near u)*X a d‖ ≤ ((r j)^10)⁻¹ ∧
      ‖(1-near u)*(newtonColourVisible c visible stage (K i) d n * X a d)‖ ≤ ((r j)^10)⁻¹
    rw [replace a d hd]
    exact hu a d
  obtain ⟨j₀, start⟩ := eventually_atTop.mp ready
  choose space₀ later using fun j => eventually_atTop.mp (start (max j j₀) (le_max_right _ _))
  refine ⟨space₀, fun space hSpace => ?_⟩
  filter_upwards [eventually_ge_atTop j₀] with j hj
  have hu := later j (space j) (hSpace j)
  rw [max_eq_left hj] at hu
  exact hu

/-- The two tests transfer from a finite-count replacement to the input
column. Only the contraction bound of the nearby operator is used. -/
theorem newton_global_visible_transfer (stage : ℕ → ℕ)
    (hidden : ∀ i, Hidden c visible (K i) 1) :
    ∀ᶠ L : ℝ in atTop, ∀ (d : ℝ) (j : ℕ) (i : Bool),
      let n := ⌈L^4⌉₊
      let T := newtonColourVisible c visible stage (K i) d n
      ∀ (near : ℕ → Op completedHilbert), (∀ v, ‖near j v‖ ≤ ‖v‖) →
        ∀ x z : completedHilbert.E, finiteCount (base c) n x → finiteCount (base c) n z →
          ‖x-z‖ ≤ 4*(L^8)⁻¹ →
          ‖near j z-z‖ ≤ (L^8)⁻¹ * L^(1/4:ℝ) →
          ‖near j (T z)-T z‖ ≤ (L^8)⁻¹ * L^(1/4:ℝ) →
            ‖near j x-x‖ ≤ (L^7)⁻¹ ∧ ‖near j (T x)-T x‖ ≤ L⁻¹/4 := by
  filter_upwards [eventually_ge_atTop (100 : ℝ)] with L hL d j i n T near hNear x z hx hz hClose hZ hTZ
  have hOne : 1 ≤ L := (by norm_num : (1 : ℝ) ≤ 100).trans hL
  have hL₀ := zero_lt_one.trans_le hOne
  let A : Op completedHilbert := near j - 1
  have hApp (v : completedHilbert.E) : A v = near j v - v := by simp [A]
  have hA (v : completedHilbert.E) : ‖A v‖ ≤ 2*‖v‖ := by
    rw [hApp, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hNear v) le_rfl)
  have hMove (u v : completedHilbert.E) : ‖A u‖ ≤ 2*‖u-v‖ + ‖A v‖ := calc
    _ = ‖A (u-v) + A v‖ := by rw [← map_add, sub_add_cancel]
    _ ≤ ‖A (u-v)‖ + ‖A v‖ := norm_add_le _ _
    _ ≤ _ := add_le_add (hA _) le_rfl
  have hCount : finiteCount (base c) n (x-z) := by
    let Q : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
    change Q (x-z) = x-z
    rw [map_sub, show Q x = x from hx, show Q z = z from hz]
  have hVisible : ‖T (x-z)‖ ≤ ((n : ℝ)+1)*‖x-z‖ := by
    simpa only [T, newtonColourVisible, one_mul] using
      (visibleSum_count_bound c visible stage (K i) (commonIndices c visible (128*d)) n
        (C := 1 * ((n : ℝ)+1)) (by positivity)
        (fun l hl => (hidden i).step l (Finset.mem_Ico.mp hl).1 n) hCount).2
  have hRow : ‖T x-T z‖ ≤ 12*(L^4)⁻¹ := calc
    _ = ‖T (x-z)‖ := by rw [map_sub]
    _ ≤ ((n : ℝ)+1)*‖x-z‖ := hVisible
    _ ≤ (3*L^4)*(4*(L^8)⁻¹) :=
      mul_le_mul (ceil_price (one_le_pow₀ hOne)) hClose (norm_nonneg _) (by positivity)
    _ = _ := by field_simp; norm_num
  have hQuarter : L^(1/4:ℝ) ≤ L/2 := calc
    _ ≤ L^(1/2:ℝ) := Real.rpow_le_rpow_of_exponent_le hOne (by norm_num)
    _ = Real.sqrt L := (Real.sqrt_eq_rpow L).symm
    _ ≤ L/2 := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [mul_nonneg hL₀.le (show 0 ≤ L-4 by linarith)]⟩
  have hBudget : (L^8)⁻¹ * L^(1/4:ℝ) ≤ (L^7)⁻¹ := calc
    _ ≤ (L^8)⁻¹ * L := mul_le_mul_of_nonneg_left (hQuarter.trans (by linarith)) (by positivity)
    _ = _ := by field_simp
  constructor
  · rw [← hApp]
    calc
      _ ≤ 2*‖x-z‖ + ‖A z‖ := hMove x z
      _ ≤ (L^8)⁻¹ * (8 + L^(1/4:ℝ)) := by rw [hApp]; nlinarith only [hClose, hZ]
      _ ≤ (L^8)⁻¹ * L :=
        mul_le_mul_of_nonneg_left (by linarith only [hQuarter, hL]) (by positivity)
      _ = _ := by field_simp
  · rw [← hApp]
    have hL3 : (100 : ℝ) ≤ L^3 := hL.trans (le_self_pow₀ hOne (by decide : 3 ≠ 0))
    have hFourth : (L^7)⁻¹ ≤ (L^4)⁻¹ :=
      inv_anti₀ (pow_pos hL₀ 4) (pow_le_pow_right₀ hOne (by decide : 4 ≤ 7))
    calc
      _ ≤ 2*‖T x-T z‖ + ‖A (T z)‖ := hMove (T x) (T z)
      _ ≤ 25*(L^4)⁻¹ := by rw [hApp]; linarith only [hRow, hTZ.trans (hBudget.trans hFourth)]
      _ ≤ (L^3/4)*(L^4)⁻¹ :=
        mul_le_mul_of_nonneg_right (by linarith only [hL3]) (by positivity)
      _ = _ := by field_simp

end QG.Scalar.Fields
