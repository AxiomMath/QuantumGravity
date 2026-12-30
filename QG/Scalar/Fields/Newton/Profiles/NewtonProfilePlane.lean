import QG.Scalar.Fields.Newton.Profiles.NewtonColourUncut
import QG.Scalar.Integration.Splitting.RegisteredSplittingWindows

/-! The uncut plane on the actual shell at large stage and radius. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering Canonical.RadialDelay
open QG.Scalar.Integration.RegisteredSplitting (Scheduled occupation occupation_spec)
open Scattering.RadialRegistration (base)

set_option autoImplicit false

/-- At large stage the energy ceiling lies strictly below the occupation
floor, uniformly for the indicated scale, radius and energy range. -/
theorem newton_profile_plane_floor (c : Constants) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ j : ℝ in atTop, ∀ L ≥ (1 : ℝ), ∀ d ∈ Icc (0 : ℝ) (A*L),
      ∀ s ≥ L*j^32,
        2*d < (c.hbar / (24*s*wickVertexDyadicStageLength j)) * ((occupation s j : ℝ)+1) := by
  filter_upwards [eventually_ge_atTop (3 : ℝ), eventually_gt_atTop (96*A/c.hbar)]
    with j hj hThreshold L hL d hd s hs
  have hj₁ : 1 ≤ j := by linarith
  have hj₀ : 0 < j := zero_lt_one.trans_le hj₁
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hs₀ : 0 < s := (mul_pos hL₀ (pow_pos hj₀ 32)).trans_le hs
  let ℓ := wickVertexDyadicStageLength j
  have hLog : 0 ≤ Real.log j := Real.log_nonneg hj₁
  have hℓ₀ : 0 < ℓ := by
    dsimp only [ℓ, wickVertexDyadicStageLength]
    linarith [Real.log_nonneg (show 1 ≤ 1 + Real.log j by linarith)]
  have hℓj : ℓ ≤ 2*j := by
    dsimp only [ℓ, wickVertexDyadicStageLength]
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + Real.log j by linarith),
      Real.log_le_sub_one_of_pos hj₀]
  have hCost : 96*A < c.hbar*j^30 := by
    rw [mul_comm c.hbar]
    exact (div_lt_iff₀ c.quantum).mp (hThreshold.trans_le
      (le_self_pow₀ hj₁ (by decide : (30 : ℕ) ≠ 0)))
  have hInv : j⁻¹ ≤ j^(-1/8 : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hj₁ (by norm_num)
  have hBelow : 2*d < c.hbar*s*j^(-1/8 : ℝ)/(24*ℓ) := by
    apply (lt_div_iff₀ (mul_pos (by norm_num) hℓ₀)).2
    calc
      2*d*(24*ℓ) ≤ (2*(A*L))*(24*ℓ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd.2 (by norm_num))
          (by positivity)
      _ ≤ (2*(A*L))*(24*(2*j)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hℓj (by norm_num))
          (mul_nonneg (by norm_num) (mul_nonneg hA.le hL₀.le))
      _ = 96*A*(L*j) := by ring
      _ < (c.hbar*j^30)*(L*j) := mul_lt_mul_of_pos_right hCost (mul_pos hL₀ hj₀)
      _ = c.hbar*(L*j^32)*j⁻¹ := by field_simp [hj₀.ne']
      _ ≤ c.hbar*s*j⁻¹ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs c.quantum.le) (inv_nonneg.mpr hj₀.le)
      _ ≤ c.hbar*s*j^(-1/8 : ℝ) :=
        mul_le_mul_of_nonneg_left hInv (mul_nonneg c.quantum.le hs₀.le)
  exact hBelow.trans_le (wickVertexDyadic_countFloors (j := j) c.quantum.le hs₀ hℓ₀).1

variable {N : ℕ} {c : Constants} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {R : WickShellRamp} {ρ : ℝ → ℝ}
    {U : ℝ → ℕ → Op completedHilbert} {W : Windows} {j₀ : ℕ}

/-- On both adjacent number blocks the actual dated shell at energy
`2*d` agrees with the energy compression of the spatially projected,
uncut owning-cell plane. The stage threshold is uniform in `i`, the
scale, the energy and the adjacent number blocks. -/
theorem newton_profile_plane (hW : Scheduled W j₀ w) (hU : NewtonColourWindows C R ρ w U)
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {A : ℝ} (hA : 0 < A) :
    ∃ jmin : ℝ, ∀ i, jmin ≤ w.J i →
      ∀ L ≥ (1 : ℝ), ∀ d ∈ Icc (0 : ℝ) (A*L), L*(w.J i)^32 ≤ r (w.d+i) →
      ∀ m : ℕ, ∃ P : Op completedHilbert,
      let s := r (w.d+i)
      let ℓ := wickVertexDyadicStageLength (w.J i)
      let Q : Op completedHilbert := (base c).F.energy.P (Iic (2*d))
      let E (b : ℕ) : Op completedHilbert := (base c).F.number.P {(b : ℝ)}
      let F := w.datedShell completedSectors (U (2*d)) i
      (∀ u v : completedHilbert.E,
        let K (x y : completedHilbert.E) := ∫ p, wickVertexShellFramedKernel C c R ρ ℓ s (w.I i)
          (completedSectors.wave (2+m) x) (completedSectors.wave (1+m) y) p
            ∂relativeEntry_wickShellMeasure m
        ⟪u, P v⟫_ℂ = (Real.sqrt s : ℂ) * (K u v + conj (K v u))) ∧
      ∀ b b' : ℕ, (b = 2+m ∧ b' = 1+m) ∨ (b = 1+m ∧ b' = 2+m) →
        E b * F * E b' =
          E b * (Q * wickVertexDyadic_physicalSymmetry completedSectors P * Q) * E b' := by
  obtain ⟨jmin, hLate⟩ := eventually_atTop.mp (newton_profile_plane_floor c hA)
  refine ⟨jmin, fun i hi L hL d hd hs m => ?_⟩
  let s := r (w.d+i)
  let ℓ := wickVertexDyadicStageLength (w.J i)
  let t := occupation s (w.J i)
  have hs₀ : 0 < s := by
    change 0 < (2 : ℝ)^(w.d+i)
    positivity
  have hℓ : 1 ≤ ℓ :=
    (wickVertexDyadic_stagePrice (one_le_pow₀ (by norm_num)) (w.stage i).1 (w.stage i).2).1
  have hOne (a : ℕ) (hat : (a : ℝ) < (t : ℝ)) : w.F i a = 1 := by
    have ha : a < t := Nat.cast_lt.mp hat
    rw [hW.value]
    exact (occupation_spec c (Nat.zero_le a |>.trans_lt ha) a).2.1 ha.le
  have hD : 0 ≤ 2*d := mul_nonneg (by norm_num) hd.1
  have hFloor := hLate (w.J i) hi L hL d hd s hs
  obtain ⟨P, hP, hBlock⟩ := wickVertexDyadic_projectedReferencePlane C c R hρ hρ₀ hρ₁
    hs₀ hℓ (w.I i) (w.meets i) (w.covers i) completedSectors m (w.cap i) (w.F i)
    (w.bounded i) (w.cutoff i) (t : ℝ) hOne w.energy w.square (2*d) hFloor
    (U (2*d) i) (hU (2*d) hD i)
  refine ⟨P, ?_⟩
  intro _ _ Q E F
  exact ⟨hP, hBlock⟩

end QG.Scalar.Fields
