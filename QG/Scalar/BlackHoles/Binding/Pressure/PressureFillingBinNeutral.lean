import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingBinMenu
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingNeutralFilter

/-! The original neutral filter on the merged menu in disjoint radial bins. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open scoped Classical Matrix.Norms.Elementwise

namespace QG.Scalar.Binding.PressureFillingBinNeutral

open QG.Canonical.BodyPlacement (Supported)
open PressureFillingBinMenu (MenuIndex RadialProfile menuVector orthonormal_menuVector
  menuSum_supported menuVector_trace_bounds)
open PressureFillingDisjointBands (FrequencySupported)
open PressureFillingPhysicalBalanced (motionCompression motionCompression_contraction)
open PressureFillingBankCompression (bankDiagonal bankDiagonal_contraction)
open PressureFillingNeutralFilter (filtered momentumRead filtered_menu_polynomial
  filtered_radial_supported)
open PressureFillingNeutralSpectral (rotationTrace)

variable {c : Constants} {B : Type} [Fintype B]

/-- The exact common degree, radial support and bin multiplicities as an event
in the tuple of momentum radii. -/
def radialEvent (c : Constants) (I : B → Set ℝ) (n : B → ℕ) (k : ℕ) :
    Set (Fin k → ℝ) :=
  {z | k = 2 * (∑ b, n b) ∧ (∀ j, ∃ b, c.length * z j ∈ I b) ∧
    ∀ b, Fintype.card {j : Fin k // c.length * z j ∈ I b} = 2 * n b}

private theorem measurable_binCount (I : Set ℝ) (hI : MeasurableSet I) (k : ℕ) :
    Measurable (fun z : Fin k → ℝ => Fintype.card {j : Fin k // c.length * z j ∈ I}) := by
  simp_rw [Fintype.card_subtype, Finset.card_filter]
  apply Finset.measurable_sum
  intro j _
  exact Measurable.ite (hI.preimage (measurable_const.mul (measurable_pi_apply j)))
    measurable_const measurable_const

/-- Borel radial bands give a Borel joint event, with exact integer multiplicities. -/
theorem radialEvent_measurable (I : B → Set ℝ) (hI : ∀ b, MeasurableSet (I b))
    (n : B → ℕ) (k : ℕ) : MeasurableSet (radialEvent c I n k) := by
  let leg (j : Fin k) (b : B) : Set (Fin k → ℝ) := {z | c.length * z j ∈ I b}
  let count (b : B) : Set (Fin k → ℝ) :=
    {z | Fintype.card {j : Fin k // c.length * z j ∈ I b} = 2 * n b}
  have hleg (j : Fin k) (b : B) : MeasurableSet (leg j b) :=
    (hI b).preimage (measurable_const.mul (measurable_pi_apply j))
  have hcount (b : B) : MeasurableSet (count b) :=
    (measurable_binCount (c := c) (I b) (hI b) k) (measurableSet_singleton (2 * n b))
  by_cases hk : k = 2 * (∑ b, n b)
  · convert (MeasurableSet.iInter (fun j => MeasurableSet.iUnion (hleg j))).inter
      (MeasurableSet.iInter hcount) using 1
    ext z
    simp [radialEvent, hk, leg, count]
  · have he : radialEvent c I n k = ∅ := by ext z; simp [radialEvent, hk]
    rw [he]
    exact MeasurableSet.empty

/-- A leg permutation preserves each multiplicity and the requirement that
every leg belongs to a selected bin. -/
theorem radialEvent_perm (I : B → Set ℝ) (n : B → ℕ) (k : ℕ)
    (σ : Equiv.Perm (Fin k)) (z : Fin k → ℝ) :
    z ∘ σ ∈ radialEvent c I n k ↔ z ∈ radialEvent c I n k := by
  have hcount (b : B) :
      Fintype.card {j : Fin k // c.length * z (σ j) ∈ I b} =
        Fintype.card {j : Fin k // c.length * z j ∈ I b} :=
    Fintype.card_congr (σ.subtypeEquiv fun _ => Iff.rfl)
  simp only [radialEvent, mem_ofPred_eq, Function.comp_apply, hcount]
  rw [σ.forall_congr_left]
  simp only [Equiv.apply_symm_apply]

/-- The neutral map preserves the exact radial profile of every finite
superposition of the original merged Fock columns. -/
theorem filtered_menuSum_supported
    {κ ι : B → Type} [DecidableEq B] [∀ b, DecidableEq (κ b)] [∀ b, Fintype (κ b)]
    (x : Realized c) {r : ℝ} (hr : 0 < r) (A : ℝ)
    (I : B → Set ℝ) (hI : Pairwise fun b e => Disjoint (I b) (I e))
    (hMeas : ∀ b, MeasurableSet (I b))
    (f : ∀ b, κ b ⊕ κ b → Amp) (hv : ∀ b i, Amplitude (f b i))
    (ho : ∀ b (i j : κ b ⊕ κ b), pairAmp (f b i) (f b j) = if i = j then 1 else 0)
    (hBand : ∀ b i, FrequencySupported c (I b) (f b i))
    (occ : ∀ b, ι b → κ b →₀ ℕ)
    (n : B → ℕ) (hn : ∀ b i, (occ b i).sum (fun _ m => m) = n b)
    (s : Finset (MenuIndex ι)) (w : MenuIndex ι → ℂ) :
    Supported x (filtered x r A (∑ p ∈ s, w p • menuVector x I hI f hv ho hBand occ p))
      (fun k z _ => RadialProfile c I n k z) :=
  filtered_radial_supported x hr A (radialEvent_measurable I hMeas n) (radialEvent_perm I n)
    (menuSum_supported x I hI f hv ho hBand occ n hn s w)

set_option maxHeartbeats 1000000 in
/-- The polynomial trace and relative momentum bound hold for the physical
neutral-filtered menu with arbitrary finite bins and polynomial total degree.
The one-particle displacement and rapid cross estimates are uniform in the bins. -/
theorem filtered_bin_menu_polynomial
    {κ ι : ℝ → B → Type} [DecidableEq B] [∀ K b, DecidableEq (κ K b)]
    [∀ K b, Fintype (κ K b)] [∀ K b, Fintype (ι K b)] [∀ K b, Nonempty (ι K b)]
    (x : Realized c) (A : ℝ → ℝ) (hPos : ∀ᶠ K in atTop, 0 < A K)
    (I : ℝ → B → Set ℝ) (hI : ∀ K, Pairwise fun b e => Disjoint (I K b) (I K e))
    (f : ∀ K b, κ K b ⊕ κ K b → Amp) (hv : ∀ K b i, Amplitude (f K b i))
    (ho : ∀ K b (i j : κ K b ⊕ κ K b), pairAmp (f K b i) (f K b j) = if i = j then 1 else 0)
    (hBand : ∀ K b i, FrequencySupported c (I K b) (f K b i))
    (occ : ∀ K b, ι K b → κ K b →₀ ℕ)
    (hOcc : ∀ᶠ K in atTop, ∀ b, Function.Injective (occ K b))
    (n : ℝ → B → ℕ) (hn : ∀ K b i, (occ K b i).sum (fun _ m => m) = n K b)
    (hMate : ∀ᶠ K in atTop, ∀ b (i : κ K b),
      f K b (Sum.inr i) =ᵐ[volume] realMate (f K b (Sum.inl i)))
    {r M P Q : ℝ} (hr : 0 < r) (hM : 0 ≤ M) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (d : ℕ)
    (hCount : ∀ᶠ K in atTop, 2 * (∑ b, n K b : ℕ) ≤ (Q * K ^ d : ℝ))
    (hOffset : ∀ᶠ K in atTop, ∀ (q : VacancySO3 × Space3) b,
      ‖motionCompression c q (f K b) (hv K b) (ho K b) - 1‖ ≤
        M * K ^ 4 * ‖q.1.val - (1 : Matrix Axis Axis ℝ)‖ + P * K / A K * ‖q.2‖)
    (hCross : ∀ p : ℕ, ∃ C ≥ 0, ∀ᶠ K in atTop, ∀ q : VacancySO3 × Space3,
      ‖q.2‖ < 2 * (A K * r) → ∀ b, let T := motionCompression c q (f K b) (hv K b) (ho K b)
      ‖T - bankDiagonal T‖ ≤ C / K ^ p) :
    ∃ L > 0, ∀ᶠ K in atTop,
      let v := menuVector x (I K) (hI K) (f K) (hv K) (ho K) (hBand K) (occ K)
      let D := (Fintype.card (MenuIndex (ι K)) : ℝ)⁻¹ * ∑ i, ‖filtered x r (A K) (v i)‖ ^ 2
      let N := (Fintype.card (MenuIndex (ι K)) : ℝ)⁻¹ *
        ∑ i, ∑ j : Axis, ‖momentumRead x r (A K) j (v i)‖ ^ 2
      L / K ^ (9 * (d + 4) + 3 * (d + 1)) ≤ D ∧ N ≤ 648 * r⁻¹ ^ 2 * D := by
  let v (K : ℝ) := menuVector x (I K) (hI K) (f K) (hv K) (ho K) (hBand K) (occ K)
  let offset (K : ℝ) (q : VacancySO3 × Space3) :=
    M * K ^ 4 * ‖q.1.val - (1 : Matrix Axis Axis ℝ)‖ + P * K / A K * ‖q.2‖
  have hOffset₀ {K : ℝ} (hK : 1 ≤ K) (hAK : 0 < A K) (q : VacancySO3 × Space3) :
      0 ≤ offset K q := by
    have hK₀ : 0 ≤ K := zero_le_one.trans hK
    dsimp [offset]
    positivity
  have hV : ∀ᶠ K in atTop, ∀ i, ‖v K i‖ = 1 :=
    hOcc.mono fun K h i =>
      (orthonormal_menuVector x (I K) (hI K) (f K) (hv K) (ho K) (hBand K) (occ K) h).norm_eq_one i
  apply filtered_menu_polynomial x v hV A hPos hr (mul_nonneg hQ hM) (mul_nonneg hQ hP) d
  · filter_upwards [eventually_ge_atTop (1 : ℝ), hPos, hCount, hMate, hOffset]
      with K hK hAK hCountK hMateK hOffsetK
    intro q hSmall
    have hT (b : B) : let T := motionCompression c q (f K b) (hv K b) (ho K b)
        ‖T - bankDiagonal T‖ ≤ 2 := by
      let T := motionCompression c q (f K b) (hv K b) (ho K b)
      have hT₀ : ‖T‖ ≤ 1 := motionCompression_contraction q (f K b) (hv K b) (ho K b)
      calc
        ‖T - bankDiagonal T‖ ≤ ‖T‖ + ‖bankDiagonal T‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add hT₀ (bankDiagonal_contraction T hT₀)
        _ = 2 := by norm_num
    have h := (menuVector_trace_bounds x (I K) (hI K) (f K) (hv K) (ho K) (hBand K) (occ K)
      q (n K) (hn K) hMateK (hOffset₀ hK hAK q) (by norm_num : 0 ≤ (2 : ℝ))
      (hOffsetK q) hT).2
    change |rotationTrace x (v K) q - 1| ≤ (2 * (∑ b, n K b : ℕ) : ℝ) * offset K q at h
    have hBound : (2 * (∑ b, n K b : ℕ) : ℝ) * offset K q ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right hCountK (hOffset₀ hK hAK q)).trans (by
        dsimp [offset]
        convert hSmall using 1
        ring)
    linarith only [(abs_le.mp (h.trans hBound)).1]
  · intro p
    obtain ⟨C, hC, hCP⟩ := hCross (p + d)
    refine ⟨Q * C, mul_nonneg hQ hC, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ), hPos, hCount, hMate, hOffset, hCP]
      with K hK hAK hCountK hMateK hOffsetK hCrossK
    intro q hz
    have hKpos : 0 < K := zero_lt_one.trans_le hK
    have hε : 0 ≤ C / K ^ (p + d) := div_nonneg hC (pow_nonneg hKpos.le _)
    have h := (menuVector_trace_bounds x (I K) (hI K) (f K) (hv K) (ho K) (hBand K) (occ K)
      q (n K) (hn K) hMateK (hOffset₀ hK hAK q) hε (hOffsetK q) (hCrossK q hz)).1
    change -(2 * (∑ b, n K b : ℕ) : ℝ) * (C / K ^ (p + d)) ≤ rotationTrace x (v K) q at h
    have hBudget := mul_le_mul_of_nonneg_right hCountK hε
    have hEq : Q * K ^ d * (C / K ^ (p + d)) = Q * C / K ^ p := by
      rw [pow_add]
      field_simp [hKpos.ne']
    rw [hEq] at hBudget
    linarith only [h, hBudget]

end QG.Scalar.Binding.PressureFillingBinNeutral
