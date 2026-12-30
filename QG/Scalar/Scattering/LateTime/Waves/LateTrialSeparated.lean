import QG.Scalar.Scattering.LateTime.Waves.LateSeparated
import QG.Scalar.Scattering.LateTime.Waves.LateTrialLip
import QG.Scalar.Scattering.LateTime.Waves.LateInverseIteration
import QG.Scalar.Scattering.DatedPackets.DatedFlightTrial

/-! Quantitative separated approximation for the rescaled Cartesian trial. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel

/-- The mesh and the two polynomial prices are fixed by the arity and
the error order, uniformly over the compact hard family at small scales. -/
theorem late_trial_separated (c : Constants) (n d : ℕ) :
    ∃ p : ℕ, ∀ {P : Set (Shell n)} {F : Set (Sector n)},
      IsCompact P → SmoothPackets c F P → ∀ {δ R : ℝ}, 0 < δ → 0 < R →
      (∀ q ∈ P, ∀ j, ‖q j‖ ∈ Icc (c.hbar * δ) (c.hbar * R)) →
      ∃ K ≥ (1 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ u ∈ F,
        let v := cartesian c (rescalePacket (r^8) u)
        Ordered v ∧
          ∃ (ι : Type) (_ : Fintype ι) (b : ι → ℂ) (g : ι → Fin n → Amp),
            (∑ i, ‖b i‖) ≤ K/r^p ∧
            (∀ i l, LateLeg (g i l) (r^9) (K/r^p)) ∧
            (∀ i l, normAmp (g i l) ≤ K) ∧
            (∀ i l q, g i l q ≠ 0 → ‖q‖ ∈ Icc (r^9) ((r^3)^2/32)) ∧
            normSector (v - ∑ i, b i • productLabel (g i)) ≤ K*r^d := by
  let s := 8*(2*n+1)
  let m := s+d+9
  let p := max (s+m*(3*n)) (m*4+9)
  refine ⟨p, ?_⟩
  intro P F hP hF δ R hδ hR hAnnulus
  have hNonzero (q : Shell n) (hq : q ∈ P) (j : Fin n) : q j ≠ 0 :=
    norm_pos_iff.mp ((mul_pos c.quantum hδ).trans_le (hAnnulus q hq j).1)
  obtain ⟨L, hL, hLip⟩ := late_trial_lip hP hNonzero hF
  obtain ⟨_, _, hTrial⟩ := datedFlight_trial hP hF hδ hAnnulus
  obtain ⟨C, _, hSep⟩ := late_separated n
  let K := max 1 (max C (C*L))
  have hK : 1 ≤ K := le_max_left _ _
  have hCK : C ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hCLK : C*L ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K, hK, ?_⟩
  have h64 : 0 < (1 : ℝ)/64 := by norm_num
  filter_upwards [Ioo_mem_nhdsGT (half_pos hδ), Ioo_mem_nhdsGT h64,
    Ioo_mem_nhdsGT (div_pos h64 hR)] with r hInner hSmall hOuter
  have hr : 0 < r := hSmall.1
  have hr₁ : r ≤ 1 := hSmall.2.le.trans (by norm_num)
  have hPow {i j : ℕ} (h : i ≤ j) : r^j ≤ r^i := pow_le_pow_of_le_one hr.le hr₁ h
  have hUnit (i : ℕ) : r^i ≤ 1 := by simpa only [pow_zero] using hPow (Nat.zero_le i)
  have hLower : 2*r^9 ≤ r^8*δ := by
    calc
      _ = r^8*(2*r) := by rw [pow_succ r 8]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hInner.2]) (pow_nonneg hr.le _)
  have hUpper : r^8*R + r^m ≤ (r^3)^2/32 := by
    have hRsmall : r*R ≤ 1/64 := (le_div_iff₀ hR).mp hOuter.2.le
    have hm : 6+1 ≤ m := by dsimp only [m, s]; omega
    calc
      _ ≤ r^(6+1)*R + r^(6+1) := add_le_add
        (mul_le_mul_of_nonneg_right (hPow (by decide : 6+1 ≤ 8)) hR.le) (hPow hm)
      _ = r^6*(r*R+r) := by rw [pow_succ]; ring
      _ ≤ r^6*(1/32) := mul_le_mul_of_nonneg_left
        (by linarith only [hRsmall, hSmall.2]) (pow_nonneg hr.le _)
      _ = _ := by rw [← pow_mul]; ring
  have hUpperUnit : r^8*R + r^m ≤ 1 := hUpper.trans (by
    rw [← pow_mul]
    exact (div_le_div_of_nonneg_right (hUnit (3*2)) (by norm_num : (0 : ℝ) ≤ 32)).trans
      (by norm_num))
  have ha : r^8 ∈ Ioc (0 : ℝ) 1 := ⟨pow_pos hr _, hUnit _⟩
  have hFloor : r^9 ∈ Ioc (0 : ℝ) 1 := ⟨pow_pos hr _, hUnit _⟩
  have hMesh : r^m ∈ Ioc (0 : ℝ) (r^9) :=
    ⟨pow_pos hr _, hPow (by dsimp only [m]; omega)⟩
  have hLipScale : (r^8)^(2*n+1) = r^s := (pow_mul r 8 (2*n+1)).symm
  have hCoeffPrice : C*(L/r^s)/(r^m)^(3*n) ≤ K/r^p := by
    calc
      _ = C*L/r^(s+m*(3*n)) := by rw [← mul_div_assoc, div_div, ← pow_mul, ← pow_add]
      _ ≤ K/r^(s+m*(3*n)) :=
        div_le_div_of_nonneg_right hCLK (pow_nonneg hr.le _)
      _ ≤ _ := div_le_div_of_nonneg_left (zero_le_one.trans hK) (pow_pos hr _)
        (hPow (le_max_left _ _))
  have hLegPrice : C/((r^m)^4*r^9) ≤ K/r^p := by
    calc
      _ = C/r^(m*4+9) := by rw [← pow_mul, ← pow_add]
      _ ≤ K/r^(m*4+9) := div_le_div_of_nonneg_right hCK (pow_nonneg hr.le _)
      _ ≤ _ := div_le_div_of_nonneg_left (zero_le_one.trans hK) (pow_pos hr _)
        (hPow (le_max_right _ _))
  have hErrorPrice : C*(L/r^s)*r^m ≤ K*r^d := by
    have hMeshPow : r^m = r^s * r^(d+9) := by
      simpa only [m, Nat.add_assoc] using (pow_add r s (d+9))
    calc
      _ = C*L*r^(d+9) := by
        rw [hMeshPow, ← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hr.ne')]
      _ ≤ K*r^(d+9) := mul_le_mul_of_nonneg_right hCLK (pow_nonneg hr.le _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (hPow (by omega)) (zero_le_one.trans hK)
  intro u hu v
  obtain ⟨hv, _, hvSupport⟩ := hTrial (r^8) ha.1 u hu
  have hvAnnulus (k : Shell n) (hk : v k ≠ 0) (j : Fin n) :
      ‖k j‖ ∈ Icc (2*r^9) (r^8*R) :=
    ⟨hLower.trans (hvSupport k hk j).1, (hvSupport k hk j).2⟩
  obtain ⟨hvSize, hvLip⟩ := hLip (r^8) ha u hu
  rw [hLipScale] at hvSize hvLip
  obtain ⟨ι, hι, b, g, hCoeff, hLeg, hNorm, hSupport, hError⟩ :=
    hSep hFloor hMesh hUpperUnit (div_nonneg hL (pow_nonneg hr.le _))
      hv hvSize hvLip hvAnnulus
  refine ⟨hv, ι, hι, b, g, hCoeff.trans hCoeffPrice,
    fun i l => (hLeg i l).mono hLegPrice, fun i l => (hNorm i l).trans hCK, ?_,
    hError.trans hErrorPrice⟩
  intro i l q hq
  exact ⟨(hSupport i l q hq).1, (hSupport i l q hq).2.trans hUpper⟩

end QG.Scalar.Scattering
