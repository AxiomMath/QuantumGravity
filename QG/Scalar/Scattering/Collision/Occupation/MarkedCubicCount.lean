import QG.Scalar.Scattering.Collision.Occupation.MarkedBandSpectator
import QG.Scalar.Scattering.Collision.Generators.FullDegreePrice

/-! The marked small-energy row contributes one power beyond the two hard wave factors. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Boson.Removal

open private modes_integral_split lift_prefactor_le removal_sqrt_mul_le from
  QG.Scalar.Scattering.Collision.Occupation.OriginalMarkFixedBound
open private originalMarkBlock_liftIntegrable from QG.Scalar.Scattering.Collision.Generators.AdjustedCollisionBlocks

variable {c : Constants} {x : Realized c}

private theorem marked_band_sqrt_product {D W : ℝ} (hD : 0 ≤ D) (hW : 0 ≤ W)
    (C E : ℝ≥0∞) (b : ℕ) :
    Real.sqrt (C * ENNReal.ofReal (D^2 * W^(2*b))).toReal * Real.sqrt E.toReal =
      (Real.sqrt C.toReal * Real.sqrt E.toReal) * (D * W^b) := by
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), Real.sqrt_mul ENNReal.toReal_nonneg,
    Real.sqrt_mul (sq_nonneg D), Real.sqrt_sq hD, mul_comm 2 b, pow_mul, Real.sqrt_sq (pow_nonneg hW b)]
  ring

theorem exists_originalMark_fixed_spectator_cubic (p : Packets x) (A : CollisionData)
    (hA : A.ratio = ratio) :
    ∃ δ > (0 : ℝ), ∃ K : ℝ, 0 ≤ K ∧ ∃ b : ℕ, ∀ (M : BlockLaw), M 2 3 = marked A c false →
      ∀ (n : ℕ) (u v : x.H.E) (D : ℝ), D ∈ Ioc (0 : ℝ) δ →
        boundedEnergy x D u → boundedEnergy x D v →
        ‖lifted p M 2 3 n u v‖ ≤ (K * (D^3 * (1 + |Real.log D|)^b)) * Real.sqrt ((n+1 : ℕ) : ℝ) *
          ‖x.F.number.P {((2+n : ℕ) : ℝ)} u‖ * ‖x.F.number.P {((3+n : ℕ) : ℝ)} v‖ := by
  obtain ⟨δ, hδ, C₀, hC₀, b, hL⟩ := exists_originalMark_exact_left_band A c hA
  obtain ⟨_, E, _, hE, hR⟩ := exists_originalMark_all_slot_cartesian_marginal_bounds A c hA
  let B₀ := Real.sqrt C₀.toReal * Real.sqrt E.toReal
  let K := ((Fintype.card (Spins 2) : ℝ) * Fintype.card (Spins 3)) * B₀
  refine ⟨δ, hδ, K, by unfold K B₀; positivity, b, ?_⟩
  intro M hM n u v D hBand hu hv
  have hD := hBand.1.le
  let W := 1 + |Real.log D|
  have hW : 0 ≤ W := by unfold W; positivity
  let C := C₀ * ENNReal.ofReal (D^2 * W^(2*b))
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top hC₀ ENNReal.ofReal_ne_top
  let B := Real.sqrt C.toReal * Real.sqrt E.toReal
  have hB : B = B₀ * (D * W^b) := marked_band_sqrt_product hD hW C₀ E b
  let ρ := conservingMeasure 2 3
  have : SigmaFinite ρ := conservation_sigmaFinite (conservingMeasure_spec 2 3)
  have hp : p.measure 2 3 = ρ := conservation_unique (p.coarea 2 3 (by decide) (by decide))
    (conservingMeasure_spec 2 3)
  let μ := (dm n).prod ρ
  let F₂ := ((2+n).factorial : ℝ) / n.factorial
  let F₃ := ((3+n).factorial : ℝ) / n.factorial
  let a := Real.sqrt (((2+n).factorial : ℝ) * (3+n).factorial) /
    (n.factorial * Real.sqrt ((2:ℕ).factorial * (3:ℕ).factorial : ℝ))
  let T := Real.sqrt ((n+1 : ℕ) : ℝ)
  let U := ‖x.F.number.P {((2+n : ℕ) : ℝ)} u‖
  let V := ‖x.F.number.P {((3+n : ℕ) : ℝ)} v‖
  let S := B * D^2 * T * U * V
  have ha : 0 ≤ a := by unfold a; positivity
  have hS : 0 ≤ S := by unfold S B T U V; positivity
  have hentry (i : Spins 2) (j : Spins 3) :
      Integrable (originalMarkPacketEntry A (n := n) u v i j) μ ∧
      a * ‖∫ z, originalMarkPacketEntry A (n := n) u v i j z ∂μ‖ ≤ S := by
    obtain hz | ⟨slot, I, J, hb⟩ := marked_false_eq_zero_or_originalMark A c i j
    · have heq : originalMarkPacketEntry A (n := n) u v i j = 0 := by
        funext z
        simp [originalMarkPacketEntry, hz]
      simp [heq, hS]
    · let σ := markedOutputPermutation slot
      obtain ⟨hi, h⟩ := energyNormalized_entry_bound_band A u v hD hu hv i j slot I J hb hC hE
        (hL D hBand slot I J) (hR slot).2
      refine ⟨hi, ?_⟩
      let L := ∫ z, ‖hardEnergyWave c 0 1 (x.F.wave (2+n) u) z‖^2 ∂(dm n).prod (dm 2)
      let R := ∫ z, ‖hardEnergyWave c (σ 0) (σ 1) (x.F.wave (3+n) v) z‖^2 ∂(dm n).prod (dm 3)
      have h2 : F₂ * L ≤ D^2 * U^2 := by
        have hw := hardEnergyWave_pair_sq_bound n u hD hu
        rw [sectorInner_projected] at hw
        exact hw
      have h3 : F₃ * R ≤ D^2 * (T * V)^2 := by
        have hw := hardEnergyWave_triple_sq_bound n v hD hv σ
        rw [sectorInner_projected] at hw
        convert hw using 1
        symm
        rw [mul_pow, show T^2 = (((n+1 : ℕ) : ℝ)) from Real.sq_sqrt (by positivity)]
        ring
      have hleft := removal_sqrt_mul_le (F := F₂) (C := C.toReal)
        (by unfold F₂; positivity) ENNReal.toReal_nonneg hD (by unfold U; positivity) h2
      have hright := removal_sqrt_mul_le (F := F₃) (C := E.toReal)
        (by unfold F₃; positivity) ENNReal.toReal_nonneg hD (by unfold T V; positivity) h3
      calc
        _ ≤ (Real.sqrt F₂ * Real.sqrt F₃) * (Real.sqrt (C.toReal * L) * Real.sqrt (E.toReal * R)) :=
          mul_le_mul (lift_prefactor_le n) h (by positivity) (by positivity)
        _ = (Real.sqrt F₂ * Real.sqrt (C.toReal * L)) *
            (Real.sqrt F₃ * Real.sqrt (E.toReal * R)) := by ring
        _ ≤ (Real.sqrt C.toReal * D * U) * (Real.sqrt E.toReal * D * (T * V)) :=
          mul_le_mul hleft hright (by positivity) (by unfold U; positivity)
        _ = S := by unfold S B; ring
  let f (z : Modes n × (Shell 2 × Shell 3)) :=
    ∑ i : Spins 2, ∑ j : Spins 3, originalMarkPacketEntry A (n := n) u v i j z
  have hf : Integrable f μ :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hentry i j).1
  have hsum :
      (∑ b : Spins n, ∫ k, ∫ z, contraction (M 2 3)
          (spectator x u k b) (spectator x v k b) z ∂p.measure 2 3) =
        ∑ i : Spins 2, ∑ j : Spins 3, ∫ z, originalMarkPacketEntry A (n := n) u v i j z ∂μ := by
    rw [hp, hM]
    change (∑ b : Spins n, ∫ k : Shell n, ∫ z, f ((k, b), z) ∂ρ) = _
    rw [← modes_integral_split hf]
    exact (integral_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => (hentry i j).1).trans
        (Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => (hentry i j).1)
  rw [lifted, ite_eq_left (by decide : 2 ≤ 2 ∧ 2 ≤ 3), hsum]
  change ‖(a : ℂ) * ∑ i : Spins 2, ∑ j : Spins 3, ∫ z,
    originalMarkPacketEntry A (n := n) u v i j z ∂μ‖ ≤ (K * (D^3 * (1 + |Real.log D|)^b)) * T * U * V
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha]
  calc
    _ ≤ a * ∑ i : Spins 2, ∑ j : Spins 3, ‖∫ z, originalMarkPacketEntry A (n := n) u v i j z ∂μ‖ := by
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) ha
      exact Finset.sum_le_sum fun _ _ => norm_sum_le _ _
    _ ≤ ∑ _i : Spins 2, ∑ _j : Spins 3, S := by
      simp only [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hentry i j).2
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; unfold S K; dsimp only [W] at hB; rw [hB]; ring

theorem exists_addedMark_fixed_spectator_cubic (p : Packets x) (A : CollisionData)
    (hA : A.Rs ≤ 1/2) :
    ∃ δ > (0 : ℝ), ∃ K : ℝ, 0 ≤ K ∧ ∃ b : ℕ, ∀ (M : BlockLaw), M 2 3 = addedMarkKernel A c →
      ∀ (n : ℕ) (u v : x.H.E) (D : ℝ), D ∈ Ioc (0 : ℝ) δ →
        boundedEnergy x D u → boundedEnergy x D v →
        (∀ i j, Integrable (addedMarkPacketEntry A (n := n) u v i j)
          ((dm n).prod (p.measure 2 3))) ∧
        ‖lifted p M 2 3 n u v‖ ≤ (K * (D^3 * (1 + |Real.log D|)^b)) * Real.sqrt ((n+1 : ℕ) : ℝ) *
          ‖x.F.number.P {((2+n : ℕ) : ℝ)} u‖ * ‖x.F.number.P {((3+n : ℕ) : ℝ)} v‖ := by
  obtain ⟨δ, hδ, C₀, hC₀, b, hL⟩ := exists_addedMark_exact_left_band A c hA
  obtain ⟨E, hE, hR⟩ := exists_marked_chart_all_slot_cartesian_right c
  let B₀ := Real.sqrt C₀.toReal * Real.sqrt E.toReal
  let K := ((Fintype.card (Spins 2) : ℝ) * Fintype.card (Spins 3)) * (3 * B₀)
  refine ⟨δ, hδ, K, by unfold K B₀; positivity, b, ?_⟩
  intro M hM n u v D hBand hu hv
  have hD := hBand.1.le
  let W := 1 + |Real.log D|
  have hW : 0 ≤ W := by unfold W; positivity
  let C := C₀ * ENNReal.ofReal (D^2 * W^(2*b))
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top hC₀ ENNReal.ofReal_ne_top
  let B := Real.sqrt C.toReal * Real.sqrt E.toReal
  have hB : B = B₀ * (D * W^b) := marked_band_sqrt_product hD hW C₀ E b
  let ρ := conservingMeasure 2 3
  have : SigmaFinite ρ := conservation_sigmaFinite (conservingMeasure_spec 2 3)
  have hp : p.measure 2 3 = ρ := conservation_unique (p.coarea 2 3 (by decide) (by decide))
    (conservingMeasure_spec 2 3)
  let μ := (dm n).prod ρ
  let F₂ := ((2+n).factorial : ℝ) / n.factorial
  let F₃ := ((3+n).factorial : ℝ) / n.factorial
  let η := Real.sqrt (((2+n).factorial : ℝ) * (3+n).factorial) /
    (n.factorial * Real.sqrt ((2:ℕ).factorial * (3:ℕ).factorial : ℝ))
  let T := Real.sqrt ((n+1 : ℕ) : ℝ)
  let U := ‖x.F.number.P {((2+n : ℕ) : ℝ)} u‖
  let V := ‖x.F.number.P {((3+n : ℕ) : ℝ)} v‖
  let S := B * D^2 * T * U * V
  have hη : 0 ≤ η := by unfold η; positivity
  have hslot (i : Spins 2) (j : Spins 3) (a : Fin 3) :
      Integrable (addedMarkPacketSlot A (n := n) u v a i j) μ ∧
      η * ‖∫ z, addedMarkPacketSlot A (n := n) u v a i j z ∂μ‖ ≤ S := by
    let σ := markedOutputPermutation a
    obtain ⟨hi, h⟩ := energyNormalized_addedMark_packet_slot_bound_band A hA u v hD hu hv
      i j a hC hE (hL D hBand a i j) (hR a)
    refine ⟨hi, ?_⟩
    let L := ∫ z, ‖hardEnergyWave c 0 1 (x.F.wave (2+n) u) z‖^2 ∂(dm n).prod (dm 2)
    let R := ∫ z, ‖hardEnergyWave c (σ 0) (σ 1) (x.F.wave (3+n) v) z‖^2 ∂(dm n).prod (dm 3)
    have h2 : F₂ * L ≤ D^2 * U^2 := by
      have hw := hardEnergyWave_pair_sq_bound n u hD hu
      rw [sectorInner_projected] at hw
      exact hw
    have h3 : F₃ * R ≤ D^2 * (T * V)^2 := by
      have hw := hardEnergyWave_triple_sq_bound n v hD hv σ
      rw [sectorInner_projected] at hw
      convert hw using 1
      symm
      rw [mul_pow, show T^2 = (((n+1 : ℕ) : ℝ)) from Real.sq_sqrt (by positivity)]
      ring
    have hleft := removal_sqrt_mul_le (F := F₂) (C := C.toReal)
      (by unfold F₂; positivity) ENNReal.toReal_nonneg hD (by unfold U; positivity) h2
    have hright := removal_sqrt_mul_le (F := F₃) (C := E.toReal)
      (by unfold F₃; positivity) ENNReal.toReal_nonneg hD (by unfold T V; positivity) h3
    calc
      _ ≤ (Real.sqrt F₂ * Real.sqrt F₃) * (Real.sqrt (C.toReal * L) * Real.sqrt (E.toReal * R)) :=
        mul_le_mul (lift_prefactor_le n) h (by positivity) (by positivity)
      _ = (Real.sqrt F₂ * Real.sqrt (C.toReal * L)) *
          (Real.sqrt F₃ * Real.sqrt (E.toReal * R)) := by ring
      _ ≤ (Real.sqrt C.toReal * D * U) * (Real.sqrt E.toReal * D * (T * V)) :=
        mul_le_mul hleft hright (by positivity) (by unfold U; positivity)
      _ = S := by unfold S B; ring
  have hentry (i : Spins 2) (j : Spins 3) :
      Integrable (addedMarkPacketEntry A (n := n) u v i j) μ ∧
      η * ‖∫ z, addedMarkPacketEntry A (n := n) u v i j z ∂μ‖ ≤ 3 * S := by
    have he : addedMarkPacketEntry A (n := n) u v i j =
        fun z => ∑ a, addedMarkPacketSlot A (n := n) u v a i j z :=
      funext (addedMarkPacketEntry_eq_sum A u v i j)
    rw [he]
    refine ⟨integrable_finsetSum _ (fun a _ => (hslot i j a).1), ?_⟩
    rw [integral_finsetSum _ (fun a _ => (hslot i j a).1)]
    calc
      _ ≤ η * ∑ a, ‖∫ z, addedMarkPacketSlot A (n := n) u v a i j z ∂μ‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) hη
      _ ≤ ∑ _a : Fin 3, S := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun a _ => (hslot i j a).2
      _ = _ := by simp [nsmul_eq_mul]
  refine ⟨by rw [hp]; exact fun i j => (hentry i j).1, ?_⟩
  let f (z : Modes n × (Shell 2 × Shell 3)) :=
    ∑ i : Spins 2, ∑ j : Spins 3, addedMarkPacketEntry A (n := n) u v i j z
  have hf : Integrable f μ :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hentry i j).1
  have hsum : (∑ b : Spins n, ∫ k, ∫ z, contraction (M 2 3)
          (spectator x u k b) (spectator x v k b) z ∂p.measure 2 3) =
      ∑ i : Spins 2, ∑ j : Spins 3, ∫ z, addedMarkPacketEntry A (n := n) u v i j z ∂μ := by
    rw [hp, hM]
    change (∑ b : Spins n, ∫ k : Shell n, ∫ z, f ((k, b), z) ∂ρ) = _
    rw [← modes_integral_split hf]
    exact (integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hentry i j).1).trans
        (Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => (hentry i j).1)
  rw [lifted, ite_eq_left (by decide : 2 ≤ 2 ∧ 2 ≤ 3), hsum]
  change ‖(η : ℂ) * ∑ i : Spins 2, ∑ j : Spins 3, ∫ z,
    addedMarkPacketEntry A (n := n) u v i j z ∂μ‖ ≤ (K * (D^3 * (1 + |Real.log D|)^b)) * T * U * V
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hη]
  calc
    _ ≤ η * ∑ i : Spins 2, ∑ j : Spins 3, ‖∫ z,
        addedMarkPacketEntry A (n := n) u v i j z ∂μ‖ := by
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) hη
      exact Finset.sum_le_sum fun i _ => norm_sum_le _ _
    _ ≤ ∑ _i : Spins 2, ∑ _j : Spins 3, 3 * S := by
      simp only [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hentry i j).2
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; unfold S K; dsimp only [W] at hB; rw [hB]; ring

theorem cubicMarkedCountBound (p : Packets x) (A : CollisionData)
    (hratio : A.ratio = ratio) (hRs : A.Rs ≤ 1/2) : CubicMarkedCountBound p A := by
  obtain ⟨δ, hδ, K, hK, b, hOriginal⟩ := exists_originalMark_fixed_spectator_cubic p A hratio
  obtain ⟨ε, hε, L, hL, j, hAdded⟩ := exists_addedMark_fixed_spectator_cubic p A hRs
  refine ⟨min δ ε, lt_min hδ hε, 2*(K+L), by positivity, b+j, ?_⟩
  intro D hBand
  let W := 1 + |Real.log D|
  have hW : 1 ≤ W := le_add_of_nonneg_right (abs_nonneg _)
  have hzero (r s : ℕ) (h23 : (r, s) ≠ (2, 3)) (h32 : (r, s) ≠ (3, 2)) :
      originalMarkBlock A c r s = 0 := by simp [originalMarkBlock, h23, h32]
  have h₁ := markedAdjoint_count_bound_at p (originalMarkBlock A c)
    (symmetric_originalMarkBlock A c) hzero (D := D) (B := K * (D^3 * W^b))
    (by unfold W; positivity [hBand.1]) (fun n u v hu hv => by
      rw [max_eq_left hBand.1.le] at hu hv
      exact hOriginal _ (originalMarkBlock_two_three A c) n u v D
        ⟨hBand.1, hBand.2.trans (min_le_left _ _)⟩ hu hv)
  have h₂ := markedAdjoint_count_bound_at p (addedMarkBlock A c)
    (symmetric_addedMarkBlock A c) (addedMarkBlock_eq_zero A c) (D := D) (B := L * (D^3 * W^j))
    (by unfold W; positivity [hBand.1]) (fun n u v hu hv => by
      rw [max_eq_left hBand.1.le] at hu hv
      exact (hAdded _ (addedMarkBlock_two_three A c) n u v D
        ⟨hBand.1, hBand.2.trans (min_le_right _ _)⟩ hu hv).2)
  have h := collisionLiftBoundAt_add (originalMarkBlock_liftIntegrable p A hratio)
    (addedMarkBlock_lift_integrable p A hRs) h₁ h₂
  have hD : 0 ≤ D^3 := pow_nonneg hBand.1.le _
  have hprice : 2*(K*(D^3*W^b)) + 2*(L*(D^3*W^j)) ≤ 2*(K+L)*(D^3*W^(b+j)) := by
    rw [mul_add 2 K L, add_mul]
    simp only [mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hW (Nat.le_add_right b j)) hD) hK) (by norm_num))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hW (Nat.le_add_left j b)) hD) hL) (by norm_num))
  intro N u v hu hv hN
  exact (h N u v hu hv hN).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hprice (by positivity)) (norm_nonneg _)) (norm_nonneg _))


end QG.Scalar.Scattering
