import QG.Scalar.Scattering.Collision.Occupation.AddedMarkFixedSpectator

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Boson.Removal

variable {c : Constants} {x : Realized c}

private theorem modes_integral_split {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [SFinite μ]
    {n : ℕ} {f : Modes n × Z → ℂ} (hf : Integrable f ((dm n).prod μ)) :
    (∫ z, f z ∂(dm n).prod μ) = ∑ b : Spins n,
      ∫ k : Shell n, ∫ z, f ((k, b), z) ∂μ := by
  let V := (volume : Measure (Shell n))
  let B := (Measure.count : Measure (Spins n))
  let e : (Spins n × (Shell n × Z)) ≃ᵐ (Modes n × Z) :=
    (MeasurableEquiv.prodAssoc.symm).trans ((MeasurableEquiv.prodComm).prodCongr (MeasurableEquiv.refl Z))
  have he : MeasurePreserving e (B.prod (V.prod μ)) ((dm n).prod μ) :=
    (Measure.measurePreserving_swap.prod (MeasurePreserving.id μ)).comp
      (measurePreserving_prodAssoc B V μ).symm
  have hfe := (he.integrable_comp hf.aestronglyMeasurable).mpr hf
  rw [← he.integral_comp' f]
  change (∫ x, (f ∘ e) x ∂B.prod (V.prod μ)) = _
  rw [integral_prod _ hfe, integral_count]
  have hi := (integrable_prod_iff hfe.aestronglyMeasurable).mp hfe
  apply Finset.sum_congr rfl
  intro b _
  have hb := Measure.ae_count_iff.mp hi.1 b
  exact integral_prod _ hb

private theorem lift_prefactor_le (n : ℕ) :
    Real.sqrt (((2+n).factorial : ℝ) * (3+n).factorial) /
        (n.factorial * Real.sqrt ((2:ℕ).factorial * (3:ℕ).factorial : ℝ)) ≤
      Real.sqrt (((2+n).factorial : ℝ) / n.factorial) *
        Real.sqrt (((3+n).factorial : ℝ) / n.factorial) := by
  have hn : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity), div_mul_div_comm,
    ← Real.sqrt_mul (by positivity : 0 ≤ ((2+n).factorial : ℝ))]
  have hh : Real.sqrt (n.factorial : ℝ) * Real.sqrt (n.factorial : ℝ) = n.factorial := by
    rw [← pow_two, Real.sq_sqrt hn.le]
  rw [hh]
  apply div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hn
  nth_rw 1 [← mul_one (n.factorial : ℝ)]
  gcongr
  norm_num [Nat.factorial]

private theorem removal_sqrt_mul_le {A C F D U : ℝ} (hF : 0 ≤ F) (hC : 0 ≤ C)
    (hD : 0 ≤ D) (hU : 0 ≤ U) (h : F * A ≤ D^2 * U^2) :
    Real.sqrt F * Real.sqrt (C * A) ≤ Real.sqrt C * D * U := by
  calc
    _ = Real.sqrt C * Real.sqrt (F * A) := by
      rw [Real.sqrt_mul hC, Real.sqrt_mul hF]
      ring
    _ ≤ Real.sqrt C * Real.sqrt (D^2 * U^2) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg D), Real.sqrt_sq hD, Real.sqrt_sq hU, mul_assoc]

/-- The exact added marked kernel with the original marked entry removed. -/
def addedMarkKernel (A : CollisionData) (c : Constants) : KernelRS 2 3 :=
  fun p q i j => marked A c true p q i j - marked A c false p q i j

def addedMarkPacketEntry (A : CollisionData) {n : ℕ} (u v : x.H.E)
    (i : Spins 2) (j : Spins 3) (z : Modes n × (Shell 2 × Shell 3)) : ℂ :=
  conj (spectator x v z.1.1 z.1.2 z.2.2 j) * addedMarkKernel A c z.2.1 z.2.2 i j *
    spectator x u z.1.1 z.1.2 z.2.1 i

theorem addedMarkPacketEntry_eq_sum (A : CollisionData) {n : ℕ} (u v : x.H.E)
    (i : Spins 2) (j : Spins 3) (z : Modes n × (Shell 2 × Shell 3)) :
    addedMarkPacketEntry A u v i j z = ∑ a, addedMarkPacketSlot A u v a i j z := by
  simp only [addedMarkPacketEntry, addedMarkPacketSlot, addedMarkKernel,
    marked_true_sub_false_eq_sum_addedMarkSlot, Finset.mul_sum, Finset.sum_mul]

/-- The canonical added block has an absolutely integrable spectator
pairing and the same energy and occupation powers as the original mark. -/
theorem exists_addedMark_fixed_spectator_bound (p : Packets x) (A : CollisionData)
    (hA : A.Rs ≤ 1/2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (M : BlockLaw), M 2 3 = addedMarkKernel A c →
      ∀ (n : ℕ) (u v : x.H.E) (D : ℝ), 0 ≤ D →
        boundedEnergy x D u → boundedEnergy x D v →
        (∀ i j, Integrable (addedMarkPacketEntry A (n := n) u v i j)
          ((dm n).prod (p.measure 2 3))) ∧
        ‖lifted p M 2 3 n u v‖ ≤ K * D^2 * Real.sqrt ((n+1 : ℕ) : ℝ) *
          ‖x.F.number.P {((2+n : ℕ) : ℝ)} u‖ * ‖x.F.number.P {((3+n : ℕ) : ℝ)} v‖ := by
  obtain ⟨C, hC, hL⟩ := exists_normalizedAddedMark_all_slot_cartesian_left_bound A c hA
  obtain ⟨E, hE, hR⟩ := exists_marked_chart_all_slot_cartesian_right c
  let B := Real.sqrt C.toReal * Real.sqrt E.toReal
  let K := ((Fintype.card (Spins 2) : ℝ) * Fintype.card (Spins 3)) * (3 * B)
  refine ⟨K, by unfold K B; positivity, ?_⟩
  intro M hM n u v D hD hu hv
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
    obtain ⟨hi, h⟩ := energyNormalized_addedMark_packet_slot_bound A hA u v hD hu hv
      i j a hC hE (hL a i j) (hR a)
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
    addedMarkPacketEntry A (n := n) u v i j z ∂μ‖ ≤ K * D^2 * T * U * V
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hη]
  calc
    _ ≤ η * ∑ i : Spins 2, ∑ j : Spins 3, ‖∫ z,
        addedMarkPacketEntry A (n := n) u v i j z ∂μ‖ := by
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) hη
      exact Finset.sum_le_sum fun i _ => norm_sum_le _ _
    _ ≤ ∑ _i : Spins 2, ∑ _j : Spins 3, 3 * S := by
      simp only [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hentry i j).2
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; unfold S K; ring

end QG.Scalar.Scattering
