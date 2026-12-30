import QG.Scalar.Scattering.Collision.Generators.OrdinarySpectatorBound
import QG.Scalar.Scattering.Collision.Generators.LiftSymmetry

/-! Factorial compensation for the actual spectator sum in the ordinary lift. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal
namespace QG.Scalar.Scattering
open ScalarModel Boson.Removal

variable {c : Constants} {x : Realized c} {r s : ℕ}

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

private theorem lift_prefactor_le (r s n : ℕ) :
    Real.sqrt (((r+n).factorial : ℝ) * (s+n).factorial) /
        (n.factorial * Real.sqrt (r.factorial * s.factorial : ℝ)) ≤
      Real.sqrt (((r+n).factorial : ℝ) / n.factorial) *
        Real.sqrt (((s+n).factorial : ℝ) / n.factorial) := by
  have hn : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity), div_mul_div_comm,
    ← Real.sqrt_mul (by positivity : 0 ≤ ((r+n).factorial : ℝ))]
  have hh : Real.sqrt (n.factorial : ℝ) * Real.sqrt (n.factorial : ℝ) = n.factorial := by
    rw [← pow_two, Real.sq_sqrt hn.le]
  rw [hh]
  apply div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hn
  nth_rw 1 [← mul_one (n.factorial : ℝ)]
  have hf (k : ℕ) : 1 ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hroot : 1 ≤ Real.sqrt (r.factorial * s.factorial : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le (hf _) (hf _))
  exact mul_le_mul_of_nonneg_left hroot hn.le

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


theorem lifted_le_of_activeWeightedMarginals (p : Packets x) (hr : 2 ≤ r) (hs : 2 ≤ s)
    (M : BlockLaw) (K : KernelRS r s) (n : ℕ) (u v : x.H.E)
    {D : ℝ} (hD : 0 ≤ D) (hu : boundedEnergy x D u) (hv : boundedEnergy x D v)
    (hK : ∀ i j, Measurable (fun z : Shell r × Shell s => K z.1 z.2 i j))
    (hMK : ∀ i j, ∀ᵐ z ∂p.measure r s, M r s z.1 z.2 i j =
      K z.1 z.2 i j * (Real.sqrt (activeEnergyProduct z.1) * Real.sqrt (activeEnergyProduct z.2) : ℝ))
    (θ : Shell r × Shell s → ℝ) (hθ : Measurable θ) (hθ₀ : ∀ z, 0 < θ z)
    {C E : ℝ≥0∞} (hC : C ≠ ⊤) (hE : E ≠ ⊤) (hdom : ∀ i j, ActiveWeightedMarginals p K i j θ C E) :
    ‖lifted p M r s n u v‖ ≤
      ((Fintype.card (Spins r) : ℝ) * Fintype.card (Spins s)) *
      (Real.sqrt C.toReal * Real.sqrt E.toReal * Real.sqrt (D^(r+s))) *
      ‖x.F.number.P {((r+n : ℕ) : ℝ)} u‖ * ‖x.F.number.P {((s+n : ℕ) : ℝ)} v‖ := by
  let ρ := p.measure r s
  have : SigmaFinite ρ := conservation_sigmaFinite (p.coarea r s hr hs)
  let μ := (dm n).prod ρ
  let F₁ := ((r+n).factorial : ℝ) / n.factorial
  let F₂ := ((s+n).factorial : ℝ) / n.factorial
  let a := Real.sqrt (((r+n).factorial : ℝ) * (s+n).factorial) /
    (n.factorial * Real.sqrt (r.factorial * s.factorial : ℝ))
  let U := ‖x.F.number.P {((r+n : ℕ) : ℝ)} u‖
  let V := ‖x.F.number.P {((s+n : ℕ) : ℝ)} v‖
  let S := Real.sqrt C.toReal * Real.sqrt E.toReal * Real.sqrt (D^(r+s)) * U * V
  have ha : 0 ≤ a := by unfold a; positivity
  have hentry (i : Spins r) (j : Spins s) :
      Integrable (ordinaryPacketEntry (M r s) (n := n) u v i j) μ ∧
      a * ‖∫ z, ordinaryPacketEntry (M r s) (n := n) u v i j z ∂μ‖ ≤ S := by
    obtain ⟨hi, h⟩ := activeWeighted_packetEntry_bound p hr hs (M r s) K u v hD hu hv i j
      (hK i j) (hMK i j) θ hθ hθ₀ hC hE (hdom i j)
    refine ⟨hi, ?_⟩
    let L := ∫ z, ‖activeEnergyWave c (x.F.wave (r+n) u) z‖^2 ∂(dm n).prod (dm r)
    let R := ∫ z, ‖activeEnergyWave c (x.F.wave (s+n) v) z‖^2 ∂(dm n).prod (dm s)
    have hL : F₁ * L ≤ (Real.sqrt (D^r))^2 * U^2 := by
      rw [Real.sq_sqrt (pow_nonneg hD _)]
      simpa only [F₁, L, U, sectorInner_projected] using activeEnergyWave_sq_bound (r := r) (n := n) u hD hu
    have hR : F₂ * R ≤ (Real.sqrt (D^s))^2 * V^2 := by
      rw [Real.sq_sqrt (pow_nonneg hD _)]
      simpa only [F₂, R, V, sectorInner_projected] using activeEnergyWave_sq_bound (r := s) (n := n) v hD hv
    have hleft := removal_sqrt_mul_le (C := C.toReal)
      (by unfold F₁; positivity) ENNReal.toReal_nonneg (Real.sqrt_nonneg (D^r))
      (by unfold U; positivity) hL
    have hright := removal_sqrt_mul_le (C := E.toReal)
      (by unfold F₂; positivity) ENNReal.toReal_nonneg (Real.sqrt_nonneg (D^s))
      (by unfold V; positivity) hR
    calc
      _ ≤ (Real.sqrt F₁ * Real.sqrt F₂) * (Real.sqrt (C.toReal * L) * Real.sqrt (E.toReal * R)) :=
        mul_le_mul (lift_prefactor_le r s n) h (by positivity) (by positivity)
      _ = (Real.sqrt F₁ * Real.sqrt (C.toReal * L)) * (Real.sqrt F₂ * Real.sqrt (E.toReal * R)) := by ring
      _ ≤ (Real.sqrt C.toReal * Real.sqrt (D^r) * U) * (Real.sqrt E.toReal * Real.sqrt (D^s) * V) :=
        mul_le_mul hleft hright (by positivity) (by unfold U; positivity)
      _ = S := by unfold S; rw [pow_add, Real.sqrt_mul (pow_nonneg hD _)]; ring
  let f (z : Modes n × (Shell r × Shell s)) :=
    ∑ i : Spins r, ∑ j : Spins s, ordinaryPacketEntry (M r s) (n := n) u v i j z
  have hf : Integrable f μ :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hentry i j).1
  have hsum :
      (∑ b : Spins n, ∫ k, ∫ z, contraction (M r s)
          (spectator x u k b) (spectator x v k b) z ∂p.measure r s) =
        ∑ i : Spins r, ∑ j : Spins s, ∫ z, ordinaryPacketEntry (M r s) (n := n) u v i j z ∂μ := by
    change (∑ b : Spins n, ∫ k : Shell n, ∫ z, f ((k, b), z) ∂ρ) = _
    rw [← modes_integral_split hf]
    exact (integral_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => (hentry i j).1).trans
        (Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => (hentry i j).1)
  rw [lifted, ite_eq_left ⟨hr, hs⟩, hsum]
  change ‖(a : ℂ) * ∑ i : Spins r, ∑ j : Spins s, ∫ z,
    ordinaryPacketEntry (M r s) (n := n) u v i j z ∂μ‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha]
  calc
    _ ≤ a * ∑ i : Spins r, ∑ j : Spins s, ‖∫ z, ordinaryPacketEntry (M r s) (n := n) u v i j z ∂μ‖ := by
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) ha
      exact Finset.sum_le_sum fun _ _ => norm_sum_le _ _
    _ ≤ ∑ _i : Spins r, ∑ _j : Spins s, S := by
      simp only [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hentry i j).2
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; unfold S U V; ring

end QG.Scalar.Scattering
