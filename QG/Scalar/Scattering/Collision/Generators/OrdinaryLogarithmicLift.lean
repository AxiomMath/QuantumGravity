import QG.Scalar.Scattering.Collision.Generators.OrdinaryDerivativeBand
import QG.Scalar.Scattering.Collision.Generators.OrdinaryArityMassBudget
import QG.Scalar.Scattering.Collision.Generators.OrdinaryBandSum
import QG.Scalar.Scattering.Collision.Generators.OrdinaryLiftDifferentiation

/-! The differentiated ordinary lift and its degree reserve on lab-energy bands. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c}

private theorem liftElement_activeEnergyCut (p : Packets x) (M : BlockLaw) (N : ℕ)
    (u v : x.H.E) {D : ℝ} (hu : boundedEnergy x D u) :
    liftElement p (activeEnergyCut D M) N u v = liftElement p M N u v := by
  unfold liftElement
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
    Finset.sum_congr rfl (fun n _ => ?_)))
  by_cases h : 2 ≤ a-n ∧ 2 ≤ b-n
  · exact lifted_activeEnergyCut p M h.1 h.2 u v hu
  · simp only [lifted, ite_eq_right h]

private theorem hasDerivAt_cut_ordinaryContraction (A : CollisionData)
    {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (d k : ℕ) (D : ℝ)
    (u : Sector r) (v : Sector s) (z : Shell r × Shell s) (t : ℝ) :
    HasDerivAt (fun y => contraction (activeEnergyCut D (ordinaryScaleDerivative c A d k y) r s) u v z)
      (contraction (activeEnergyCut D (ordinaryScaleDerivative c A d (k+1) t) r s) u v z) t := by
  by_cases h : (total z.1).1 ≤ D
  · simpa only [contraction, activeEnergyCut, ite_eq_left h] using
      hasDerivAt_contraction_ordinaryScaleDerivative A c hr hs d k u v z t
  · simpa [contraction, activeEnergyCut, h] using hasDerivAt_const t (0 : ℂ)

private theorem ordinaryScaleDerivative_degree_ne (A : CollisionData) (d j : ℕ)
    (t : ℝ) {r s : ℕ} (h : r+s ≠ d) :
    ordinaryScaleDerivative c A d j t r s = 0 := by
  funext q₁ q₂ i k
  simp [ordinaryScaleDerivative, ordinaryScale, h]

/-- For a fixed smooth cutoff, positive antitone ceilings below arbitrary
caps give the derivatives through order `d` and the exact numerical reserve
in the ordinary part of the collision ceiling contract. -/
theorem exists_ordinary_logarithmic_lift (A : CollisionData) (cap : ℕ → ℝ)
    (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (A' : CollisionData), A'.χ = A.χ → (∀ d, A'.R d ≤ R d) →
        ∀ {c : Constants} {x : Realized c} (p : Packets x) (d : ℕ), 5 ≤ d →
        ∀ (N : ℕ) (D : ℝ) (u v : x.H.E), 0 ≤ D →
        boundedEnergy x D u → boundedEnergy x D v →
        ∀ k ≤ d, let f := fun t => liftElement p (ordinaryScale c A' d t) N u v
        ContDiffAt ℝ k f 0 ∧ ‖iteratedDeriv k f 0‖ ≤
          Real.exp (-(d : ℝ)^3) * (c.vertex * D)^((d : ℝ)-2-1/4) * ‖v‖ * ‖u‖ := by
  choose K hK hband using fun a b => exists_ordinaryDerivative_lifted_energyBand A a b (2+a+(2+b))
  let E := Real.exp (-2)
  have hE : 0 < E := Real.exp_pos _
  have hE' : Real.exp 2 * E = 1 := by unfold E; rw [← Real.exp_add]; norm_num
  obtain ⟨Q, hQanti, hQpos, hQcap, hBudget⟩ := exists_ordinary_arity_mass_budget K hK
    (fun d => min 1 (Real.exp 2 * cap d))
    (fun d => lt_min zero_lt_one (mul_pos (Real.exp_pos _) (hcap d)))
  let R := fun d => E * Q d
  have hR (d : ℕ) : R d ≤ cap d := by
    have h := mul_le_mul_of_nonneg_left ((hQcap d).trans (min_le_right _ _)) hE.le
    simpa only [R, ← mul_assoc, mul_comm E (Real.exp 2), hE', one_mul] using h
  refine ⟨R, fun d e h => mul_le_mul_of_nonneg_left (hQanti h) hE.le,
    fun d => mul_pos hE (hQpos d), hR, ?_⟩
  intro A' hχ hA c x p d hd N D u v hD hu hv k hk f
  have hAR : A'.R d ≤ Real.exp (-2) := by
    refine (hA d).trans ?_
    change E * Q d ≤ E
    exact (mul_le_mul_of_nonneg_left ((hQcap d).trans (min_le_left _ _)) hE.le).trans_eq (mul_one _)
  have hQR : Real.exp 2 * A'.R d ≤ Q d := by
    have h := mul_le_mul_of_nonneg_left (hA d) (Real.exp_nonneg 2)
    simpa only [R, ← mul_assoc, hE', one_mul] using h
  have hArity (a b n : ℕ) (hab : 2+a+(2+b) = d) :
      (∀ j ≤ d, ∀ t ∈ Icc (-1 : ℝ) 1,
        ‖lifted p (ordinaryScaleDerivative c A' d j t) (2+a) (2+b) n u v‖ ≤
          ordinaryArityBudget (c.vertex*D) d *
          ‖x.F.number.P {((2+a+n : ℕ) : ℝ)} u‖ * ‖x.F.number.P {((2+b+n : ℕ) : ℝ)} v‖) ∧
      (∀ β : Spins n,
        let μ := (volume : Measure (Shell n)).prod (p.measure (2+a) (2+b))
        let F := fun j t (z : Shell n × (Shell (2+a) × Shell (2+b))) =>
          contraction (activeEnergyCut D (ordinaryScaleDerivative c A' d j t) (2+a) (2+b))
            (spectator x u z.1 β) (spectator x v z.1 β) z.2
        ∃ G : Shell n × (Shell (2+a) × Shell (2+b)) → ℝ, Integrable G μ ∧
          (∀ j ≤ d, ∀ t ∈ Icc (-1 : ℝ) 1, AEStronglyMeasurable (F j t) μ) ∧
          ∀ᵐ z ∂μ, ∀ j ≤ d, ∀ t ∈ Icc (-1 : ℝ) 1, ‖F j t z‖ ≤ G z) := by
    obtain ⟨B, hB, hmass, hnorm⟩ := hBudget a b (by simpa only [hab] using hd) c D hD
    have hBd := hband a b A' hχ
    dsimp only at hBd hmass hnorm
    rw [hab] at hBd hmass hnorm
    obtain ⟨hentry, hdom⟩ := hBd hAR p n u v D hD hu hv B hB
      (fun m hm hmD hR' => hmass m hm hmD (hR'.trans_le hQR))
    exact ⟨fun j hj t ht => (hentry j hj t ht).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
        (norm_nonneg _)), hdom⟩
  let M := fun j t => activeEnergyCut D (ordinaryScaleDerivative c A' d j t)
  have hReg := liftElement_contDiffOn_of_dominated (V := Ioo (-1) 1) isOpen_Ioo p M N d u v ?_
  · have hzero : (0 : ℝ) ∈ Ioo (-1) 1 := by norm_num
    have hEq (j : ℕ) : (fun t => liftElement p (M j t) N u v) =
        fun t => liftElement p (ordinaryScaleDerivative c A' d j t) N u v := by
      funext t
      exact liftElement_activeEnergyCut p _ N u v hu
    have he : (fun t => liftElement p (M 0 t) N u v) = f := by
      rw [hEq]
      funext t
      apply congrArg (fun B => liftElement p B N u v)
      funext r s q₁ q₂ i j
      exact congrFun iteratedDeriv_zero t
    rw [he] at hReg
    refine ⟨(hReg.1.contDiffAt (Ioo_mem_nhds hzero.1 hzero.2)).of_le (by exact_mod_cast hk), ?_⟩
    have hIter := hReg.2 k hk hzero
    change iteratedDeriv k f 0 = liftElement p (M k 0) N u v at hIter
    rw [hIter, liftElement_activeEnergyCut p _ N u v hu]
    let F := ordinaryDegreeBudget (c.vertex*D) 0 {d}
    let C (j : ℕ × ℕ) : ℝ := F (j.1+j.2) / ((j.1+j.2 : ℕ)+1 : ℝ)
    have hU : 0 ≤ c.vertex*D := mul_nonneg (vertex_pos c).le hD
    have hF := ordinaryDegreeBudget_nonneg hU 0 {d}
    have hC (j : ℕ × ℕ) : 0 ≤ C j := div_nonneg (hF _) (by positivity)
    obtain ⟨hCs, hsum⟩ := arity_tsum_of_degree F hF (summable_ordinaryDegreeBudget hU 0 {d})
    have hEntry (r s n : ℕ) :
        ‖lifted p (ordinaryScaleDerivative c A' d k 0) r s n u v‖ ≤ C (r,s) *
          ‖x.F.number.P {((r+n : ℕ) : ℝ)} u‖ * ‖x.F.number.P {((s+n : ℕ) : ℝ)} v‖ := by
      by_cases hrs : 2 ≤ r ∧ 2 ≤ s
      · by_cases hdeg : r+s = d
        · have hr : 2+(r-2) = r := by omega
          have hs : 2+(s-2) = s := by omega
          have h := (hArity (r-2) (s-2) n (by rwa [hr,hs])).1 k hk 0 (Ioo_subset_Icc_self hzero)
          rw [hr, hs] at h
          have hc : C (r,s) = ordinaryArityBudget (c.vertex*D) d := by
            unfold C F
            simp only [hdeg, ordinaryDegreeBudget, mem_singleton_iff, hd, true_and, ite_true,
              zero_mul, Real.exp_zero, mul_one, ordinaryArityBudget]
            ring
          rw [hc]
          exact h
        · rw [lifted_zero_block p _ _ _ _ u v (ordinaryScaleDerivative_degree_ne A' d k 0 hdeg), norm_zero]
          have := hC (r,s)
          positivity
      · rw [lifted, ite_eq_right hrs, norm_zero]
        have := hC (r,s)
        positivity
    have hN := norm_liftElement_le_of_arity_bound p _ N u v C hC hCs hEntry
    change (∑' j, C j) = ∑' m, F m at hsum
    rw [hsum, tsum_eq_single d] at hN
    · simpa [F, ordinaryDegreeBudget, hd, mul_right_comm _ ‖u‖ ‖v‖] using hN
    · intro m hm
      simp [F, ordinaryDegreeBudget, hm]
  · intro r s n hr hs β μ F
    by_cases hdeg : r+s = d
    · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hr
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hs
      obtain ⟨G, hG, hMeas, hBound⟩ := (hArity a b n hdeg).2 β
      refine ⟨G, hG, fun j hj t ht => hMeas j hj t (Ioo_subset_Icc_self ht),
        fun j hj => hBound.mono (fun _ hz t ht => hz j hj t (Ioo_subset_Icc_self ht)), ?_, ?_⟩
      · exact fun j _ => Eventually.of_forall fun z t ht =>
          (hasDerivAt_cut_ordinaryContraction A' hr hs d j D _ _ z.2 t).continuousAt.continuousWithinAt
      · exact fun j _ => Eventually.of_forall fun z t _ =>
          hasDerivAt_cut_ordinaryContraction A' hr hs d j D _ _ z.2 t
    · have hF (j t z) : F j t z = 0 := by
        simp only [F, M, contraction, activeEnergyCut,
          ordinaryScaleDerivative_degree_ne A' d j t hdeg, Pi.zero_apply, ite_self, mul_zero,
          zero_mul, Finset.sum_const_zero]
      refine ⟨0, integrable_zero _ _ _, ?_, ?_, ?_, ?_⟩
      · intro j _ t _
        have heq : F j t = fun _ => 0 := funext (hF j t)
        rw [heq]
        exact aestronglyMeasurable_const
      · exact fun j _ => Eventually.of_forall fun z t _ => by simp only [hF, norm_zero, Pi.zero_apply, le_rfl]
      · exact fun j _ => Eventually.of_forall fun z => by simpa only [hF] using continuousOn_const
      · exact fun j _ => Eventually.of_forall fun z t _ => by simpa only [hF] using hasDerivAt_const t (0 : ℂ)

end QG.Scalar.Scattering
