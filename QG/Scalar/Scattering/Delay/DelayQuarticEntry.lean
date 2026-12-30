import QG.Scalar.Scattering.Delay.DelayQuarticFree
import QG.Canonical.RadialForms

/-! A single selected physical occupation gives the exact masked quartic entry. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ComplexConjugate Classical

namespace QG.Scalar.Scattering

open ScalarModel Canonical.RadialDelay

variable {c : Constants} {x : Realized c}

open private delayMaskedQuartic_integrable from QG.Scalar.Scattering.Delay.DelayMaskedQuartic

private theorem delayQuartic_cut_ae (p : Packets x) (M : KernelRS 2 2) (k : ℕ) (D : ℝ)
    (u v : x.H.E) (h : boundedEnergy x D u ∨ boundedEnergy x D v) (i : Spins k) :
    ∀ᵐ z : Shell k ∂volume,
      contraction M (spectator x (collisionCompressionCut x D (2+k) u) z i)
        (spectator x (collisionCompressionCut x D (2+k) v) z i) =ᵐ[p.measure 2 2]
      contraction M (spectator x u z i) (spectator x v z i) := by
  let E : Set Four := Prod.fst ⁻¹' Iic D
  let N := x.F.number.P (Iic ((2+k : ℕ) : ℝ))
  have hE : MeasurableSet E := measurable_fst measurableSet_Iic
  have hw (w : x.H.E) :
      ∀ᵐ z : Shell k ∂volume, ∀ᵐ a : Shell 2 ∂volume,
        spectator (r := 2) x (collisionCompressionCut x D (2+k) w) z i a =
          if total a + freeTotal c.hbar z ∈ E then spectator (r := 2) x w z i a else 0 := by
    have hn : x.F.wave (2+k) (N w) =ᵐ[volume] x.F.wave (2+k) w := by
      filter_upwards [x.F.count (Iic ((2+k : ℕ) : ℝ)) measurableSet_Iic (2+k) w]
        with a ha
      simpa only [N, mem_Iic, le_refl, ite_true] using ha
    have hcut : collisionCompressionCut x D (2+k) w = x.F.charge.P E (N w) := by
      simp only [collisionCompressionCut, mul_apply_eq_comp, x.F.totalEnergy _ measurableSet_Iic, E, N]
    rw [hcut]
    filter_upwards [spectator_event (r := 2) hE (N w) i, spectator_ae_eq (r := 2) (N w) w hn i]
      with z h₁ h₂
    filter_upwards [h₁, h₂] with a h₁ h₂
    rw [h₁, h₂]
  have hfixed {w : x.H.E} (hw : boundedEnergy x D w) :
      ∀ᵐ z : Shell k ∂volume, ∀ᵐ a : Shell 2 ∂volume,
        spectator (r := 2) x w z i a =
          if total a + freeTotal c.hbar z ∈ E then spectator (r := 2) x w z i a else 0 := by
    have hP : x.F.charge.P E w = w := (congrArg (fun A : Op x.H => A w)
      (x.F.totalEnergy _ measurableSet_Iic)).symm.trans hw
    simpa only [hP] using spectator_event (r := 2) hE w i
  have hμ := p.coarea 2 2 (by decide) (by decide)
  obtain ⟨hL, hR⟩ := ae_shell_projections hμ (local_marginals hμ)
  obtain h | h := h
  · filter_upwards [hw u, hw v, hfixed h] with z hu hv hf
    filter_upwards [hμ.1, hL.ae hu, hR.ae hv, hL.ae hf] with a ha hu hv hf
    rw [← ha.2.2] at hv
    by_cases ha' : total a.1 + freeTotal c.hbar z ∈ E
    · rw [ite_eq_left ha'] at hu hv
      unfold contraction
      rw [hu, hv]
    · rw [ite_eq_right ha'] at hu hv hf
      simp [contraction, hu, hv, hf]
  · filter_upwards [hw u, hw v, hfixed h] with z hu hv hf
    filter_upwards [hμ.1, hL.ae hu, hR.ae hv, hR.ae hf] with a ha hu hv hf
    rw [← ha.2.2] at hv hf
    by_cases ha' : total a.1 + freeTotal c.hbar z ∈ E
    · rw [ite_eq_left ha'] at hu hv
      unfold contraction
      rw [hu, hv]
    · rw [ite_eq_right ha'] at hu hv hf
      simp [contraction, hu, hv, hf]

private theorem delay_liftElement_fixed_pair (p : Packets x) (M : KernelRS 2 2)
    (k : ℕ) (u v : x.H.E)
    (h : (∀ j ≠ 2+k, x.F.wave j u =ᵐ[volume] 0) ∨
      (∀ j ≠ 2+k, x.F.wave j v =ᵐ[volume] 0)) :
    liftElement p (pairOnlyBlock M) (2+k) u v =
      lifted p (pairOnlyBlock M) 2 2 k u v := by
  let n := 2+k
  have hzero (a b j : ℕ) (hj : j ∈ Finset.range (min a b+1)) (hneq : (a,b,j) ≠ (n,n,k)) :
      lifted p (pairOnlyBlock M) (a-j) (b-j) j u v = 0 := by
    have hj' := Finset.mem_range.mp hj
    by_cases hab : (a-j,b-j) = (2,2)
    · obtain ⟨ha,hb⟩ := Prod.ext_iff.mp hab
      change a-j = 2 at ha
      change b-j = 2 at hb
      have h₁ : a ≠ n := by
        intro e
        apply hneq
        dsimp [n] at e ⊢
        have ea : a = 2+k := e
        have eb : b = 2+k := by omega
        have ej : j = k := by omega
        rw [ea, eb, ej]
      have h₂ : b ≠ n := fun e => h₁ (show a = b by omega |>.trans e)
      apply lifted_zero_wave
      rcases h with hu | hv
      · left
        rw [show a-j+j = a by omega]
        exact hu a h₁
      · right
        rw [show b-j+j = b by omega]
        exact hv b h₂
    · exact lifted_zero_block p _ _ _ _ _ _ (by simp [pairOnlyBlock, hab])
  unfold liftElement
  have hn : n ∈ Finset.range (n+1) := Finset.mem_range.mpr (by omega)
  have hk : k ∈ Finset.range (min n n+1) := Finset.mem_range.mpr (by simp [n])
  rw [Finset.sum_eq_single_of_mem n hn]
  · rw [Finset.sum_eq_single_of_mem n hn]
    · rw [Finset.sum_eq_single_of_mem k hk]
      · simp only [n, Nat.add_sub_cancel]
      · intro j hj hn'
        exact hzero n n j hj (fun e => hn' (congrArg (fun z : ℕ × ℕ × ℕ => z.2.2) e))
    · intro b _ hn'
      exact Finset.sum_eq_zero fun j hj =>
        hzero n b j hj (fun e => hn' (congrArg (fun z : ℕ × ℕ × ℕ => z.2.1) e))
  · intro a _ hn'
    exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun j hj =>
      hzero a b j hj (fun e => hn' (congrArg (fun z : ℕ × ℕ × ℕ => z.1) e))

private theorem delay_selected_count {m : ℕ} (D : ℝ) (w : x.H.E)
    (h : x.F.number.P {(m : ℝ)} w = w) (j : ℕ) (hj : j ≠ m) :
    x.F.wave j (collisionCompressionCut x D m w) =ᵐ[volume] 0 := by
  have hcut : x.F.number.P (Iic (m : ℝ)) w = w := by
    rw [← h, ← mul_apply_eq_comp, ← x.F.number.inter _ _ measurableSet_Iic (measurableSet_singleton _),
      show Iic (m : ℝ) ∩ {(m : ℝ)} = {(m : ℝ)} from
        inter_eq_right.mpr (singleton_subset_iff.mpr (mem_Iic.mpr (le_refl _))), h]
  have hn : (j : ℝ) ≠ (m : ℝ) := by exact_mod_cast hj
  let E : Set Four := Prod.fst ⁻¹' Iic D
  have hE : MeasurableSet E := measurable_fst measurableSet_Iic
  have hQ := x.F.count {(m : ℝ)} (measurableSet_singleton _) j w
  rw [h] at hQ
  rw [collisionCompressionCut, mul_apply_eq_comp, hcut, x.F.totalEnergy _ measurableSet_Iic]
  filter_upwards [x.F.particles E hE j w, hQ] with a ha hb
  simp only [mem_singleton_iff, hn, ite_false] at hb
  simpa only [E, hb, ite_self, Pi.zero_apply] using ha

/-- The bounded quartic represents the uncut masked sections as soon as
one test is supported in the selected occupation and energy band. -/
theorem delayMaskedQuartic_entry (p : Packets x) (A : CollisionData) (W : Windows)
    (k : ℕ) (D : ℝ) (u v : x.H.E)
    (h : (boundedEnergy x D u ∧ x.F.number.P {((2+k : ℕ) : ℝ)} u = u) ∨
      (boundedEnergy x D v ∧ x.F.number.P {((2+k : ℕ) : ℝ)} v = v)) :
    let b := fun u v => Canonical.RadialForms.entry p (pairKernel A c false)
      (restrictPair c W (2+k) u) (restrictPair c W (2+k) v)
    let ok := fun u v => Canonical.RadialForms.readable p (pairKernel A c false)
      (restrictPair c W (2+k) u) (restrictPair c W (2+k) v)
    Canonical.RadialForms.Sections x b ok k u v ∧
      ⟪v, delayMaskedQuartic p A W (2+k) D u⟫_ℂ = Canonical.RadialForms.lifted x b k u v := by
  dsimp only
  let M := delayMaskedPairKernel A c W (2+k)
  let P := collisionCompressionCut x D (2+k)
  let Q := pairOnlyBlock M
  have hcut i := delayQuartic_cut_ae p M k D u v (h.imp And.left And.left) i
  have hi (i : Spins k) := delayMaskedQuartic_integrable p A W (2+k)
    2 2 k (by decide) (by decide) (compressionInput x D (2+k) u)
      (compressionInput x D (2+k) v) i
  have hsection (i : Spins k) :
      (∀ᵐ z : Shell k ∂volume, Integrable (fun a => contraction M
        (spectator x u z i) (spectator x v z i) a) (p.measure 2 2)) ∧
      Integrable (fun z : Shell k => ∫ a, contraction M
        (spectator x u z i) (spectator x v z i) a ∂p.measure 2 2) := by
    have h₁ : ∀ᵐ z : Shell k ∂volume, Integrable (fun a => contraction M
        (spectator x (P u) z i) (spectator x (P v) z i) a) (p.measure 2 2) := by
      exact (hi i).1
    have h₂ : Integrable (fun z : Shell k => ∫ a, contraction M
        (spectator x (P u) z i) (spectator x (P v) z i) a ∂p.measure 2 2) := by
      exact (hi i).2
    refine ⟨?_, h₂.congr ((hcut i).mono fun _ h => integral_congr_ae h)⟩
    filter_upwards [h₁, hcut i] with z h₁ h₂
    exact h₁.congr h₂
  constructor
  · intro i
    simpa only [M, Canonical.RadialForms.entry, Canonical.RadialForms.readable,
      delayMaskedPairKernel_contraction] using hsection i
  · rw [delayMaskedQuartic_inner p A W (2+k) D u v]
    change liftElement p Q (2+k) (P u) (P v) = _
    rw [delay_liftElement_fixed_pair p M k (P u) (P v)
      (h.imp (fun hu j hj => delay_selected_count D u hu.2 j hj)
        (fun hv j hj => delay_selected_count D v hv.2 j hj))]
    simp only [lifted, ite_eq_left (show 2 ≤ 2 ∧ 2 ≤ 2 by decide),
      pairOnlyBlock_two_two, Canonical.RadialForms.lifted,
      Canonical.RadialForms.coefficient, Canonical.RadialForms.entry]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simpa only [M, delayMaskedPairKernel_contraction] using
      (integral_congr_ae ((hcut i).mono fun _ h => integral_congr_ae h))

end QG.Scalar.Scattering
