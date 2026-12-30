import QG.Scalar.Scattering.Radial.Injections

/-! Finite occupation and energy cutoffs for the collision core. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

/-- The wave sectors determine a vector through the Fock inner product law. -/
theorem wave_extensionality {H : Hilbert} {hbar : ℝ} (F : Fock H hbar) {u v : H.E}
    (h : ∀ n, F.wave n u =ᵐ[volume] F.wave n v) : u = v := by
  apply ext_inner_left ℂ
  intro w
  apply (F.inner w u).unique
  exact (F.inner w v).congr_fun fun n => Boson.sectorInner_congr EventuallyEq.rfl (h n)

theorem finiteCount_iff {c : Constants} {x : Realized c} (N : ℕ) (u : x.H.E) :
    finiteCount x N u ↔ ∀ n, N < n → x.F.wave n u =ᵐ[volume] 0 := by
  classical
  have hcount (n : ℕ) : ∀ᵐ k ∂volume,
      x.F.wave n (x.F.number.P (Set.Iic (N : ℝ)) u) k =
        if n ≤ N then x.F.wave n u k else 0 := by
    simpa only [Set.mem_Iic, Nat.cast_le] using
      x.F.count (Set.Iic (N : ℝ)) measurableSet_Iic n u
  unfold finiteCount
  constructor
  · intro h n hn
    change ∀ᵐ k ∂volume, x.F.wave n u k = (0 : Spins n → ℂ)
    simpa only [h, ite_eq_right (not_le_of_gt hn)] using hcount n
  · intro h
    apply wave_extensionality x.F
    intro n
    change ∀ᵐ k ∂volume, x.F.wave n (x.F.number.P (Set.Iic (N : ℝ)) u) k = x.F.wave n u k
    by_cases hn : n ≤ N
    · simpa only [ite_eq_left hn] using hcount n
    · filter_upwards [hcount n, h n (lt_of_not_ge hn)] with k hk hk₀
      change x.F.wave n u k = (0 : Spins n → ℂ) at hk₀
      simpa only [ite_eq_right hn, hk₀] using hk

theorem boundedEnergy_iff {c : Constants} {x : Realized c} (D : ℝ) (u : x.H.E) :
    boundedEnergy x D u ↔
      ∀ n, ∀ᵐ k ∂volume, D < (freeTotal c.hbar k).1 → x.F.wave n u k = 0 := by
  classical
  let U : Set Four := Prod.fst ⁻¹' Set.Iic D
  have hprojection : x.F.energy.P (Set.Iic D) = x.F.charge.P U :=
    x.F.totalEnergy (Set.Iic D) measurableSet_Iic
  have hwave (n : ℕ) : ∀ᵐ k ∂volume, x.F.wave n (x.F.charge.P U u) k =
      if (freeTotal c.hbar k).1 ≤ D then x.F.wave n u k else 0 := by
    simpa only [U, Set.mem_preimage, Set.mem_Iic] using
      x.F.particles U (measurable_fst measurableSet_Iic) n u
  unfold boundedEnergy
  rw [hprojection]
  constructor
  · intro h n
    filter_upwards [hwave n] with k hk hD
    simpa only [h, ite_eq_right (not_le_of_gt hD)] using hk
  · intro h
    apply wave_extensionality x.F
    intro n
    filter_upwards [hwave n, h n] with k hk hk₀
    by_cases hD : (freeTotal c.hbar k).1 ≤ D
    · simpa only [ite_eq_left hD] using hk
    · simpa only [ite_eq_right hD, hk₀ (lt_of_not_ge hD)] using hk

/-- An injected sector has no occupations above its particle number. -/
theorem inject_finiteCount {c : Constants} {x : Realized c} (p : Packets x)
    {n : ℕ} {u : Sector n} (hc : Ordered (cartesian c u)) : finiteCount x n (p.inject n u) :=
  (finiteCount_iff n (p.inject n u)).mpr fun m hm => p.others n u hc m (ne_of_lt hm)

theorem freeTotal_eq_total {n : ℕ} (c : Constants) (k : Shell n) :
    freeTotal c.hbar k = total (c.hbar • k) := by
  simp only [freeTotal, total, nullVec, Pi.smul_apply, Prod.smul_mk, norm_smul,
    Real.norm_of_nonneg c.quantum.le, smul_eq_mul]

/-- A bound on the physical energy throughout the packet's support bounds the
energy of the injected vector. -/
theorem inject_boundedEnergy {c : Constants} {x : Realized c} (p : Packets x)
    {n : ℕ} {P : Set (Shell n)} {u : Sector n} (hu : supported P u)
    (hc : Ordered (cartesian c u)) (D : ℝ) (hD : ∀ q ∈ P, (total q).1 ≤ D) :
    boundedEnergy x D (p.inject n u) := by
  apply (boundedEnergy_iff D (p.inject n u)).mpr
  intro m
  by_cases hm : n = m
  · subst m
    have hout (σ : Equiv.Perm (Fin n)) : ∀ᵐ k ∂volume,
        c.hbar • (k ∘ σ) ∉ P → u (c.hbar • (k ∘ σ)) = 0 :=
      (Boson.shell_perm_preserving σ).quasiMeasurePreserving.ae
        ((Measure.quasiMeasurePreserving_smul (volume : Measure (Shell n)) c.quantum.ne').ae hu.2)
    filter_upwards [p.same n u hc, ae_all_iff.mpr hout] with k hk hkout hhigh
    have hzero (σ : Equiv.Perm (Fin n)) : u (c.hbar • (k ∘ σ)) = 0 := by
      apply hkout σ
      intro hmem
      have htotal : total (c.hbar • (k ∘ σ)) = freeTotal c.hbar k := by
        rw [freeTotal_eq_total]
        exact Equiv.sum_comp σ (fun i => nullVec (c.hbar • k i))
      exact (not_le_of_gt hhigh) (htotal ▸ hD _ hmem)
    rw [hk]
    funext i
    simp only [symmetrize, cartesian, hzero, Pi.zero_apply, zero_div, Finset.sum_const_zero]
  · exact (p.others n u hc m hm).mono fun _ hk _ => hk

/-- A packet supported on a compact shell set injects into the collision core. -/
theorem inject_in_core {c : Constants} {x : Realized c} (p : Packets x)
    {n : ℕ} {P : Set (Shell n)} (hP : IsCompact P) {u : Sector n}
    (hu : supported P u) (hc : Ordered (cartesian c u)) :
    p.inject n u ∈ collisionCore x := by
  have ht : Continuous (fun q : Shell n => (total q).1) := by
    unfold total nullVec
    fun_prop
  obtain ⟨D, hD⟩ := hP.bddAbove_image ht.continuousOn
  exact ⟨n, D, inject_boundedEnergy p hu hc D fun q hq => hD (Set.mem_image_of_mem _ hq),
    inject_finiteCount p hc⟩

end QG.Scalar.Scattering
