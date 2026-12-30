import QG.Scalar.Scattering.LowerClock.LowerClockSpliceAction
import QG.Scalar.Scattering.Collision.Generators.FullSmallGraph
import QG.Scalar.Scattering.Collision.Generators.OrdinaryExactDegree

/-! The physical Gaussian gate makes the one-sided collision column bounded. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass Recognition
open Canonical.LowerClock (gate gateCore cut_eq_gate_of_finiteCount gate_isSelfAdjoint gate_mul_self
  energySlice energySlice_eq totalAction totalRadial totalRadial_skew)

variable {c : Constants} {x : Realized c}
variable {p : Packets x} {A : CollisionData} {full : Bool} {ϑ : Cutoff} {w : ℕ → Option ℝ}
variable {d : ActiveBands.Data} {B : ℝ}

open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate
open private collisionColumn collisionColumn_graph from QG.Scalar.Scattering.UpperClock.Operators.UpperCellForm
open private rpow_log_mass_le from QG.Scalar.Scattering.Collision.Generators.OrdinaryExactDegree

private def lowerClock_countProjection (B : ℝ) (n : ℕ) : Op x.H :=
  x.F.number.P {(n : ℝ)} * x.F.energy.P (energySlice c B n)

private def lowerClock_countCap (c : Constants) (B : ℝ) (n : ℕ) :=
  min B (c.mass * Real.exp (-(n : ℝ)^2))

private theorem lowerClock_countProjection_wave (B : ℝ) (n m : ℕ) (u : x.H.E) :
    ∀ᵐ k ∂volume, x.F.wave m (lowerClock_countProjection B n u) k =
      if m = n ∧ (freeTotal c.hbar k).1 ∈ energySlice c B n then x.F.wave m u k else 0 := by
  filter_upwards [x.F.count {(n : ℝ)} (measurableSet_singleton _) m (x.F.energy.P (energySlice c B n) u),
    energy_wave x (LowerClock.energySlice_measurable (c := c) B n) m u] with k hm hE
  change x.F.wave m (lowerClock_countProjection B n u) k = _ at hm
  rw [hm, hE]
  simp only [mem_singleton_iff, Nat.cast_inj, ite_and]

private theorem lowerClock_countProjection_count (B : ℝ) (n : ℕ) (u : x.H.E) :
    finiteCount x n (lowerClock_countProjection B n u) := by
  refine (finiteCount_iff n _).mpr fun m hm => ?_
  filter_upwards [lowerClock_countProjection_wave B n m u] with k hk
  exact hk.trans (ite_eq_right fun h => hm.ne h.1.symm)

private theorem lowerClock_countProjection_energy (B : ℝ) {n : ℕ} (hn : 0 < n) (u : x.H.E) :
    boundedEnergy x (lowerClock_countCap c B n) (lowerClock_countProjection B n u) := by
  refine (boundedEnergy_iff _ _).mpr fun m => ?_
  filter_upwards [lowerClock_countProjection_wave B n m u] with k hk he
  rw [hk]
  apply ite_eq_right
  rintro ⟨_, hE⟩
  rw [energySlice_eq B n hn] at hE
  exact he.not_ge (le_min hE.1.2.le hE.2)

private theorem lowerClock_countProjection_norm (B : ℝ) (n : ℕ) (u : x.H.E) :
    ‖lowerClock_countProjection B n u‖ ≤ ‖u‖ :=
  ((fromSpectral x.F.number).toEvents.contract (measurableSet_singleton (n : ℝ)) _).trans
    ((fromSpectral x.F.energy).toEvents.contract (LowerClock.energySlice_measurable (c := c) B n) u)

private theorem lowerClock_summable_countCap (B : ℝ) (hB : 0 < B) :
    Summable (fun n : ℕ => ((n : ℝ)+1) * lowerClock_countCap c B n) := by
  have hmajor : Summable (fun n : ℕ => c.mass * (((n : ℝ) + 1) * Real.exp (-(n : ℝ)))) := by
    have hpow := Real.summable_pow_mul_exp_neg_nat_mul 1 (r := 1) zero_lt_one
    have hsum := hpow.add Real.summable_exp_neg_nat
    simpa only [one_pow, pow_one, neg_mul, one_mul, add_mul] using hsum.mul_left c.mass
  refine hmajor.of_nonneg_of_le (fun n => ?_) fun n => ?_
  · exact mul_nonneg (by positivity) (le_min hB.le (mul_nonneg (planck_pos c).le (Real.exp_nonneg _)))
  · have hn : (n : ℝ) ≤ (n : ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
    calc
      _ ≤ ((n : ℝ)+1) * (c.mass * Real.exp (-(n : ℝ)^2)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ ≤ ((n : ℝ)+1) * (c.mass * Real.exp (-(n : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hn)) (planck_pos c).le) (by positivity)
      _ = _ := by ring

/-- The maintained small-energy graph estimate is stated for the actual
collision graph and both physical packet norms. -/
def LowerClockSmallGraph (x : Realized c) (δ C : ℝ) : Prop :=
  ∀ D ∈ Ioc (0 : ℝ) δ, ∀ N u v, boundedEnergy x D u → finiteCount x N u →
    Graph x.K.operator u v → ‖v‖ ≤ C * ((N : ℝ)+1) * (D^2 * (1 + |Real.log D|)^6) * ‖u‖

theorem lowerClock_pair_smallGraph (g : GeneratorLaw p A false) (hA : A.ratio = ratio) :
    ∃ δ > (0 : ℝ), ∃ C ≥ (0 : ℝ), LowerClockSmallGraph x δ C :=
  exists_pairGenerator_small_graph_bound g hA

theorem lowerClock_full_smallGraph (h : FullCollisionCoreBounds p A) (hr : OrdinaryBandReserve p A) :
    ∃ δ > (0 : ℝ), ∃ C ≥ (0 : ℝ), LowerClockSmallGraph h.fullSignedRealization δ C :=
  h.exists_small_graph_bound hr

private def lowerClock_coreK (g : GeneratorLaw p A full) : collisionCoreSubmodule x →ₗ[ℂ] x.H.E :=
  collisionColumn g (1 : Op x.H) (fun _ h => h)

theorem lowerClock_coreK_graph (g : GeneratorLaw p A full) (u : collisionCoreSubmodule x) :
    Graph x.K.operator u (lowerClock_coreK g u) :=
  collisionColumn_graph g (1 : Op x.H) (fun _ h => h) u

private def lowerClock_gatedKCore (g : GeneratorLaw p A full) (B : ℝ) :
    collisionCoreSubmodule x →ₗ[ℂ] x.H.E := (lowerClock_coreK g).comp (lowerClock_gateLinear B)

private theorem lowerClock_gatedKCore_bound (g : GeneratorLaw p A full)
    {δ C : ℝ} (hC : 0 ≤ C) (hsmall : LowerClockSmallGraph x δ C)
    (hB : B ∈ Ioc (0 : ℝ) (min δ 1)) :
    ∃ J ≥ (0 : ℝ), ∀ u : collisionCoreSubmodule x, ‖lowerClock_gatedKCore g B u‖ ≤ J * ‖u‖ := by
  let W (n : ℕ) := ((n : ℝ)+1) * lowerClock_countCap c B n
  have hW (n : ℕ) : 0 ≤ W n := by
    exact mul_nonneg (by positivity) (le_min hB.1.le (mul_nonneg (planck_pos c).le (Real.exp_nonneg _)))
  let L : ℝ := Real.exp 1 * (6 : ℕ).factorial
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  let J := C * L * ∑' n, W n
  refine ⟨J, mul_nonneg (mul_nonneg hC hL) (tsum_nonneg hW), ?_⟩
  intro u
  let N := u.property.choose
  have hu : finiteCount x N u := u.property.choose_spec.choose_spec.2
  let S := Finset.Icc 2 N
  let f (n : S) : collisionCoreSubmodule x :=
    ⟨lowerClock_countProjection B n (u : x.H.E), n, B,
      boundedEnergy_mono (min_le_left _ _) (lowerClock_countProjection_energy (x := x) B
        (lt_of_lt_of_le (by decide : 0 < 2) (Finset.mem_Icc.mp n.property).1) (u : x.H.E)),
      lowerClock_countProjection_count B n (u : x.H.E)⟩
  have hgate : gateCore B u = ∑ n : S, f n := by
    apply Subtype.ext
    simp only [Submodule.coe_sum]
    change gate x B u = ∑ n : S, lowerClock_countProjection B n u
    rw [Finset.sum_coe_sort S (fun n : ℕ => lowerClock_countProjection B n (u : x.H.E)),
      ← cut_eq_gate_of_finiteCount x B hu]
    simp only [LowerClock.cut, lowerClock_countProjection, sum_apply, energySlice, S]
  have hf (n : S) : ‖lowerClock_coreK g (f n)‖ ≤ C * L * W n * ‖u‖ := by
    let D := lowerClock_countCap c B n
    have hD : 0 < D := lt_min hB.1 (mul_pos (planck_pos c) (Real.exp_pos _))
    have hDB : D ≤ B := min_le_left _ _
    have hδ : D ∈ Ioc 0 δ := ⟨hD, hDB.trans (hB.2.trans (min_le_left _ _))⟩
    have hD₁ : D ≤ 1 := hDB.trans (hB.2.trans (min_le_right _ _))
    have hlog : D * (1 + |Real.log D|)^6 ≤ L := by
      have h := rpow_log_mass_le (α := 1) (U := 1) zero_lt_one hD hD₁ le_rfl 6
      rw [one_div, Real.log_inv] at h
      simpa [L, abs_of_nonpos (Real.log_nonpos hD.le hD₁)] using h
    have hprice : D^2 * (1 + |Real.log D|)^6 ≤ L * D := by
      calc
        _ = (D * (1 + |Real.log D|)^6) * D := by ring
        _ ≤ L * D := mul_le_mul_of_nonneg_right hlog hD.le
    have hn := lt_of_lt_of_le (by decide : 0 < 2) (Finset.mem_Icc.mp n.property).1
    have h := hsmall D hδ (n : ℕ) (f n) _ (lowerClock_countProjection_energy B hn (u : x.H.E))
      (lowerClock_countProjection_count B n (u : x.H.E)) (lowerClock_coreK_graph g (f n))
    calc
      _ ≤ C * ((n : ℝ)+1) * (D^2 * (1 + |Real.log D|)^6) * ‖(f n : x.H.E)‖ := h
      _ ≤ C * ((n : ℝ)+1) * (L*D) * ‖u‖ := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hprice (by positivity))
          (lowerClock_countProjection_norm B n (u : x.H.E)) (norm_nonneg _) (by positivity)
      _ = _ := by dsimp only [W, D]; ring
  change ‖lowerClock_coreK g (gateCore B u)‖ ≤ J * ‖u‖
  rw [hgate, map_sum]
  calc
    _ ≤ ∑ n : S, C * L * W n * ‖u‖ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => hf n)
    _ = C * L * (∑ n ∈ S, W n) * ‖u‖ := by rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_coe_sort]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((lowerClock_summable_countCap B hB.1).sum_le_tsum S (fun n _ => hW n))
      (mul_nonneg hC hL)) (norm_nonneg _)

/-- The actual column of the generator after applying the lower gate is
the restriction of a bounded operator to the collision core. -/
theorem exists_lowerClock_gatedK (g : GeneratorLaw p A full) {δ C : ℝ}
    (hC : 0 ≤ C) (hsmall : LowerClockSmallGraph x δ C)
    (hB : B ∈ Ioc (0 : ℝ) (min δ 1)) :
    ∃ H : Op x.H, ∀ u : collisionCoreSubmodule x, Graph x.K.operator (gate x B u) (H u) := by
  obtain ⟨J, _, hJ⟩ := lowerClock_gatedKCore_bound g hC hsmall hB
  have hd : DenseRange ((collisionCoreSubmodule x).subtype : collisionCoreSubmodule x → x.H.E) :=
    (dense_collisionCore x).denseRange_val
  let R := lowerClock_gatedKCore g B
  refine ⟨R.extendOfNorm (collisionCoreSubmodule x).subtype, fun u => ?_⟩
  change Graph x.K.operator (gate x B u)
    (R.extendOfNorm (collisionCoreSubmodule x).subtype ((collisionCoreSubmodule x).subtype u))
  rw [LinearMap.extendOfNorm_eq hd ⟨J, hJ⟩ u]
  exact lowerClock_coreK_graph g (gateCore B u)

/-- The compressed total subtraction is bounded when the maintained
small-energy bound holds for the collision graph. -/
theorem exists_lowerClock_insideTotalOperator (g : GeneratorLaw p A full)
    (T : Carrier x ϑ w) (hT : star T.op = -T.op) {δ C : ℝ}
    (hC : 0 ≤ C) (hsmall : LowerClockSmallGraph x δ C)
    (hB : B ∈ Ioc (0 : ℝ) (min δ 1)) :
    ∃ I : Op x.H, I.adjoint = -I ∧ ∀ u : collisionCoreSubmodule x,
      I u = lowerClock_insideTotal g T B u := by
  obtain ⟨H, hH⟩ := exists_lowerClock_gatedK g hC hsmall hB
  let P := gate x B
  let D := totalRadial T B
  let R := P * D * H
  let I := -(1/4 : ℂ) • (R - R.adjoint)
  have hD : D.adjoint = -D := totalRadial_skew T B hT
  have hP : P.adjoint = P := (gate_isSelfAdjoint x B).adjoint_eq
  refine ⟨I, ?_, ?_⟩
  · change star ((-(1/4 : ℂ)) • (R - star R)) = -((-(1/4 : ℂ)) • (R - star R))
    simp only [star_smul, star_sub, star_star, star_neg, star_div₀, star_one, star_ofNat]
    rw [← smul_neg, neg_sub]
  · intro u
    have hd : DenseRange ((collisionCoreSubmodule x).subtype : collisionCoreSubmodule x → x.H.E) :=
      (dense_collisionCore x).denseRange_val
    apply hd.eq_of_inner_right ℂ
    intro v
    obtain ⟨Ku, Kv, hu, hv, he⟩ := LowerClock.totalAction_entry g T B (gateCore B u) (gateCore B v)
    have hu' : H u = Ku := (graphValue (hH u) hu.choose).symm.trans (graphValue hu hu.choose)
    have hv' : H v = Kv := (graphValue (hH v) hv.choose).symm.trans (graphValue hv hv.choose)
    change ⟪(v : x.H.E), I u⟫_ℂ = ⟪(v : x.H.E), P (totalAction g T B (gateCore B u))⟫_ℂ
    rw [← P.adjoint_inner_left, hP]
    change ⟪(v : x.H.E), I u⟫_ℂ = ⟪(gateCore B v : x.H.E), totalAction g T B (gateCore B u)⟫_ℂ
    rw [he, ← hu', ← hv']
    have h₁ : ⟪(v : x.H.E), R u⟫_ℂ = ⟪P v,D (H u)⟫_ℂ := by
      change ⟪(v : x.H.E), P (D (H u))⟫_ℂ = _
      rw [← P.adjoint_inner_left, hP]
    have h₂ : ⟪(v : x.H.E), R.adjoint u⟫_ℂ = -⟪H v,D (P u)⟫_ℂ := by
      rw [R.adjoint_inner_right]
      change ⟪P (D (H v)), (u : x.H.E)⟫_ℂ = _
      calc
        _ = ⟪D (H v), P u⟫_ℂ := by rw [← P.adjoint_inner_right, hP]
        _ = _ := by rw [← D.adjoint_inner_left, hD, neg_apply, inner_neg_left, neg_neg]
    change ⟪(v : x.H.E), (-(1/4 : ℂ)) • (R u - R.adjoint u)⟫_ℂ =
      -(⟪P v,D (H u)⟫_ℂ + ⟪H v,D (P u)⟫_ℂ)/4
    rw [inner_smul_right, inner_sub_right, h₁, h₂]
    ring

/-- Any bounded realization of the inside total term is supported on the gate. -/
private theorem lowerClock_insideTotal_compressed (g : GeneratorLaw p A full)
    (T : Carrier x ϑ w) {I : Op x.H}
    (hI : ∀ u : collisionCoreSubmodule x, I u = lowerClock_insideTotal g T B u) :
    gate x B * I * gate x B = I := by
  let P := gate x B
  have hP (u : x.H.E) : P (P u) = P u := DFunLike.congr_fun (gate_mul_self x B) u
  apply DFunLike.coe_injective
  apply Continuous.ext_on (dense_collisionCore x) (P * I * P).continuous I.continuous
  intro u hu
  let v : collisionCoreSubmodule x := ⟨u, hu⟩
  have hv : gateCore B (gateCore B v) = gateCore B v := Subtype.ext (hP u)
  change P (I (gateCore B v)) = I v
  rw [hI (gateCore B v), hI v]
  change P (P (totalAction g T B (gateCore B (gateCore B v)))) =
    P (totalAction g T B (gateCore B v))
  rw [hv, hP]

/-- The actual correction to the total lower action is bounded, skew and
supported on the physical joint energy and occupation gate. -/
theorem exists_lowerClock_spliceCorrection (g : GeneratorLaw p A full)
    (T : Carrier x ϑ w) (hT : star T.op = -T.op) (G : LowerClockGatedOperator p A ϑ d B)
    {δ C : ℝ} (hC : 0 ≤ C) (hsmall : LowerClockSmallGraph x δ C)
    (hB : B ∈ Ioc (0 : ℝ) (min δ 1)) :
    ∃ V : Op x.H, V.adjoint = -V ∧ gate x B * V * gate x B = V ∧
      ∀ u : collisionCoreSubmodule x, lowerClock_spliceAction g T G u = totalAction g T B u + V u := by
  obtain ⟨I, hI, hentry⟩ := exists_lowerClock_insideTotalOperator g T hT hC hsmall hB
  refine ⟨G.op - I, ?_, ?_, ?_⟩
  · have hG : star G.op = -G.op := G.skew
    have hI' : star I = -I := hI
    change star (G.op - I) = -(G.op - I)
    rw [star_sub, hG, hI']
    abel
  · rw [mul_sub, sub_mul, G.compressed, lowerClock_insideTotal_compressed g T hentry]
  · intro u
    change totalAction g T B u + (G.op u - lowerClock_insideTotal g T B u) =
      totalAction g T B u + (G.op u - I u)
    rw [hentry]

/-- On a common small interval the canonical splice is the total action
plus a bounded skew correction, at every admissible test cutoff. -/
theorem exists_lowerClock_small_spliceAction (g : GeneratorLaw p A full)
    (T : Carrier x ϑ w) (hT : star T.op = -T.op) (d : ActiveBands.Data)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hsmall : LowerClockSmallGraph x δ C) :
    ∃ E > (0 : ℝ), ∀ B ∈ Ioc 0 E, ∃ V : Op x.H,
      V.adjoint = -V ∧ gate x B * V * gate x B = V ∧
      ∀ N (u v : collisionCoreSubmodule x), finiteCount x N u → finiteCount x N v →
        ∀ z : ℂ, LowerClock.splice p A ϑ d B T.op N u v z ↔
          z = ⟪(v : x.H.E), totalAction g T B u + V u⟫_ℂ := by
  obtain ⟨E₀, hE₀, hangular⟩ := exists_lowerClockGatedOperator p A ϑ d hA hS hrows
  refine ⟨min E₀ (min δ 1), lt_min hE₀ (lt_min hδ zero_lt_one), ?_⟩
  intro B hB
  obtain ⟨G⟩ := hangular B ⟨hB.1, hB.2.trans (min_le_left _ _)⟩
  obtain ⟨V, hV, hgate, hentry⟩ := exists_lowerClock_spliceCorrection g T hT G hC hsmall
    ⟨hB.1, hB.2.trans (min_le_right _ _)⟩
  refine ⟨V, hV, hgate, fun N u v hu hv z => ?_⟩
  rw [lowerClock_splice_iff_action g T G hA hS hrows N u v hu hv z, hentry]

end QG.Scalar.Scattering
