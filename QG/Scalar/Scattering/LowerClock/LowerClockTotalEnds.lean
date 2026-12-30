import QG.Scalar.Scattering.LowerClock.LowerClockGatedTotal
import QG.Scalar.Scattering.UpperClock.Operators.UpperCellLimit

/-! The two strong free limits of the physical total lower action on its core. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical Recognition LogMass RadialGroup
open Canonical.LowerClock (low low_finiteCount low_boundedEnergy low_graph low_idempotent
  totalRadial totalRadial_core totalAction)

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData} {full : Bool}
variable {ϑ : Cutoff} {w : ℕ → Option ℝ}

open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate
open private delay_number_free_commute from QG.Scalar.Scattering.Delay.DelayQuarticFree
open private collisionColumn collisionColumn_graph from QG.Scalar.Scattering.UpperClock.Operators.UpperCellForm
open private lowerClock_coreK from QG.Scalar.Scattering.LowerClock.LowerClockGatedTotal
open private graph_smul_pair graph_sub_pair from QG.Scalar.Scattering.Radial.OccupationRadialEnergyLimits

private theorem lowerClock_free_finiteCount (t : ℝ) {N : ℕ} {u : x.H.E}
    (hu : finiteCount x N u) : finiteCount x N (x.F.free t u) := by
  unfold finiteCount at *
  rw [delay_number_free_commute _ measurableSet_Iic, hu]

private theorem lowerClock_free_boundedEnergy (t : ℝ) {D : ℝ} {u : x.H.E}
    (hu : boundedEnergy x D u) : boundedEnergy x D (x.F.free t u) := by
  unfold boundedEnergy at *
  rw [delayFreeCommutation_of_energyProjection x measurableSet_Iic, hu]

def lowerClock_freeCore (t : ℝ) (u : collisionCoreSubmodule x) : collisionCoreSubmodule x :=
  ⟨x.F.free t u, u.property.choose, u.property.choose_spec.choose,
    lowerClock_free_boundedEnergy t u.property.choose_spec.choose_spec.1,
    lowerClock_free_finiteCount t u.property.choose_spec.choose_spec.2⟩

private theorem lowerClock_free_graph (g : GeneratorLaw p A full) (t : ℝ) {u v : x.H.E}
    (h : Graph x.K.operator u v) : Graph x.K.operator (x.F.free t u) (x.F.free t v) := by
  have hU (s : ℝ) (z : x.H.E) : collisionUnitary x s z = x.K.bounded (wave s) z := rfl
  have hc (s : ℝ) (z : x.H.E) :
      collisionUnitary x s (x.F.free t z) = x.F.free t (collisionUnitary x s z) :=
    QG.Spectral.transportBounded (collision_energy g s) (forwardBB c.hbar t) z
  have hd := ((x.F.free t).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (((stoneOfGroup x.K hU).2 u v).mpr h)
  apply ((stoneOfGroup x.K hU).2 _ _).mp
  change HasDerivAt (fun s : ℝ => x.F.free t (collisionUnitary x s u))
    (x.F.free t (Complex.I • v)) 0 at hd
  simpa only [← hc, map_smul] using hd

private theorem lowerClock_low_high_commute (B : ℝ) (u : x.H.E) :
    low x B (fockHighCountProjection x.F u) = fockHighCountProjection x.F (low x B u) := by
  apply wave_extensionality x.F
  intro n
  have h₁ := energy_wave x (measurableSet_Ioo (a := (0 : ℝ)) (b := B)) n
    (fockHighCountProjection x.F u)
  have h₂ := energy_wave x (measurableSet_Ioo (a := (0 : ℝ)) (b := B)) n u
  change x.F.wave n (low x B (fockHighCountProjection x.F u)) =ᵐ[volume] _ at h₁
  change x.F.wave n (low x B u) =ᵐ[volume] _ at h₂
  by_cases hn : 2 ≤ n
  · filter_upwards [h₁, h₂, fockHighCountProjection_wave_high x.F hn u,
      fockHighCountProjection_wave_high x.F hn (low x B u)] with k h₁ h₂ h₃ h₄
    rw [h₁, h₄, h₂, h₃]
  · filter_upwards [h₁, fockHighCountProjection_wave_low x.F (by omega : n < 2) u,
      fockHighCountProjection_wave_low x.F (by omega : n < 2) (low x B u)] with k h₁ h₂ h₃
    rw [h₁, h₂, h₃, Pi.zero_apply, ite_self]

private theorem lowerClock_high_finiteCount (N : ℕ) {u : x.H.E}
    (hu : finiteCount x N u) : finiteCount x N (fockHighCountProjection x.F u) := by
  refine (finiteCount_iff N _).mpr fun n hn => ?_
  by_cases h : 2 ≤ n
  · exact (fockHighCountProjection_wave_high x.F h u).trans ((finiteCount_iff N _).mp hu n hn)
  · exact fockHighCountProjection_wave_low x.F (by omega : n < 2) u

private theorem lowerClock_graph_high_input (g : GeneratorLaw p A full) {u v : x.H.E}
    (h : Graph x.K.operator u v) : Graph x.K.operator (fockHighCountProjection x.F u) v := by
  have hz := g.2.2.2 _ (UpperClock.lowCount_complement u)
  simpa only [sub_sub_cancel, sub_zero] using graph_sub_pair h hz

private theorem lowerClock_graph_high_output (g : GeneratorLaw p A full) {u v : x.H.E}
    (h : Graph x.K.operator u v) : fockHighCountProjection x.F v = v := by
  let L : Op x.H := 1 - fockHighCountProjection x.F
  have hL : L.adjoint = L := by
    change star (1 - fockHighCountProjection x.F) = _
    rw [star_sub, star_one, (fockHighCountProjection_selfAdjoint x.F).star_eq]
  have hz : L v = 0 := by
    apply ext_inner_left ℂ
    intro z
    rw [← L.adjoint_inner_left, hL, inner_zero_right]
    have hlow : Graph x.K.operator (L z) 0 := g.2.2.2 _ (UpperClock.lowCount_complement z)
    have hsym := realSymmetric x.K measurable_id ⟨L z, hlow.choose⟩ ⟨u, h.choose⟩
    change ⟪x.K.operator ⟨L z, _⟩, u⟫_ℂ = ⟪L z, x.K.operator ⟨u, _⟩⟫_ℂ at hsym
    rw [hlow.choose_spec, h.choose_spec, inner_zero_left] at hsym
    exact hsym.symm
  exact (sub_eq_zero.mp (show v - fockHighCountProjection x.F v = 0 from hz)).symm

private theorem lowerClock_totalRadial_tendsto (T : Carrier x ϑ w) (B : ℝ) (out : Bool)
    (u : x.H.E) :
    let s := if out then Complex.I else -Complex.I
    Tendsto (fun t => delayFreeConjugate x (totalRadial T B) t u) (times out)
      (𝓝 (s • fockHighCountProjection x.F (low x B u))) := by
  let P := low x B
  let R := occupationRadialCarrier x ϑ w T.widthValid
  have hP (t : ℝ) (v : x.H.E) : P (x.F.free t v) = x.F.free t (P v) :=
    delayFreeCommutation_of_energyProjection x measurableSet_Ioo t v
  have h := occupationRadialCarrier_free_conjugates R
    (occupationRadialCarrier_restScreen x ϑ w) out (P u)
  have h' := (P.continuous.tendsto _).comp h
  change Tendsto _ _ (𝓝 (P (_ • _))) at h'
  have hPP : low x B (P u) = P u := DFunLike.congr_fun (low_idempotent B) u
  rw [map_smul, lowerClock_low_high_commute, hPP] at h'
  apply h'.congr
  intro t
  change P (x.F.free (-t) (R.op (x.F.free t (P u)))) =
    x.F.free (-t) (P (T.op (P (x.F.free t u))))
  rw [← hP t u, hP (-t), T.op_unique R]

/-- At either end the uncut total lower action has the physical signed
half-collision limit on a finite-count bounded-energy input. -/
theorem lowerClock_totalAction_free_tendsto (g : GeneratorLaw p A full)
    (T : Carrier x ϑ w) {B δ C : ℝ} (hB : B ∈ Ioc (0 : ℝ) δ)
    (hsmall : LowerClockSmallGraph x δ C) (out : Bool) (u : collisionCoreSubmodule x) :
    Tendsto (fun t => x.F.free (-t) (totalAction g T B (lowerClock_freeCore t u))) (times out)
      (𝓝 ((if out then -Complex.I / 2 else Complex.I / 2) • low x B (lowerClock_coreK g u))) := by
  let P := low x B
  let D := totalRadial T B
  let K := lowerClock_coreK g
  let KD := collisionColumn g D (fun _ h => totalRadial_core T B h)
  let s := if out then Complex.I else -Complex.I
  let N := u.property.choose
  have hN : finiteCount x N u := u.property.choose_spec.choose_spec.2
  have hKu : Graph x.K.operator u (K u) := lowerClock_coreK_graph g u
  have hPku : Graph x.K.operator (P u) (P (K u)) := low_graph g B hKu
  have h₁ := lowerClock_totalRadial_tendsto T B out (K u)
  change Tendsto _ _ (𝓝 (s • fockHighCountProjection x.F (P (K u)))) at h₁
  rw [lowerClock_graph_high_output g hPku] at h₁
  have h₂ := lowerClock_totalRadial_tendsto T B out (u : x.H.E)
  let W := s • fockHighCountProjection x.F (P u)
  have hW : Graph x.K.operator W (s • P (K u)) :=
    graph_smul_pair (lowerClock_graph_high_input g hPku) s
  have hWE : boundedEnergy x B W := by
    have he : fockHighCountProjection x.F (P u) = P (fockHighCountProjection x.F u) :=
      (lowerClock_low_high_commute (x := x) B (u : x.H.E)).symm
    change x.F.energy.P (Iic B) (s • fockHighCountProjection x.F (P u)) =
      s • fockHighCountProjection x.F (P u)
    rw [map_smul, he, show boundedEnergy x B (P (fockHighCountProjection x.F u)) from low_boundedEnergy B _]
  have hWN : finiteCount x N W := by
    have hn := lowerClock_high_finiteCount N (low_finiteCount B hN)
    unfold finiteCount at *
    rw [map_smul, hn]
  let v (t : ℝ) := delayFreeConjugate x D t u
  let z (t : ℝ) := x.F.free (-t) (KD (lowerClock_freeCore t u))
  have hvE (t : ℝ) : boundedEnergy x B (v t) :=
    lowerClock_free_boundedEnergy (-t) (low_boundedEnergy B _)
  have hvN (t : ℝ) : finiteCount x N (v t) :=
    lowerClock_free_finiteCount (-t) (low_finiteCount B
      (UpperClock.carrier_finiteCount T N (low_finiteCount B (lowerClock_free_finiteCount t hN))))
  have hvg (t : ℝ) : Graph x.K.operator (v t) (z t) :=
    lowerClock_free_graph g (-t) (collisionColumn_graph g D (fun _ h => totalRadial_core T B h)
      (lowerClock_freeCore t u))
  have hz : Tendsto z (times out) (𝓝 (s • P (K u))) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hvdist := (tendsto_iff_dist_tendsto_zero.mp h₂).const_mul
      (C * ((N : ℝ)+1) * (B^2 * (1 + |Real.log B|)^6))
    rw [mul_zero] at hvdist
    refine squeeze_zero (fun _ => dist_nonneg) (fun t => ?_) hvdist
    rw [dist_eq_norm, dist_eq_norm]
    exact hsmall B hB N _ _
      (by unfold boundedEnergy at *; rw [map_sub, hvE t, hWE])
      (by unfold finiteCount at *; rw [map_sub, hvN t, hWN])
      (graph_sub_pair (hvg t) hW)
  have hlim := (h₁.add hz).const_smul (-(1 / 4 : ℂ))
  have hphase : (-(1 / 4 : ℂ)) • (s • P (K u) + s • P (K u)) =
      (if out then -Complex.I / 2 else Complex.I / 2) • P (K u) := by
    rw [← add_smul, smul_smul]
    congr 1
    cases out <;> simp [s] <;> ring
  rw [hphase] at hlim
  apply hlim.congr
  intro t
  have hKt := QG.Spectral.graphUnique (lowerClock_coreK_graph g (lowerClock_freeCore t u))
    (lowerClock_free_graph g t hKu)
  change (-(1 / 4 : ℂ)) • (x.F.free (-t) (D (x.F.free t (K u))) +
      x.F.free (-t) (KD (lowerClock_freeCore t u))) =
    x.F.free (-t) ((-(1 / 4 : ℂ)) • (D (K (lowerClock_freeCore t u)) +
      KD (lowerClock_freeCore t u)))
  rw [hKt, map_smul, map_add]

/-- Both pieces of the anticommutator remain in the actual open lower interval. -/
theorem lowerClock_totalAction_low (g : GeneratorLaw p A full) (T : Carrier x ϑ w)
    (B : ℝ) (u : collisionCoreSubmodule x) :
    low x B (totalAction g T B u) = totalAction g T B u := by
  let P := low x B
  let D := totalRadial T B
  let K := lowerClock_coreK g
  let KD := collisionColumn g D (fun _ h => totalRadial_core T B h)
  have hP (z : x.H.E) : P (P z) = P z := DFunLike.congr_fun (low_idempotent B) z
  have hD (z : x.H.E) : P (D z) = D z := hP (T.op (P z))
  have hKD : Graph x.K.operator (D u) (KD u) := collisionColumn_graph g D _ u
  have hPK := low_graph g B hKD
  change Graph x.K.operator (P (D u)) (P (KD u)) at hPK
  rw [hD] at hPK
  change P ((-(1/4 : ℂ)) • (D (K u) + KD u)) =
    (-(1/4 : ℂ)) • (D (K u) + KD u)
  rw [map_smul, map_add, hD, QG.Spectral.graphUnique hPK hKD]

/-- The total generator converges at both ends in each physical energy graph
of the canonical power convention. -/
theorem lowerClock_totalAction_free_graph_tendsto (g : GeneratorLaw p A full)
    (T : Carrier x ϑ w) {B δ C : ℝ} (hB : B ∈ Ioc (0 : ℝ) δ)
    (hsmall : LowerClockSmallGraph x δ C) (out : Bool) (a : ℝ)
    (u : collisionCoreSubmodule x) {v : x.H.E} (hv : Graph x.K.operator u v) :
    let f (t : ℝ) := x.F.free (-t) (totalAction g T B (lowerClock_freeCore t u)) -
      (if out then -Complex.I / 2 else Complex.I / 2) • low x B v
    ∃ z : ℝ → x.H.E, (∀ t, Graph (x.F.energy.power a) (f t) (z t)) ∧
      Tendsto z (times out) (𝓝 0) := by
  dsimp only
  have hk : lowerClock_coreK g u = v := QG.Spectral.graphUnique (lowerClock_coreK_graph g u) hv
  have ht := lowerClock_totalAction_free_tendsto g T hB hsmall out u
  rw [hk] at ht
  have ht' := ht.sub_const ((if out then -Complex.I / 2 else Complex.I / 2) • low x B v)
  rw [sub_self] at ht'
  refine delay_graph_tendsto x.F.energy (S := Ioo 0 B) measurableSet_Ioo hB.1.le ?_ ht' fun t => ?_
  · intro e he
    exact ⟨he.1.le, he.2.le⟩
  · change low x B (_ - _) = _
    have hP (z : x.H.E) : low x B (low x B z) = low x B z :=
      DFunLike.congr_fun (low_idempotent B) z
    rw [map_sub, map_smul, hP]
    rw [show low x B (x.F.free (-t) (totalAction g T B (lowerClock_freeCore t u))) =
      x.F.free (-t) (low x B (totalAction g T B (lowerClock_freeCore t u))) from
        delayFreeCommutation_of_energyProjection x measurableSet_Ioo _ _,
      lowerClock_totalAction_low]

end QG.Scalar.Scattering
