import QG.Scalar.Scattering.Collision.Mixed.MixedPacketSlots
import QG.Scalar.Scattering.AnnularFrames.CellAnnularPhysicalPolynomialSpan
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Absolute integrability of a fixed slot against moving output vectors in an energy band. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ComplexConjugate Topology

namespace QG.Scalar.Scattering

open ScalarModel

open private lowerClock_slot_coords_quasi
  from QG.Scalar.Scattering.LowerClock.LowerClockSlotForm
open private physicalShellCoordinate physicalShellCoordinate_ae
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularPhysicalPolynomialSpan

variable {c : Constants} {x : Realized c} {a d n : ℕ}

/-- The product of the conjugated output spectator component and a fixed test. -/
def clusterSlotTest (x : Realized c) (D : ℝ) (j : Spins (2+d)) (b : Spins n)
    (F : Shell n × (Shell (2+a) × Shell (2+d)) → ℂ) (v : x.H.E)
    (z : Shell n × (Shell (2+a) × Shell (2+d))) : ℂ :=
  conj (spectator x (x.F.energy.P (Iic D) v) z.1 b z.2.2 j) * F z

private def clusterSlotOutputMomentum (c : Constants)
    (z : Shell n × (Shell (2+a) × Shell (2+d))) : Shell (2+d+n) :=
  Fin.append (c.hbar⁻¹ • z.2.2) z.1

private theorem clusterSlotOutputMomentum_quasi (p : Packets x) (a d n : ℕ) :
    QuasiMeasurePreserving (clusterSlotOutputMomentum c (a := a) (d := d) (n := n))
      ((volume : Measure (Shell n)).prod (p.measure (2+a) (2+d))) volume := by
  have hswap : MeasurePreserving (Prod.swap : Shell n × Shell (2+d) → Shell (2+d) × Shell n)
      ((volume : Measure (Shell n)).prod volume) ((volume : Measure (Shell (2+d))).prod volume) :=
    Measure.measurePreserving_swap
  have hAppend := (fin_append_volume_preserving (V := Space3) (2+d) n).comp hswap
  exact hAppend.quasiMeasurePreserving.comp (lowerClock_slot_coords_quasi p a d n).2

/-- Absolute integrability for every output vector gives a uniform linear bound
in its Hilbert norm. The hypotheses concern the actual spectator representatives. -/
theorem clusterSlotPrice (p : Packets x) (D : ℝ) (j : Spins (2+d)) (b : Spins n)
    (F : Shell n × (Shell (2+a) × Shell (2+d)) → ℂ)
    (hI : ∀ v, Integrable (clusterSlotTest x D j b F v)
      ((volume : Measure (Shell n)).prod (p.measure (2+a) (2+d)))) :
    (∀ u v, clusterSlotTest x D j b F (u + v) =ᵐ[
        (volume : Measure (Shell n)).prod (p.measure (2+a) (2+d))]
      clusterSlotTest x D j b F u + clusterSlotTest x D j b F v) ∧
    (∀ u v, clusterSlotTest x D j b F (u - v) =ᵐ[
        (volume : Measure (Shell n)).prod (p.measure (2+a) (2+d))]
      clusterSlotTest x D j b F u - clusterSlotTest x D j b F v) ∧
    ∃ K : ℝ, ∀ v, (∫ z, ‖clusterSlotTest x D j b F v z‖
      ∂(volume : Measure (Shell n)).prod (p.measure (2+a) (2+d))) ≤ K * ‖v‖ := by
  let μ := (volume : Measure (Shell n)).prod (p.measure (2+a) (2+d))
  let T := clusterSlotTest x D j b F
  let P := x.F.energy.P (Iic D)
  let C := (physicalShellCoordinate x (2+d+n) (Fin.append j b)).comp P
  let π := clusterSlotOutputMomentum c (a := a) (d := d) (n := n)
  have hπ : QuasiMeasurePreserving π μ volume := clusterSlotOutputMomentum_quasi p a d n
  let Q (v : x.H.E) (z : Shell n × (Shell (2+a) × Shell (2+d))) : ℂ :=
    conj ((jac c z.2.2 : ℂ) * C v (π z)) * F z
  have hRep (v : x.H.E) : Q v =ᵐ[μ] T v := by
    filter_upwards [hπ.ae (physicalShellCoordinate_ae x (2+d+n) (Fin.append j b) (P v))]
      with z hz
    exact congrArg (fun t : ℂ => conj ((jac c z.2.2 : ℂ) * t) * F z) hz
  have hAdd (u v : x.H.E) : T (u + v) =ᵐ[μ] T u + T v := by
    filter_upwards [hRep (u + v), hRep u, hRep v, hπ.ae (Lp.coeFn_add (C u) (C v))]
      with z huv hu hv hz
    rw [← huv, Pi.add_apply, ← hu, ← hv]
    simp only [Q, map_add C, hz, Pi.add_apply, mul_add, map_add, add_mul]
  have hSub (u v : x.H.E) : T (u - v) =ᵐ[μ] T u - T v := by
    filter_upwards [hRep (u - v), hRep u, hRep v, hπ.ae (Lp.coeFn_sub (C u) (C v))]
      with z huv hu hv hz
    rw [← huv, Pi.sub_apply, ← hu, ← hv]
    simp only [Q, map_sub C, hz, Pi.sub_apply, mul_sub, map_sub, sub_mul]
  have hSmul (r : ℝ) (v : x.H.E) : T (r • v) =ᵐ[μ] r • T v := by
    filter_upwards [hRep (r • v), hRep v, hπ.ae (Lp.coeFn_smul (r : ℂ) (C v))]
      with z hrv hv hz
    rw [← hrv, Pi.smul_apply, ← hv]
    simp only [Q, ← Complex.coe_smul r v, map_smul C, hz, Pi.smul_apply,
      ← Complex.coe_smul r, smul_eq_mul, map_mul, Complex.conj_ofReal]
    ac_rfl

  let G : x.H.E →ₗ[ℝ] Lp ℂ 1 μ :=
    { toFun := fun v => (hI v).toL1 (T v)
      map_add' := fun u v => by
        rw [← Integrable.toL1_add (T u) (T v) (hI u) (hI v)]
        exact (Integrable.toL1_eq_toL1_iff _ _ _ _).mpr (hAdd u v)
      map_smul' := fun r v => by
        rw [RingHom.id_apply, ← Integrable.toL1_smul (T v) (hI v) r]
        exact (Integrable.toL1_eq_toL1_iff _ _ _ _).mpr (hSmul r v) }
  have hG (v : x.H.E) : ⇑(G v) =ᵐ[μ] Q v :=
    (Integrable.coeFn_toL1 (hI v)).trans (hRep v).symm

  -- Pull back a pointwise-convergent subsequence of the output coordinates.
  -- A further subsequence identifies the L¹ limit of the products.
  have hContinuous : Continuous G := by
    apply G.continuous_of_seq_closed_graph
    intro w v y hw hy
    obtain ⟨σ, hσ, hPoint⟩ :=
      (tendstoInMeasure_of_tendsto_Lp ((C.continuous.tendsto v).comp hw)).exists_seq_tendsto_ae
    have hY : Tendsto (fun k => G (w (σ k))) atTop (𝓝 y) := hy.comp hσ.tendsto_atTop
    obtain ⟨τ, hτ, hYPoint⟩ := (tendstoInMeasure_of_tendsto_Lp hY).exists_seq_tendsto_ae
    apply Lp.ext
    filter_upwards [hπ.ae hPoint, hYPoint, ae_all_iff.mpr (fun k => hG (w (σ (τ k)))), hG v]
      with z hz hyz hSeq hValue
    rw [hValue]
    apply tendsto_nhds_unique hyz
    have hMul : Continuous (fun t : ℂ => conj ((jac c z.2.2 : ℂ) * t) * F z) :=
      (Complex.continuous_conj.comp (continuous_const.mul continuous_id)).mul continuous_const
    have hQ : Tendsto (fun k => Q (w (σ (τ k))) z) atTop (𝓝 (Q v z)) :=
      (hMul.tendsto _).comp (hz.comp hτ.tendsto_atTop)
    exact hQ.congr fun k => (hSeq k).symm

  let L : x.H.E →L[ℝ] Lp ℂ 1 μ := ⟨G, hContinuous⟩
  refine ⟨hAdd, hSub, ‖L‖, fun v => ?_⟩
  have hNorm : ‖L v‖ = ∫ z, ‖T v z‖ ∂μ := by
    change ‖(hI v).toL1 (T v)‖ = _
    rw [Integrable.norm_toL1_eq_lintegral_enorm,
      integral_norm_eq_lintegral_enorm (hI v).aestronglyMeasurable]
  exact hNorm ▸ L.le_opNorm v

/-- A finite sum of fixed band-limited input slots provides an integrable
majorant for the moving output slot. The coefficients are fixed real constants. -/
theorem integrable_clusterSlotTest_of_prescribed_sum (p : Packets x) (A : CollisionData)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    {D : ℝ} (hD : 0 ≤ D) (j : Spins (2+d)) (b : Spins n)
    {ι : Type*} (s : Finset ι) (i : ι → Spins (2+a)) (u : ι → x.H.E)
    (hu : ∀ k ∈ s, boundedEnergy x D (u k)) (R : ι → ℝ)
    (F : Shell n × (Shell (2+a) × Shell (2+d)) → ℂ)
    (hF : AEStronglyMeasurable F ((volume : Measure (Shell n)).prod (p.measure (2+a) (2+d))))
    (hDom : ∀ᵐ z ∂((volume : Measure (Shell n)).prod (p.measure (2+a) (2+d))),
      ‖F z‖ ≤ ∑ k ∈ s, R k *
        ‖prescribedBlock A c true (2+a) (2+d) z.2.1 z.2.2 (i k) j *
          spectator x (u k) z.1 b z.2.1 (i k)‖) :
    ∀ v, Integrable (clusterSlotTest x D j b F v)
      ((volume : Measure (Shell n)).prod (p.measure (2+a) (2+d))) := by
  intro v
  let X := Shell n × (Shell (2+a) × Shell (2+d))
  let μ := (volume : Measure (Shell n)).prod (p.measure (2+a) (2+d))
  let P := x.F.energy.P (Iic D)
  let W (z : X) := conj (spectator x (P v) z.1 b z.2.2 j)
  let M (k : ι) (z : X) :=
    prescribedBlock A c true (2+a) (2+d) z.2.1 z.2.2 (i k) j *
      spectator x (u k) z.1 b z.2.1 (i k)
  have hV : boundedEnergy x D (P v) := by
    change (P * P) v = P v
    dsimp only [P]
    rw [← x.F.energy.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hπ := clusterSlotOutputMomentum_quasi p a d n
  have hWave := ((x.F.valid (2+d+n) (P v)).1 (Fin.append j b)).aestronglyMeasurable
  have hJac : Measurable (fun z : X => (jac c z.2.2 : ℂ)) := by
    unfold jac
    fun_prop
  have hW : AEStronglyMeasurable W μ :=
    (hJac.aestronglyMeasurable.mul (hWave.comp_quasiMeasurePreserving hπ)).star
  let := conservation_sigmaFinite (p.coarea (2+a) (2+d) (by omega) (by omega))
  have hswap : MeasurePreserving (Prod.swap : X → (Shell (2+a) × Shell (2+d)) × Shell n)
      μ ((p.measure (2+a) (2+d)).prod volume) :=
    Measure.measurePreserving_swap
  have hTerm (k : ι) (hk : k ∈ s) : Integrable (fun z => W z * M k z) μ := by
    have h := integrable_cartesianSpectatorEntry_prescribed p A hA hS hrows
      (u k) (P v) hD (hu k hk) hV a d n (i k) j b
    have hComp := hswap.integrable_comp_of_integrable h
    change Integrable (fun z : X =>
      cartesianSpectatorEntry x (prescribedBlock A c true) a d n (u k) (P v) (i k) j b (Prod.swap z))
      μ at hComp
    simpa only [cartesianSpectatorEntry, Prod.fst_swap, Prod.snd_swap, mul_assoc, W, M] using hComp
  have hMajorant : Integrable (fun z => ∑ k ∈ s, R k * ‖W z * M k z‖) μ :=
    integrable_finsetSum s fun k hk => (hTerm k hk).norm.const_mul (R k)
  change Integrable (fun z => W z * F z) μ
  apply hMajorant.mono' (hW.mul hF)
  filter_upwards [hDom] with z hz
  change ‖F z‖ ≤ ∑ k ∈ s, R k * ‖M k z‖ at hz
  calc
    ‖W z * F z‖ = ‖W z‖ * ‖F z‖ := norm_mul _ _
    _ ≤ ‖W z‖ * ∑ k ∈ s, R k * ‖M k z‖ := mul_le_mul_of_nonneg_left hz (norm_nonneg _)
    _ = ∑ k ∈ s, R k * ‖W z * M k z‖ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [norm_mul (W z) (M k z)]
      ring

/-- A single prescribed input slot suffices to dominate the fixed test. -/
theorem integrable_clusterSlotTest_of_prescribed (p : Packets x) (A : CollisionData)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    {D : ℝ} (hD : 0 ≤ D) (i : Spins (2+a)) (j : Spins (2+d)) (b : Spins n)
    (u : x.H.E) (hu : boundedEnergy x D u)
    (F : Shell n × (Shell (2+a) × Shell (2+d)) → ℂ)
    (hF : AEStronglyMeasurable F ((volume : Measure (Shell n)).prod (p.measure (2+a) (2+d))))
    (hDom : ∀ᵐ z ∂((volume : Measure (Shell n)).prod (p.measure (2+a) (2+d))),
      ‖F z‖ ≤ ‖prescribedBlock A c true (2+a) (2+d) z.2.1 z.2.2 i j *
        spectator x u z.1 b z.2.1 i‖) :
    ∀ v, Integrable (clusterSlotTest x D j b F v)
      ((volume : Measure (Shell n)).prod (p.measure (2+a) (2+d))) := by
  apply integrable_clusterSlotTest_of_prescribed_sum p A hA hS hrows hD j b
    (Finset.univ : Finset Unit) (fun _ => i) (fun _ => u) (fun _ _ => hu) (fun _ => 1) F hF
  simpa using hDom

end QG.Scalar.Scattering
