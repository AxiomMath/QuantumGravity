import QG.Scalar.Scattering.Clustering.ClusterMixedIntegral
import QG.Scalar.Scattering.Clustering.ClusterPowerDense
import QG.Scalar.Scattering.Clustering.ClusterSlotPrice
import QG.Scalar.Scattering.Collision.Generators.BlockMeasurable

/-! Decay of mixed assignments in an active collision slot. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ComplexConjugate Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson
open private orderedCount_wave_same from QG.Scalar.Scattering.Products.OrderedPower
open private lowerClock_slot_coords_quasi from QG.Scalar.Scattering.LowerClock.LowerClockSlotForm

variable {c : Constants} {x : Realized c} {a d : ℕ}

local notation "X" => Shell 0 × (Shell (2+a) × Shell (2+d))
local notation "μ[" p "]" => Measure.prod (volume : Measure (Shell 0)) (Packets.measure p (2+a) (2+d))

private theorem clusterActive_amplitude_sum {ι : Type*} (s : Finset ι) (u : ι → Amp)
    (hu : ∀ i, Amplitude (u i)) : Amplitude (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_amplitude
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact amplitude_add (hu i) ih

private theorem clusterActive_wave (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (p : Packets x) (i : Spins (2+a)) (b : Spins 0) {g : Amp} (hg : Amplitude g) :
    (fun z : X => spectator x (orderedCount S (2+a) (S.expVec g)) z.1 b z.2.1 i) =ᵐ[μ[p]]
      (fun z => ((jac c z.2.1 : ℂ) / (Real.sqrt (2+a).factorial : ℂ)) *
        ∏ l, g (c.hbar⁻¹ • z.2.1 l) (i l)) := by
  have hSwap : MeasurePreserving
      (Prod.swap : Shell 0 × Shell (2+a) → Shell (2+a) × Shell 0)
      ((volume : Measure (Shell 0)).prod volume) ((volume : Measure (Shell (2+a))).prod volume) :=
    Measure.measurePreserving_swap
  have hπ := ((fin_append_volume_preserving (V := Space3) (2+a) 0).comp hSwap).quasiMeasurePreserving.comp
    (lowerClock_slot_coords_quasi p a d 0).1
  have h := (orderedCount_wave_same S (2+a) (S.expVec g)).trans (S.exponential hg (2+a))
  filter_upwards [hπ.ae h] with z hz
  change S.wave (2+a) (orderedCount S (2+a) (S.expVec g)) (Fin.append (m := 2+a) (n := 0) (c.hbar⁻¹ • z.2.1) z.1) =
    exponentialSector g (2+a) (Fin.append (m := 2+a) (n := 0) (c.hbar⁻¹ • z.2.1) z.1) at hz
  simp only [spectator, invariant, hF, Sectors.fock]
  change (jac c z.2.1 : ℂ) *
    S.wave (2+a) (orderedCount S (2+a) (S.expVec g)) (Fin.append (m := 2+a) (n := 0)
      (c.hbar⁻¹ • z.2.1) z.1) (Fin.append (m := 2+a) (n := 0) i b) = _
  have hMom : Fin.append (m := 2+a) (n := 0) (c.hbar⁻¹ • z.2.1) z.1 =
      c.hbar⁻¹ • z.2.1 := by
    funext l
    exact Fin.append_left _ _ l
  have hSpin : Fin.append (m := 2+a) (n := 0) i b = i := by
    funext l
    exact Fin.append_left _ _ l
  rw [congrFun hz (Fin.append (m := 2+a) (n := 0) i b), exponentialSector, hMom, hSpin]
  simp only [Pi.smul_apply]
  ring

private theorem clusterActive_incoming (p : Packets x) :
    QuasiMeasurePreserving (fun z : X => c.hbar⁻¹ • z.2.1) μ[p] volume := by
  let co := p.coarea (2+a) (2+d) (by omega) (by omega)
  let : SigmaFinite (p.measure (2+a) (2+d)) := conservation_sigmaFinite co
  exact ((Measure.quasiMeasurePreserving_smul (volume : Measure (Shell (2+a)))
    (inv_ne_zero c.quantum.ne')).comp (ae_shell_projections co (local_marginals co)).1).comp
    Measure.quasiMeasurePreserving_snd

/-- For a bounded moving output test, the mixed part of an active incoming
coherent power vanishes under pairwise spacelike separation. -/
theorem clusterActive_slot_tendsto (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (p : Packets x) (A : CollisionData) (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2)
    (hrows : LowerOrdinaryRows p A) {k : ℕ} (i : Spins (2+a)) (j : Spins (2+d))
    (b : Spins 0) (f : Fin k → Amp) (hf : ∀ i, Amplitude (f i))
    {R : ℝ} (hR : 0 ≤ R) (hSupp : ∀ i, ∀ q : Space3, R < ‖q‖ → f i q = 0)
    (y : ℕ → Fin k → Four) (hSep : ∀ i j, i ≠ j →
      Tendsto (fun m => minkowski (y m i - y m j) (y m i - y m j)) atTop atTop)
    (v : ℕ → x.H.E) {B : ℝ} (hv : ∀ m, ‖v m‖ ≤ B)
    (hMaj : ∃ t : Finset (Fin k → ℂ), ∃ C : ℝ,
      ∀ (w : Fin (2+a) → Fin k → ℂ) (σ : Fin (2+a) → Fin k),
        ‖∏ l, w l (σ l)‖ ≤ ∑ z ∈ t, C * ‖∏ l, ∑ h, z h * w l h‖) :
    let D := ((2+a : ℕ) : ℝ) * (c.hbar * R)
    let g (m : ℕ) (h : Fin k) := translateAmp (y m h) (f h)
    let U (u : Amp) := orderedCount S (2+a) (S.expVec u)
    let I (m : ℕ) (u : x.H.E) := ∫ z, clusterSlotTest x D j b
      (fun z => prescribedBlock A c true (2+a) (2+d) z.2.1 z.2.2 i j *
        spectator x u z.1 b z.2.1 i) (v m) z ∂μ[p]
    Tendsto (fun m => I m (U (∑ h, g m h)) - ∑ h, I m (U (g m h))) atTop (𝓝 0) := by
  classical
  intro D g U I
  let W (u : x.H.E) (z : X) := conj (spectator x (x.F.energy.P (Iic D) u) z.1 b z.2.2 j)
  let K (z : X) := prescribedBlock A c true (2+a) (2+d) z.2.1 z.2.2 i j
  let L (z : X) := K z * ((jac c z.2.1 : ℂ) / (Real.sqrt (2+a).factorial : ℂ))
  let w (z : X) (l : Fin (2+a)) (h : Fin k) := f h (c.hbar⁻¹ • z.2.1 l) (i l)
  let F (σ : Fin (2+a) → Fin k) (z : X) := L z * ∏ l, w z l (σ l)
  let T (σ : Fin (2+a) → Fin k) := clusterSlotTest x D j b (F σ)
  let P (m : ℕ) (σ : Fin (2+a) → Fin k) (z : X) :=
    clusterPhase c (fun l => y m (σ l)) z.2.1
  let J (m : ℕ) (σ : Fin (2+a) → Fin k) (z : X) := T σ (v m) z * P m σ z
  let e : Fin k ↪ (Fin (2+a) → Fin k) :=
    ⟨fun h _ => h, fun h₁ h₂ he => congrFun he 0⟩
  let pure : Finset (Fin (2+a) → Fin k) := Finset.univ.map e
  let mixed : Finset (Fin (2+a) → Fin k) := Finset.univ \ pure
  have hD : 0 ≤ D := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg c.quantum.le hR)
  have hL : Measurable L := by
    refine ((measurable_prescribedBlock A c true i j).comp measurable_snd).mul
      (Measurable.div_const ?_ _)
    unfold jac
    fun_prop
  have hFmeas (σ : Fin (2+a) → Fin k) : AEStronglyMeasurable (F σ) μ[p] :=
    hL.aestronglyMeasurable.mul
      ((product_mem (fun l => hf (σ l)) i).aestronglyMeasurable.comp_quasiMeasurePreserving
        (clusterActive_incoming p))
  -- The finite majorant uses coherent powers of linear combinations of the original amplitudes.
  obtain ⟨t, C, hC⟩ := hMaj
  let q (z : Fin k → ℂ) : Amp := ∑ h, z h • f h
  have hq (z : Fin k → ℂ) : Amplitude (q z) :=
    clusterActive_amplitude_sum _ _ (fun h => amplitude_smul _ (hf h))
  have hqSupp (z : Fin k → ℂ) (u : Space3) (hu : R < ‖u‖) : q z u = 0 := by
    simp only [q, Finset.sum_apply, Pi.smul_apply, hSupp _ _ hu, smul_zero, Finset.sum_const_zero]
  have hqEnergy (z : Fin k → ℂ) : boundedEnergy x D (U (q z)) :=
    clusterPower_boundedEnergy S hF (hq z) (hqSupp z)
  have hqWave (z : Fin k → ℂ) :
      (fun u : X => K u * spectator x (U (q z)) u.1 b u.2.1 i) =ᵐ[μ[p]]
        (fun u => L u * ∏ l, ∑ h, z h * w u l h) := by
    filter_upwards [clusterActive_wave S hF p i b (hq z)] with u hu
    simp only [U, L, hu, mul_assoc, q, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w]
  have hI (σ : Fin (2+a) → Fin k) (u : x.H.E) : Integrable (T σ u) μ[p] := by
    refine integrable_clusterSlotTest_of_prescribed_sum p A hA hS hrows hD j b t
      (fun _ => i) (fun z => U (q z)) (fun z _ => hqEnergy z) (fun _ => C) (F σ) (hFmeas σ) ?_ u
    have hWaves := ae_all_iff.mpr (fun (l : t) => hqWave l.1)
    filter_upwards [hWaves] with z hz
    change ‖F σ z‖ ≤ ∑ l ∈ t, C * ‖K z * spectator x (U (q l)) z.1 b z.2.1 i‖
    have hEq : (∑ l ∈ t, C * ‖K z * spectator x (U (q l)) z.1 b z.2.1 i‖) =
        ∑ l ∈ t, C * (‖L z‖ * ‖∏ h, ∑ u, l u * w z h u‖) := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [hz ⟨l, hl⟩, norm_mul]
    rw [hEq]
    simp only [F, norm_mul]
    calc
      _ ≤ ‖L z‖ * ∑ l ∈ t, C * ‖∏ h, ∑ u, l u * w z h u‖ :=
        mul_le_mul_of_nonneg_left (hC (w z) σ) (norm_nonneg _)
      _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have hJ (m : ℕ) (σ : Fin (2+a) → Fin k) : Integrable (J m σ) μ[p] := by
    have hm : Measurable (P m σ) :=
      (clusterPhase_measurable c (fun l => y m (σ l))).comp measurable_snd.fst
    refine (hI σ (v m)).mono ((hI σ (v m)).aestronglyMeasurable.mul hm.aestronglyMeasurable)
      (.of_forall fun z => ?_)
    simp only [J, norm_mul, P, clusterPhase_norm, mul_one, le_refl]
  have hLimit (σ : Fin (2+a) → Fin k) (hσ : σ ∈ mixed) :
      Tendsto (fun m => ∫ z, J m σ z ∂μ[p]) atTop (𝓝 0) := by
    have hNonconstant : ∃ l, σ l ≠ σ 0 := by
      by_contra! hConstant
      exact (Finset.mem_sdiff.mp hσ).2
        (Finset.mem_map.mpr ⟨σ 0, Finset.mem_univ _, funext fun l => (hConstant l).symm⟩)
    obtain ⟨l, hl⟩ := hNonconstant
    obtain ⟨hAdd, hSub, K₀, hBound⟩ := clusterSlotPrice p D j b (F σ) (hI σ)
    exact clusterMixedIntegral_tendsto p (fun m l => y m (σ l)) l 0 (hSep _ _ hl)
      (T σ) (hI σ) hAdd hSub hBound (F σ)
      (fun u s q => conj (spectator x (x.F.energy.P (Iic D) u) s b q j))
      (fun _ _ => rfl) v hv
  have hg (m : ℕ) (h : Fin k) : Amplitude (g m h) := translate_valid _ (hf h)
  have hSum (m : ℕ) : Amplitude (∑ h, g m h) :=
    clusterActive_amplitude_sum _ _ (hg m)
  have hTerm (m : ℕ) (σ : Fin (2+a) → Fin k) (z : X) :
      (∏ l, g m (σ l) (c.hbar⁻¹ • z.2.1 l) (i l)) =
        (∏ l, w z l (σ l)) * P m σ z := by
    simp only [g, translateAmp, w, P, clusterPhase, Finset.prod_mul_distrib]
    exact mul_comm _ _
  have hAll (m : ℕ) : I m (U (∑ h, g m h)) = ∑ σ, ∫ z, J m σ z ∂μ[p] := by
    rw [← integral_finsetSum Finset.univ (fun σ _ => hJ m σ)]
    apply integral_congr_ae
    filter_upwards [clusterActive_wave S hF p i b (hSum m)] with z hz
    change W (v m) z *
      (K z * spectator x (U (∑ h, g m h)) z.1 b z.2.1 i) = _
    rw [show spectator x (U (∑ h, g m h)) z.1 b z.2.1 i = _ from hz]
    simp only [Finset.sum_apply, Fintype.prod_sum, hTerm, J, T, clusterSlotTest,
      W, F, L, mul_assoc, Finset.mul_sum]
  have hPure (m : ℕ) (h : Fin k) : I m (U (g m h)) = ∫ z, J m (e h) z ∂μ[p] := by
    apply integral_congr_ae
    filter_upwards [clusterActive_wave S hF p i b (hg m h)] with z hz
    change W (v m) z * (K z * spectator x (U (g m h)) z.1 b z.2.1 i) = J m (e h) z
    rw [show spectator x (U (g m h)) z.1 b z.2.1 i = _ from hz]
    rw [show (∏ l, g m h (c.hbar⁻¹ • z.2.1 l) (i l)) =
      (∏ l, w z l (e h l)) * P m (e h) z from hTerm m (e h) z]
    simp only [J, T, clusterSlotTest, W, F, L, mul_assoc]
  -- The subtracted powers are exactly the constant assignments in the expansion.
  have hExpand (m : ℕ) :
      I m (U (∑ h, g m h)) - ∑ h, I m (U (g m h)) =
        ∑ σ ∈ mixed, ∫ z, J m σ z ∂μ[p] := by
    simp_rw [hAll, hPure]
    have hMap : (∑ σ ∈ pure, ∫ z, J m σ z ∂μ[p]) =
        ∑ h, ∫ z, J m (e h) z ∂μ[p] := Finset.sum_map _ _ _
    rw [← hMap, ← Finset.sum_sdiff (Finset.subset_univ pure) (f := fun σ => ∫ z, J m σ z ∂μ[p]),
      add_sub_cancel_right]
  simp_rw [hExpand]
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum mixed hLimit

end QG.Scalar.Scattering
