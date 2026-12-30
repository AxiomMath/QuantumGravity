import QG.Scalar.Scattering.LowerClock.LowerClockFullEnds
import QG.Scalar.Scattering.LowerClock.LowerClockBandMeasurable
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Bare angular reconstruction on the spectator and conserving measures. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass
open Canonical.LowerClock (cut)

variable {c : Constants} {x : Realized c}

open private leftCartesian rightCartesian measurable_jac from QG.Scalar.Scattering.LowerClock.LiftIntegrability

private theorem lowerClock_liftElement_activeSum (p : Packets x) (Q : BlockLaw)
    (N : ℕ) (u v : x.H.E) :
    liftElement p Q N u v =
      ∑ a ∈ Finset.Icc 2 N, ∑ s ∈ Finset.Icc 2 N, ∑ n ∈ Finset.range (min a s-1),
        RadialForms.lifted x (RadialForms.entry p (Q (a-n) (s-n))) n u v := by
  have hsub : Finset.Icc 2 N ⊆ Finset.range (N+1) := fun _ ha =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp ha).2)
  unfold liftElement
  symm
  calc
    _ = ∑ a ∈ Finset.Icc 2 N, ∑ s ∈ Finset.Icc 2 N, ∑ n ∈ Finset.range (min a s+1),
        lifted p Q (a-n) (s-n) n u v := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro s hs
      calc
        _ = ∑ n ∈ Finset.range (min a s-1), lifted p Q (a-n) (s-n) n u v := by
          apply Finset.sum_congr rfl
          intro n hn
          have h := Finset.mem_range.mp hn
          have h' : 2 ≤ a-n ∧ 2 ≤ s-n := by omega
          simp only [lifted, ite_eq_left h', RadialForms.lifted, RadialForms.entry, RadialForms.coefficient]
        _ = _ := by
          apply Finset.sum_subset (Finset.range_mono (by omega))
          intro n _ hn
          have hz : ¬(2 ≤ a-n ∧ 2 ≤ s-n) := by
            intro h
            exact hn (Finset.mem_range.mpr (by omega))
          simp only [lifted, ite_eq_right hz]
    _ = ∑ a ∈ Finset.Icc 2 N, ∑ s ∈ Finset.range (N+1), ∑ n ∈ Finset.range (min a s+1),
        lifted p Q (a-n) (s-n) n u v := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_subset hsub
      intro s hs hs'
      have h : s < 2 := by
        by_contra hs''
        exact hs' (Finset.mem_Icc.mpr ⟨by omega, Nat.le_of_lt_succ (Finset.mem_range.mp hs)⟩)
      exact Finset.sum_eq_zero fun n _ => ite_eq_right (by omega)
    _ = _ := by
      apply Finset.sum_subset hsub
      intro a ha ha'
      have h : a < 2 := by
        by_contra ha''
        exact ha' (Finset.mem_Icc.mpr ⟨by omega, Nat.le_of_lt_succ (Finset.mem_range.mp ha)⟩)
      exact Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun n _ => ite_eq_right (by omega)

/-- It is enough to reconstruct each bare lifted slot on the same two
columns. The finite occupation sums and the canonical lift agree exactly. -/
theorem lowerClock_bareEntries_of_lift (p : Packets x) (A : CollisionData)
    (d : ActiveBands.Data) (N : ℕ) (u v : x.H.E)
    (h : ∀ r s n, 2 ≤ r → 2 ≤ s →
      HasSum (fun b => RadialForms.lifted x (RadialForms.entry p (ActiveBands.block d A c b r s)) n u v)
        (RadialForms.lifted x (RadialForms.entry p (prescribedBlock A c true r s)) n u v)) :
    HasSum (fun b =>
      ∑ a ∈ Finset.Icc 2 N, ∑ s ∈ Finset.Icc 2 N, ∑ n ∈ Finset.range (min a s-1),
        RadialForms.lifted x (RadialForms.entry p (ActiveBands.block d A c b (a-n) (s-n))) n u v)
      (liftElement p (prescribedBlock A c true) N u v) := by
  rw [lowerClock_liftElement_activeSum]
  apply hasSum_sum
  intro a ha
  apply hasSum_sum
  intro s hs
  apply hasSum_sum
  intro n hn
  have hns := Finset.mem_range.mp hn
  exact h (a-n) (s-n) n (by omega) (by omega)

private abbrev bareLiftMeasure (p : Packets x) (r s n : ℕ) :=
  (volume : Measure (Shell n)).prod (p.measure r s)

private theorem bare_spectatorColumn_aestronglyMeasurable (p : Packets x)
    {r s n : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (M : BlockLaw)
    (hm : ∀ i j, Measurable (fun z : Shell r × Shell s => M r s z.1 z.2 i j))
    (u v : x.H.E) (a : Spins n) :
    AEStronglyMeasurable (fun z : Shell n × (Shell r × Shell s) =>
      spectatorColumn M r s n u v a z.1 z.2) (bareLiftMeasure p r s n) := by
  let ν : Measure (Shell n) := volume
  let μ := p.measure r s
  have : SigmaFinite μ := conservation_sigmaFinite (p.coarea r s hr hs)
  obtain ⟨hL, hR⟩ := ae_shell_projections (p.coarea r s hr hs) (local_marginals (p.coarea r s hr hs))
  let l := leftCartesian c (r := r) (s := s)
  let q := rightCartesian c (r := r) (s := s)
  have hlQ : Measure.QuasiMeasurePreserving l μ volume :=
    (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell r)) (inv_ne_zero c.quantum.ne')).comp hL
  have hqQ : Measure.QuasiMeasurePreserving q μ volume :=
    (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell s)) (inv_ne_zero c.quantum.ne')).comp hR
  let νid := (MeasurePreserving.id ν).quasiMeasurePreserving
  unfold spectatorColumn contraction
  apply Finset.aestronglyMeasurable_fun_sum
  intro i _
  apply Finset.aestronglyMeasurable_fun_sum
  intro j _
  have hU := (wave_append_cartesian_memLp u (Fin.append i a)).aestronglyMeasurable
  have hV := (wave_append_cartesian_memLp v (Fin.append j a)).aestronglyMeasurable
  have hU' := hU.comp_quasiMeasurePreserving (QuasiMeasurePreserving.prodMap νid hlQ)
  have hV' := hV.comp_quasiMeasurePreserving (QuasiMeasurePreserving.prodMap νid hqQ)
  have hjL := Complex.continuous_ofReal.measurable.comp
    ((measurable_jac c r).comp (measurable_snd.fst : Measurable fun z : Shell n × (Shell r × Shell s) => z.2.1))
  have hjR := Complex.continuous_ofReal.measurable.comp
    ((measurable_jac c s).comp (measurable_snd.snd : Measurable fun z : Shell n × (Shell r × Shell s) => z.2.2))
  exact ((((hjR.aestronglyMeasurable.mul hV').star).mul
    ((hm i j).comp measurable_snd).aestronglyMeasurable).mul
    (hjL.aestronglyMeasurable.mul hU'))

private theorem angular_eventually_zero (d : ActiveBands.Data) (t : ℝ) :
    ∀ᶠ k in atTop, d.angular k t = 0 := by
  obtain ⟨l, L, hl, hL, hSupp⟩ := d.support
  by_cases ht : 0 < t
  · have h := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 4⁻¹) (by norm_num : (4⁻¹ : ℝ) < 1)
    have h' : Tendsto (fun k => L * ActiveBands.dyad k) atTop (𝓝 0) := by
      simpa only [ActiveBands.dyad, mul_zero] using h.const_mul L
    filter_upwards [h'.eventually_lt_const ht, eventually_ge_atTop (1 : ℕ)] with k hk hk₀
    by_contra he
    exact (not_lt_of_ge ((hSupp k t he).2.resolve_left (by omega))) hk
  · exact Eventually.of_forall fun k => by
      by_contra he
      have h : 0 < l * ActiveBands.dyad k := mul_pos hl (by unfold ActiveBands.dyad; positivity)
      exact ht (h.trans_le (hSupp k t he).1)

private theorem weightedMark_eventually_zero (d : ActiveBands.Data) (A : CollisionData)
    (o : Bool) (p : Shell 2) (q : Shell 3) (i : Spins 2) (j : Spins 3) :
    ∀ᶠ k in atTop, ActiveBands.weightedMark A c o (d.angular k) p q i j = 0 := by
  filter_upwards [eventually_all.mpr fun a => angular_eventually_zero d (ActiveBands.markDistance o p q a)]
    with k hk
  simp only [ActiveBands.weightedMark, hk, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero]

private theorem block_eventually_zero (d : ActiveBands.Data) (A : CollisionData)
    {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (p : Shell r) (q : Shell s)
    (i : Spins r) (j : Spins s) :
    ∀ᶠ b in atTop, ActiveBands.block d A c b r s p q i j = 0 := by
  have hBoth : ∀ᶠ k in atTop,
      ActiveBands.originalLaw A c (d.angular k) r s p q i j = 0 ∧
      ActiveBands.otherLaw A c (d.angular k) r s p q i j = 0 := by
    obtain ⟨r, rfl⟩ : ∃ a, r = a+2 := ⟨r-2, by omega⟩
    obtain ⟨s, rfl⟩ : ∃ a, s = a+2 := ⟨s-2, by omega⟩
    rcases r with _ | _ | r <;> rcases s with _ | _ | s
    all_goals try exact Eventually.of_forall fun _ => ⟨rfl, rfl⟩
    · filter_upwards [angular_eventually_zero d (ActiveBands.pairDistance p q i j)] with k hk
      refine ⟨?_, rfl⟩
      simp only [ActiveBands.originalLaw, hk, Complex.ofReal_zero, zero_mul]
    · exact (weightedMark_eventually_zero (c := c) d A true p q i j).and
          (weightedMark_eventually_zero (c := c) d A false p q i j)
    · filter_upwards [weightedMark_eventually_zero (c := c) d A true q p j i,
        weightedMark_eventually_zero (c := c) d A false q p j i] with k h₁ h₂
      simp only [ActiveBands.originalLaw, ActiveBands.otherLaw, h₁, h₂, map_zero, and_self]
  obtain ⟨N, hN⟩ := eventually_atTop.mp hBoth
  apply eventually_atTop.mpr
  refine ⟨2*N+1, fun b hb => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, b = k+1 := ⟨b-1, by omega⟩
  have hk : N ≤ k/2 := by omega
  by_cases he : k % 2 = 0
  · simpa only [ActiveBands.block, he, ↓reduceIte] using (hN _ hk).1
  · simpa only [ActiveBands.block, he, ↓reduceIte] using (hN _ hk).2

private theorem summable_bare_spectatorColumn (d : ActiveBands.Data) (A : CollisionData)
    {r s n : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (u v : x.H.E) (i : Spins n)
    (z : Shell n × (Shell r × Shell s)) :
    Summable (fun b => ‖spectatorColumn (ActiveBands.block d A c b) r s n u v i z.1 z.2‖) := by
  have hb : ∀ᶠ k in atTop, ∀ (a : Spins r) (b : Spins s),
      ActiveBands.block d A c k r s z.2.1 z.2.2 a b = 0 :=
    eventually_all.mpr fun a => eventually_all.mpr fun b =>
      block_eventually_zero (c := c) d A hr hs z.2.1 z.2.2 a b
  obtain ⟨N, hN⟩ := eventually_atTop.mp hb
  refine summable_of_ne_finset_zero (s := Finset.range N) fun b hb' => ?_
  have h : N ≤ b := Nat.le_of_not_gt (fun hh => hb' (Finset.mem_range.mpr hh))
  simp only [spectatorColumn, contraction, hN b h, mul_zero, zero_mul, Finset.sum_const_zero, norm_zero]

/-- Pointwise angular reconstruction can be integrated on the exact
spectator product measure under its absolute L¹ envelope. -/
theorem lowerClock_bareLift_hasSum (p : Packets x) (A : CollisionData) (d : ActiveBands.Data)
    {r s n : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (u v : x.H.E)
    (hpoles : ∀ᵐ z ∂p.measure r s, ActiveBands.OffPairPoles r s z.1 z.2)
    (hDom : ∀ i : Spins n, Integrable (fun z : Shell n × (Shell r × Shell s) =>
      ∑' b, ‖spectatorColumn (ActiveBands.block d A c b) r s n u v i z.1 z.2‖)
      (bareLiftMeasure p r s n)) :
    HasSum (fun b => RadialForms.lifted x (RadialForms.entry p (ActiveBands.block d A c b r s)) n u v)
      (RadialForms.lifted x (RadialForms.entry p (prescribedBlock A c true r s)) n u v) := by
  have : SigmaFinite (p.measure r s) := conservation_sigmaFinite (p.coarea r s hr hs)
  let μ := bareLiftMeasure p r s n
  let F (b : ℕ) (i : Spins n) (z : Shell n × (Shell r × Shell s)) :=
    spectatorColumn (ActiveBands.block d A c b) r s n u v i z.1 z.2
  let f (i : Spins n) (z : Shell n × (Shell r × Shell s)) :=
    spectatorColumn (prescribedBlock A c true) r s n u v i z.1 z.2
  have hp := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Shell n))) (ν := p.measure r s)).ae
    (ActiveBands.reconstruct_ae d A c hr hs (p.coarea r s hr hs) hpoles)
  have hPoint (i : Spins n) : ∀ᵐ z ∂μ, HasSum (fun b => F b i z) (f i z) := by
    filter_upwards [hp] with z hz
    unfold F f spectatorColumn contraction
    apply hasSum_sum
    intro a _
    apply hasSum_sum
    intro j _
    exact ((hz.2 a j).mul_left _).mul_right _
  have hBand (b : ℕ) (i : Spins n) : Integrable (F b i) μ := by
    apply (hDom i).mono'
      (bare_spectatorColumn_aestronglyMeasurable p hr hs (ActiveBands.block d A c b)
        (measurable_lowerClock_block d A c b r s hr hs) u v i)
    exact ae_of_all _ fun z =>
      (summable_bare_spectatorColumn d A hr hs u v i z).le_tsum b (fun _ _ => norm_nonneg _)
  have hFull (i : Spins n) : Integrable (f i) μ := by
    apply (hDom i).mono'
      (bare_spectatorColumn_aestronglyMeasurable p hr hs (prescribedBlock A c true)
        (measurable_prescribedBlock A c true) u v i)
    filter_upwards [hPoint i] with z hz
    change ‖f i z‖ ≤ ∑' b, ‖F b i z‖
    rw [← hz.tsum_eq]
    exact norm_tsum_le_tsum_norm (summable_bare_spectatorColumn d A hr hs u v i z)
  have hSum (i : Spins n) := hasSum_integral_of_dominated_convergence (μ := μ)
    (F := fun b => F b i) (f := f i) (fun b z => ‖F b i z‖)
    (fun b => (hBand b i).aestronglyMeasurable) (fun _ => Eventually.of_forall fun _ => le_rfl)
    (ae_of_all _ (summable_bare_spectatorColumn d A hr hs u v i)) (hDom i) (hPoint i)
  have hFiber (i : Spins n) :
      HasSum (fun b => ∫ k : Shell n, ∫ z, F b i (k,z) ∂p.measure r s)
        (∫ k : Shell n, ∫ z, f i (k,z) ∂p.measure r s) := by
    have hL (b : ℕ) :
        (∫ z, F b i z ∂μ) = ∫ k : Shell n, ∫ z, F b i (k,z) ∂p.measure r s :=
      integral_prod _ (hBand b i)
    have hR : (∫ z, f i z ∂μ) = ∫ k : Shell n, ∫ z, f i (k,z) ∂p.measure r s :=
      integral_prod _ (hFull i)
    simpa only [hL, hR] using hSum i
  exact (hasSum_sum (fun i _ => hFiber i)).mul_left _

/-- The absolute angular mass on each physical finite-count test is the
remaining integral condition for the graph-valued strong limits. -/
theorem lowerClock_hasFreeEnds_of_bareEnvelope (p : Packets x) (A : CollisionData)
    (d : ActiveBands.Data) (ϑ : Cutoff) (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2)
    (hrows : LowerOrdinaryRows p A) (g : GeneratorLaw p A true)
    (hpoles : ∀ r s, 2 ≤ r → 2 ≤ s →
      ∀ᵐ z ∂p.measure r s, ActiveBands.OffPairPoles r s z.1 z.2) :
    ∃ E > (0 : ℝ), ∀ B ∈ Ioc 0 E,
      (∀ N (u v : collisionCoreSubmodule x), finiteCount x N u → finiteCount x N v →
        ∀ r s n, 2 ≤ r → 2 ≤ s → ∀ i : Spins n,
          Integrable (fun z : Shell n × (Shell r × Shell s) =>
            ∑' b, ‖spectatorColumn (ActiveBands.block d A c b) r s n
              (cut x B N u) (cut x B N v) i z.1 z.2‖)
            (bareLiftMeasure p r s n)) →
      ∀ G : LowerClockGatedOperator p A ϑ d B, G.HasFreeEnds := by
  obtain ⟨E, hE, hs⟩ := lowerClock_hasFreeEnds_of_bareEntries p A d ϑ hA hS hrows g
  refine ⟨E, hE, fun B hB hDom => hs B hB ?_⟩
  intro N u v hu hv
  apply lowerClock_bareEntries_of_lift
  intro r s n hr hs
  exact lowerClock_bareLift_hasSum p A d hr hs _ _ (hpoles r s hr hs)
    (hDom N u v hu hv r s n hr hs)

end QG.Scalar.Scattering
