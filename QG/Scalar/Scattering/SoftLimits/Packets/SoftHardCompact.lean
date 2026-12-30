import QG.Scalar.Scattering.Clustering.FastCubicCompact
import QG.Scalar.Scattering.SoftLimits.Packets.HardCartesian
import QG.Scalar.Scattering.Products.OrderedPacketLinear
import QG.Scalar.Scattering.SoftLimits.Packets.SoftBandNorm
import QG.Scalar.Scattering.SoftLimits.Packets.SoftBandTriangle
import QG.Scalar.Scattering.SoftLimits.Packets.SoftHardOutput
import QG.Scalar.Scattering.SoftLimits.Packets.SoftIncidentDecay

/-! Precompactness of the injected outgoing hard tree sections. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Scattering

open ScalarModel

open private softBand_sub softBand_triangle from QG.Scalar.Scattering.SoftLimits.Packets.SoftBandTriangle
open private softTreeKernel_tendsto from QG.Scalar.Scattering.SoftLimits.Packets.SoftIncidentDecay

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private theorem softHard_cauchy_subseq {c : Constants} {x : Realized c} (p : Packets x)
    {U V : Set (Shell 2)} {F : Set (Sector 2)}
    (hUV : Hard U V) (hF : SmoothPackets c F U)
    (u : ℕ → Sector 2) (hu : ∀ n, u n ∈ F) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq
      (fun n => p.inject 2 (V.indicator (softHardSection c (u (φ n))))) := by
  obtain ⟨φ, hφ, g, hg, _, hLim⟩ := fastCubic_compact hUV.1 hF u hu
  let f (n : ℕ) := softHardSection c (u (φ n))
  let w (n : ℕ) := f n - softHardSection c g
  have hInputLim (q : Shell 2) (j : Spins 2) :
      Tendsto (fun n => u (φ n) q j) atTop (𝓝 (g q j)) :=
    fastCubic_compact_moving hg hLim tendsto_const_nhds j
  have hInputMeas (n : ℕ) (i : Spins 2) : Measurable (fun q => u (φ n) q i) :=
    ((hF.1 _ (hu (φ n))).2.2 i 0).continuous.measurable
  obtain ⟨C, hC, hBound⟩ := softTreeKernel_bound hUV hF
  have hSectionLim (q : Shell 2) (hq : q ∈ V) (j : Spins 2) :
      Tendsto (fun n => f n q j) atTop (𝓝 (softHardSection c g q j)) := by
    have hPair : Measurable (fun a : Angle => (q, a)) := measurable_const.prodMk measurable_id
    have hRow (n : ℕ) : Measurable (softTreeKernel c (u (φ n)) q j) := by
      have h := (softTreeKernel_measurable c (hInputMeas n) j).comp hPair
      simpa only [Function.comp_def] using h
    exact tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (hRow n).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (hBound _ (hu (φ n)) q hq j))
      (ae_of_all _ (softTreeKernel_tendsto hInputLim q j))
  have hSectionMeas {v : Sector 2} (hv : ∀ i, Measurable (fun q => v q i)) (j : Spins 2) :
      Measurable (fun q => softHardSection c v q j) :=
    (softTreeKernel_measurable c hv j).stronglyMeasurable.integral_prod_right'.measurable
  have hErrorMeas (n : ℕ) (j : Spins 2) : Measurable (fun q => w n q j) :=
    (hSectionMeas (hInputMeas n) j).sub (hSectionMeas (fun i => (hg i).measurable) j)
  let D := C * phaseTwo.real univ
  have hD : 0 ≤ D := mul_nonneg hC measureReal_nonneg
  have hPrice (n : ℕ) (q : Shell 2) (hq : q ∈ V) (j : Spins 2) : ‖f n q j‖ ≤ D :=
    norm_integral_le_of_norm_le_const (ae_of_all _ (hBound _ (hu (φ n)) q hq j))
  have hErrorPrice (n : ℕ) (q : Shell 2) (hq : q ∈ V) (j : Spins 2) : ‖w n q j‖ ≤ D + D := by
    have hLimitPrice : ‖softHardSection c g q j‖ ≤ D :=
      le_of_tendsto (hSectionLim q hq j).norm (Eventually.of_forall fun m => hPrice m q hq j)
    exact (norm_sub_le _ _).trans (add_le_add (hPrice n q hq j) hLimitPrice)
  obtain ⟨δ, hδ, _, hLegs, _⟩ := hUV.2.2
  have hFloor (q : Shell 2) (hq : q ∈ V) (j : Fin 2) : δ ≤ ‖q j‖ := (hLegs q hq).1 j
  obtain ⟨hMem, hNorm⟩ := softBand_norm c hUV.2.1 hδ hFloor (w := w)
    (Eventually.of_forall hErrorMeas) (add_nonneg hD hD) (Eventually.of_forall hErrorPrice)
  have hNear : Tendsto (fun n => normSector (cartesian c (V.indicator (w n)))) atTop (𝓝 0) := by
    apply hNorm
    filter_upwards [ae_restrict_mem hUV.2.1.measurableSet] with q hq j
    simpa only [w, Pi.sub_apply, sub_self] using
      (hSectionLim q hq j).sub (tendsto_const_nhds (x := softHardSection c g q j))
  have hOrd (n : ℕ) : Ordered (cartesian c (V.indicator (f n))) :=
    ordered_cartesian_supported c hUV.2.1
      (fun q hq j => norm_pos_iff.mp (hδ.trans_le (hFloor q hq j)))
      (softHard_output_supported hUV hF (hu (φ n)))
  have hZeroMem (j : Spins 2) : MemLp (fun k => (0 : Sector 2) k j) 2 volume :=
    MemLp.zero
  have hZero : normSector (0 : Sector 2) = 0 := by simp [normSector, sectorInner]
  refine ⟨φ, hφ, Metric.cauchySeq_iff.mpr fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hMem.and (hNear.eventually_lt_const (half_pos hε)))
  refine ⟨N, fun m hm n hn => ?_⟩
  have hOrdSub : Ordered (cartesian c (V.indicator (f m) - V.indicator (f n))) := by
    simpa only [neg_one_smul, sub_eq_add_neg, add_comm] using
      ordered_packet_linear c (hOrd n) (hOrd m) (-1)
  have hInject : p.inject 2 (V.indicator (f m) - V.indicator (f n)) =
      p.inject 2 (V.indicator (f m)) - p.inject 2 (V.indicator (f n)) := by
    simpa only [neg_one_smul, sub_eq_add_neg, add_comm] using
      ordered_inject_linear p (hOrd n) (hOrd m) (-1)
  have hCancel : w m - w n = f m - f n := sub_sub_sub_cancel_right _ _ _
  have hDiff : cartesian c (V.indicator (f m) - V.indicator (f n)) =
      cartesian c (V.indicator (w m)) - cartesian c (V.indicator (w n)) := by
    funext q j
    have hInd : V.indicator (f m) - V.indicator (f n) = V.indicator (f m - f n) := by
      funext k
      by_cases hk : k ∈ V <;> simp [hk]
    rw [hInd, ← hCancel, softBand_sub]
  change dist (p.inject 2 (V.indicator (f m))) (p.inject 2 (V.indicator (f n))) < ε
  rw [dist_eq_norm, ← hInject]
  refine (inject_norm_le_normSector p hOrdSub).trans_lt ?_
  rw [hDiff]
  have hTriangle := softBand_triangle (hN m hm).1 (hN n hn).1 hZeroMem
  rw [add_zero, hZero, add_zero] at hTriangle
  exact hTriangle.trans_lt (by linarith [(hN m hm).2, (hN n hn).2])

/-- The injections of hard outgoing sections cut to the common compact
band have compact closure in the physical Hilbert norm. -/
theorem softHard_output_compact {c : Constants} {x : Realized c} (p : Packets x)
    {U V : Set (Shell 2)} {F : Set (Sector 2)} (hUV : Hard U V) (hF : SmoothPackets c F U) :
    IsCompact (closure (p.inject 2 '' ((fun u => V.indicator (softHardSection c u)) '' F))) := by
  let A := p.inject 2 '' ((fun u => V.indicator (softHardSection c u)) '' F)
  have hTotal : TotallyBounded A := by
    intro W hW
    by_contra! h
    obtain ⟨v, hv, hSep⟩ : ∃ v : ℕ → x.H.E, (∀ n, v n ∈ A) ∧
        ∀ n m, m < n → v m ∉ UniformSpace.ball (v n) W := by
      simp only [not_subset, mem_iUnion₂, not_exists, exists_prop] at h
      simpa only [forall_and, forall_mem_image, not_and] using! seq_of_forall_finite_exists h
    have hRep (n : ℕ) : ∃ u ∈ F, v n = p.inject 2 (V.indicator (softHardSection c u)) := by
      obtain ⟨_, ⟨u, hu, rfl⟩, huv⟩ := hv n
      exact ⟨u, hu, huv.symm⟩
    choose u hu hvu using hRep
    obtain ⟨φ, hφ, hCauchy⟩ := softHard_cauchy_subseq p hUV hF u hu
    have hEq : (fun n => p.inject 2 (V.indicator (softHardSection c (u (φ n))))) = v ∘ φ :=
      funext fun n => (hvu (φ n)).symm
    rw [hEq] at hCauchy
    obtain ⟨N, hN⟩ := hCauchy.mem_entourage hW
    exact hSep (φ (N + 1)) (φ N) (hφ (Nat.lt_add_one N)) (hN (N + 1) N N.le_succ le_rfl)
  exact (totallyBounded_closure.mpr hTotal).isCompact_of_isClosed isClosed_closure

end QG.Scalar.Scattering
