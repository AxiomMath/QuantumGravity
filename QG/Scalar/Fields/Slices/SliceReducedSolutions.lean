import QG.Scalar.Fields.Slices.SlicePhysicalIntegral
import QG.Scalar.Fields.Slices.SliceForcedTangent
import QG.Scalar.Fields.Slices.SliceWeightedTransport

/-! The reduced inhomogeneous solutions of the actual Einstein wait,
initialized at either future-oriented endpoint. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Interval Topology ContDiff

namespace QG.Scalar.Fields
open ScalarModel Boson Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet QG.Scalar.Geometry.DifferenceProof

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 3500000

private theorem signedWait_abs {a t : ℝ} (ht : t ∈ uIcc 0 a) : |t| ≤ |a| :=
  abs_le.mpr (ordConnected_Icc.uIcc_subset
    (abs_le.mp (abs_zero.le.trans (abs_nonneg a))) (abs_le.mp le_rfl) ht)

/-- The complete source drives the physical reduced tangent. A zero
datum can be placed at any date of the wait, in particular at either
endpoint. The same ordinary inverse tangent governs the exact
interaction-picture integral from that date. In increasing time, the
difference of the two endpoint primitives is the same integral over
the entire wait at every slice. -/
theorem EinsteinFlow.compactSlice_reduced_solutions {c : Constants} (F : EinsteinFlow c) :
    ∃ d₀ > 0, d₀ ≤ F.size ∧ ∃ τ > 0, τ ≤ F.time ∧ ∃ K ≥ 1,
      ∀ {x : Realized c} (e : Canonical.Background x), e.radius ≤ F.base.radius →
        e.flow = F.flow → e.lift = F.base.lift → e.small ≤ d₀ → e.time ≤ τ →
        ∀ {d : History} {i : ℕ}, Canonical.Regular e d → i < d.length →
        ∀ {J : Source}, CompleteSource (Canonical.waitMetric e d i) (Canonical.waitScalar e d i)
          (interior d i) J →
        ∃ (f : ℝ → Amp) (R : ℝ → ScalarModel.Tangent), Canonical.SliceDual e d i J f ∧
          (∀ t, Probe c (f t)) ∧ (∀ m, ContDiff ℝ ∞ (fun t => ampLp (probeWeight c m (f t)))) ∧
          (∀ t ∉ Prod.fst '' locus J, f t = 0) ∧
          let I := uIcc 0 (waitTime d i)
          let P := fun t => ampLp ((R t).inverse (f t))
          let solvesFrom (s₀ : ℝ) (w v : ℝ → Amp) :=
            v s₀ =ᵐ[volume] 0 ∧
              ∀ t ∈ I, AmpCore c (w t) ∧ AmpCore c (v t) ∧
                ampLp (toAmp c (w t)) = (∫ u in s₀..t, P u) ∧
                ampLp (toAmp c (v t)) = ampLp ((R t).direct (toAmp c (w t))) ∧
                ∀ m, HasDerivAt (coordinates m ∘ v)
                  (coordinates m (vectorField
                    (F.gradient.linearization (Canonical.segment e d i t) (v t))) +
                    coordinates m (toEnergy c (f t))) t
          (∀ t ∈ I, TangentBound K (R t) ∧
            (∀ v, AmpCore c v → (R t).direct (toAmp c v) =ᵐ[volume]
              toAmp c (F.tangent (Canonical.restart e d i) v t)) ∧
            (∀ v, AmpCore c v → (R t).inverse (toAmp c v) =ᵐ[volume]
              toAmp c (F.tangent (Canonical.segment e d i t) v (-t)))) ∧
          (∀ a, Amplitude a →
            ContinuousOn (fun t => ampLp ((R t).direct a)) I ∧
            ContinuousOn (fun t => ampLp ((R t).inverse a)) I) ∧
          Continuous P ∧
          (∀ s₀ ∈ I, ∃ w v, solvesFrom s₀ w v) ∧
          ∃ wEarly vEarly wLate vLate, solvesFrom (min 0 (waitTime d i)) wEarly vEarly ∧
            solvesFrom (max 0 (waitTime d i)) wLate vLate ∧
            ∀ t ∈ I, ampLp (toAmp c (wEarly t)) - ampLp (toAmp c (wLate t)) =
              ∫ u in min 0 (waitTime d i)..max 0 (waitTime d i), P u := by
  obtain ⟨D,L,W⟩ := F.tangent_window
  obtain ⟨d₁,hd₁,hd₁F,τ₁,hτ₁,hτ₁F,K,hK,hR⟩ := matchedEinstein_wait_transport F
  let d₀ := min d₁ (D / (2 * F.growth))
  let τ := min τ₁ (F.time / (32 * F.growth))
  have hgrowth : 1 ≤ F.growth := F.bound_ge_one.trans F.sizes.2.2.1
  have hgrowth₀ : 0 < F.growth := zero_lt_one.trans_le hgrowth
  have hd₀ : 0 < d₀ := lt_min hd₁ (div_pos W.positive (by positivity))
  have hτ : 0 < τ := lt_min hτ₁ (div_pos F.sizes.2.1 (by positivity))
  have hd₀F : d₀ ≤ F.size := (min_le_left _ _).trans hd₁F
  have hτF : τ ≤ F.time := (min_le_left _ _).trans hτ₁F
  refine ⟨d₀,hd₀,hd₀F,τ,hτ,hτF,K,hK,?_⟩
  intro x e hr hf hl hs ht d i hd hi J hJ
  let I := uIcc 0 (waitTime d i)
  let y := Canonical.restart e d i
  obtain ⟨hy,δ,hδ,hsize,htime⟩ := regular_restart e hd hi
  have hseg : Canonical.segment e d i = F.flow y := congrFun hf y
  have hδF : δ ∈ Ioc 0 F.size := ⟨hδ.1,hδ.2.trans (hs.trans hd₀F)⟩
  let ε := 2 * F.growth * δ
  let T := F.time / ε / 8
  have hε₀ : 0 < ε := mul_pos (mul_pos zero_lt_two hgrowth₀) hδ.1
  have hε : ε ∈ Ioc 0 D := ⟨hε₀,by
    have h := (le_div_iff₀ (show 0 < 2 * F.growth by positivity)).mp
      (hδ.2.trans (hs.trans (min_le_right _ _)))
    simpa only [ε, mul_comm] using h⟩
  have hδε : δ ≤ ε := by
    dsimp only [ε]
    nlinarith only [hδ.1, mul_nonneg (sub_nonneg.mpr hgrowth) hδ.1.le]
  have hT₀ : 0 < T := by dsimp only [T]; positivity [F.sizes.2.1]
  have hT : 4*T < F.time / ε := by dsimp only [T]; linarith [div_pos F.sizes.2.1 hε₀]
  have hTE : T < F.time / ε := by linarith
  have hreach (t : ℝ) (ht' : |t| ≤ T) : xNorm 6 (F.flow y t) ≤ ε := by
    have hb := ((F.dynamics hy hsize hδF).2.2 t (ht'.trans (hTE.le.trans
      (div_le_div_of_nonneg_left F.sizes.2.1.le hδ.1 hδε)))).1
    exact hb.trans (by dsimp only [ε]; nlinarith [mul_pos hgrowth₀ hδ.1])
  have hsub (t : ℝ) (ht' : t ∈ I) : |t| < T := by
    calc
      _ ≤ |waitTime d i| := signedWait_abs ht'
      _ ≤ τ / δ := htime.trans (div_le_div_of_nonneg_right ht hδ.1.le)
      _ ≤ (F.time / (32 * F.growth)) / δ :=
        div_le_div_of_nonneg_right (min_le_right _ _) hδ.1.le
      _ = T / 2 := by dsimp only [T, ε]; ring
      _ < T := half_lt_self hT₀
  obtain ⟨f,hdual,hprobe,hweights,hz⟩ :=
    QG.Scalar.Fields.EinsteinFlow.physicalSliceDual_weighted F e hr hf hl
      (hs.trans hd₀F) (ht.trans hτF) hd hi hJ
  obtain ⟨R,hRspec,hRcont⟩ := hR e hf (hs.trans (min_le_left _ _)) (ht.trans (min_le_left _ _)) hd hi
  obtain ⟨hP,_,_,_,_⟩ := compactSlice_transport_pairing (c := c) hJ R
    (fun t ht' => (hRspec t ht').1) (fun z hz' => (hRcont z hz').2)
    (fun t => (hprobe t).1) (ampLp_contDiff_of_probe_zero
      (fun t => (hprobe t).2 0) (hweights 0)).continuous hz
  obtain ⟨hCore,hC⟩ := probe_energy_smooth hprobe hweights
  let b (t : ℝ) := toEnergy c (f t)
  let p (t : ℝ) := F.tangent (F.flow y t) (b t) (-t)
  let H := W.interval hε hy (hsize.trans hδε)
  have hpcore (t : ℝ) (ht' : t ∈ I) : AmpCore c (p t) :=
    (((W.at_date hε hy (hsize.trans hδε) hT hreach (hsub t ht').le).physical (hCore t)).1
      (-t) (by rw [abs_neg]; exact (hsub t ht').le.trans hTE.le)).1
  have hpOrd (t : ℝ) (ht' : t ∈ I) :
      ampLp (toAmp c (p t)) = ampLp ((R t).inverse (f t)) := by
    have hB := (R t).continuous.2
    apply ampLp_congr (hpcore t ht').2 (mapValid hB (hprobe t).1)
    have he := ((hRspec t ht').2.2 _ (hCore t)).symm
    rw [hseg] at he
    exact he.trans (boundedReal_congr hB (hCore t).2 (hprobe t).1 (toAmp_toEnergy c (f t)))
  have hpC (m : ℕ) : ContinuousOn (coordinates m ∘ p) I := by
    refine W.continuous (x := F.flow y) (v := b) (t := fun t => -t) hε isCompact_uIcc
      ?_ ?_ (fun j => (hC j).continuous.continuousOn) continuous_neg.continuousOn m
    · intro t ht'
      have ht'' := (hsub t ht').le
      exact ⟨(H.solved.2 t (abs_le.mp (ht''.trans hTE.le))).2.1, (hCore t).1,
        hreach t ht'', by rw [abs_neg]; exact ht''.trans hTE.le⟩
    · intro j t ht'
      exact (solves_coordinates_hasDerivAt H.solved j t
        (abs_le.mp ((hsub t ht').le.trans hTE.le))).continuousAt.continuousWithinAt
  let P (t : ℝ) := ampLp ((R t).inverse (f t))
  have hSolve (s₀ : ℝ) (hs₀ : s₀ ∈ I) : ∃ (w v : ℝ → Amp), v s₀ =ᵐ[volume] 0 ∧
      ∀ t ∈ I, AmpCore c (w t) ∧ AmpCore c (v t) ∧
        ampLp (toAmp c (w t)) = (∫ u in s₀..t, P u) ∧
        ampLp (toAmp c (v t)) = ampLp ((R t).direct (toAmp c (w t))) ∧
        ∀ m, HasDerivAt (coordinates m ∘ v)
          (coordinates m (vectorField
            (F.gradient.linearization (Canonical.segment e d i t) (v t))) +
            coordinates m (toEnergy c (f t))) t := by
    obtain ⟨w,hw,hiw,_,hzv,hdv⟩ := W.forced_tangent_of_primitive hε hy (hsize.trans hδε) hT hreach
      (hsub s₀ hs₀) (b := b) (fun t _ => (hCore t).1)
      (fun j => (hC j).continuous.continuousOn)
    let v (t : ℝ) := F.tangent y (w t) t
    refine ⟨w,v,hzv,?_⟩
    intro t ht'
    have hInt : uIcc s₀ t ⊆ I := (convex_uIcc 0 (waitTime d i)).ordConnected.uIcc_subset hs₀ ht'
    have hPc : ContinuousOn (fun u => ampLp (toAmp c (p u))) I :=
      hP.continuousOn.congr hpOrd
    obtain ⟨hAw,hIw⟩ := physical_phase_integral c
      (fun u hu => hpcore u (hInt hu)) (hw t (hsub t ht') 0)
      ((hpC 0).mono hInt) (hPc.mono hInt) (hiw t (hsub t ht') 0)
    have hW : AmpCore c (w t) := ⟨hw t (hsub t ht'),hAw⟩
    have hV : AmpCore c (v t) := ((H.physical hW).1 t ((hsub t ht').le.trans hTE.le)).1
    refine ⟨hW,hV,hIw.trans (intervalIntegral.integral_congr fun u hu => hpOrd u (hInt hu)),?_,?_⟩
    · apply ampLp_congr hV.2 (mapValid (R t).continuous.1 hAw)
      exact ((hRspec t ht').2.1 _ hW).symm
    · intro m
      rw [hseg]
      exact hdv t (hsub t ht') m
  refine ⟨f,R,hdual,hprobe,hweights,hz,hRspec,hRcont,hP,hSolve,?_⟩
  let lo := min 0 (waitTime d i)
  let hi := max 0 (waitTime d i)
  have hlo : lo ∈ I := left_mem_Icc.mpr (min_le_max)
  have hhi : hi ∈ I := right_mem_Icc.mpr (min_le_max)
  obtain ⟨wEarly,vEarly,hzEarly,hvEarly⟩ := hSolve lo hlo
  obtain ⟨wLate,vLate,hzLate,hvLate⟩ := hSolve hi hhi
  refine ⟨wEarly,vEarly,wLate,vLate,⟨hzEarly,hvEarly⟩,⟨hzLate,hvLate⟩,?_⟩
  intro t ht'
  rw [(hvEarly t ht').2.2.1, (hvLate t ht').2.2.1, intervalIntegral.integral_symm t hi, sub_neg_eq_add]
  exact intervalIntegral.integral_add_adjacent_intervals
    (hP.intervalIntegrable lo t) (hP.intervalIntegrable t hi)

end QG.Scalar.Fields
