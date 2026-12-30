import QG.Scalar.Fields.Reconstruction.CausalMesh
import QG.Scalar.Fields.Reconstruction.Palindrome
import QG.Scalar.Geometry.Normalization.DifferenceCalculus

/-! Transport, annular node limits and the chronological Weyl phase. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval InnerProductSpace

namespace QG.Scalar.Fields

open QG.ScalarModel QG.Boson QG.Scalar.Geometry.DifferenceProof

variable {I : Set ℝ}

/-- A continuous slice label with compact interior support admits continuous
extension by zero, including on the boundary of a backward wait. -/
theorem continuous_interior_zeroExtension {E : Type*} [NormedAddCommGroup E]
    {K : Set ℝ} (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    {f : ℝ → E} (hf : ContinuousOn f I) (hoff : ∀ t ∈ I, t ∉ K → f t = 0) :
    Continuous (I.indicator f) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases ht : t ∈ I
  · have he : f =ᶠ[𝓝 t] I.indicator f :=
      Filter.mem_of_superset (hI.mem_nhds ht) fun u hu => (indicator_of_mem hu f).symm
    exact ((hf t ht).continuousAt (hI.mem_nhds ht)).congr he
  · have htK : t ∈ Kᶜ := fun h => ht (hKI h)
    have he : (fun _ : ℝ => (0 : E)) =ᶠ[𝓝 t] I.indicator f :=
      Filter.mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds htK) fun u hu => by
        change (0 : E) = I.indicator f u
        by_cases hui : u ∈ I
        · rw [indicator_of_mem hui, hoff u hui hu]
        · rw [indicator_of_notMem hui]
    exact continuousAt_const.congr he

private theorem boundedAmplitude_dist {A : Amp → Amp} (hA : BoundedReal A) {K : ℝ}
    (hK : ∀ f, Amplitude f → normAmp (A f) ≤ K * normAmp f)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    dist (ampLp (A f)) (ampLp (A g)) ≤ K * dist (ampLp f) (ampLp g) := by
  have hAf := mapValid hA hf
  have hAg := mapValid hA hg
  calc
    _ = normAmp (A (f - g)) := by
      rw [dist_eq_norm, ← ampLp_sub hAf hAg, ampLp_norm (amplitude_sub hAf hAg),
        normCongr (mapSub hA hf hg)]
    _ ≤ _ := by
      simpa only [dist_eq_norm, ← ampLp_sub hf hg, ampLp_norm (amplitude_sub hf hg)] using
        hK _ (amplitude_sub hf hg)

private theorem boundedAmplitude_limit {A : Amp → Amp} (hA : BoundedReal A)
    {v : Amp} {vₙ : ℕ → Amp} (h : L2Limit atTop vₙ v) (hvₙ : ∀ n, Amplitude (vₙ n)) :
    Tendsto (fun n => ampLp (A (vₙ n))) atTop (𝓝 (ampLp (A v))) := by
  obtain ⟨K, hK⟩ := hA
  have hd := (ampLp_tendsto hvₙ h.1).mpr h.2.2
  rw [tendsto_iff_dist_tendsto_zero] at hd ⊢
  refine squeeze_zero (fun _ => dist_nonneg)
    (fun n => boundedAmplitude_dist ⟨K, hK⟩ (fun w hw => (hK w hw).2.1) (hvₙ n) h.1)
    (by simpa only [mul_zero] using hd.const_mul K)

/-- Strong continuity on every fixed vector together with a common bound
gives continuity for a moving physical slice label. -/
theorem inverseTransport_moving_continuousOn {R : ℝ → Tangent} {K : ℝ}
    (hR : ∀ t ∈ I, ∀ f, Amplitude f → normAmp ((R t).inverse f) ≤ K * normAmp f)
    (hstrong : ∀ f, Amplitude f → ContinuousOn (fun t => ampLp ((R t).inverse f)) I)
    {f : ℝ → Amp} (hvalid : ∀ t ∈ I, Amplitude (f t))
    (hf : ContinuousOn (fun t => ampLp (f t)) I) :
    ContinuousOn (fun t => ampLp ((R t).inverse (f t))) I := by
  intro t ht
  have h₁ := tendsto_iff_dist_tendsto_zero.mp (hf t ht)
  have h₂ := tendsto_iff_dist_tendsto_zero.mp (hstrong (f t) (hvalid t ht) t ht)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (by
    simpa only [mul_zero, add_zero] using (h₁.const_mul K).add h₂)
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact (dist_triangle _ (ampLp ((R u).inverse (f t))) _).trans
    (add_le_add_left (boundedAmplitude_dist (R u).continuous.2 (hR u hu)
      (hvalid u hu) (hvalid t ht)) _)

/-- The actual sum of returned slices, before the common preparation inverse. -/
def transportedWaitSum (P : ScalarModel.Partition I) (R : ℝ → Tangent)
    (a : Fin P.n → Amp) : Amp :=
  ∑ j, P.width j • (R (P.node j)).inverse (a j)

private theorem ampLp_waitSum (P : ScalarModel.Partition I) (R : ℝ → Tangent)
    {a : Fin P.n → Amp} (ha : ∀ j, Amplitude (a j)) :
    ampLp (transportedWaitSum P R a) =
      ∑ j, P.width j • ampLp ((R (P.node j)).inverse (a j)) := by
  have hB (j : Fin P.n) : Amplitude ((R (P.node j)).inverse (a j)) :=
    mapValid (R (P.node j)).continuous.2 (ha j)
  let u (j : Fin P.n) := P.width j • (R (P.node j)).inverse (a j)
  suffices h : ∀ s : Finset (Fin P.n), ampLp (∑ j ∈ s, u j) =
      ∑ j ∈ s, P.width j • ampLp ((R (P.node j)).inverse (a j)) from h _
  intro s
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hu (k : Fin P.n) : Amplitude (u k) := amplitudeReal _ (hB k)
    rw [Finset.sum_insert hj, Finset.sum_insert hj, ampLp_add (hu j) (amplitudeSum s (fun k _ => hu k)),
      ih]
    simp only [u, real_smul_amp, ampLp_smul _ (hB j)]
    rfl

/-- Annular approximations are removed at fixed nodes before the mesh is
refined. No uniform rate across changing node lists is used. -/
theorem transportedWaitSum_node_limit (P : ScalarModel.Partition I) (R : ℝ → Tangent)
    {f : ℝ → Amp} {a : ℕ → Fin P.n → Amp} (ha : Approximates P f a) :
    Tendsto (fun n => ampLp (transportedWaitSum P R (a n))) atTop
      (𝓝 (taggedWaitSum P (fun t => ampLp ((R t).inverse (f t))))) := by
  simp_rw [ampLp_waitSum P R (fun j => ((ha j).1 _).1)]
  exact tendsto_finsetSum _ fun j _ =>
    tendsto_const_nhds.smul (boundedAmplitude_limit (R (P.node j)).continuous.2 (ha j).2
      (fun n => ((ha j).1 n).1))

/-- The phase of a Weyl commutator using the complex inner product linear
in the second argument. -/
def causalWeylPhase (u v : RealFrameAmbient) : ℂ :=
  cis (-2 * (⟪u, v⟫_ℂ).im)

private theorem causalWeylPhase_continuous :
    Continuous (fun z : RealFrameAmbient × RealFrameAmbient => causalWeylPhase z.1 z.2) := by
  unfold causalWeylPhase cis
  fun_prop

/-- Both continuities are in the exact physical one-particle norm. At fixed
mesh the annular lists may be arbitrary approximating sequences. -/
theorem causalWeylPhase_nested_limit (d : History) (i : ℕ) (R : ℝ → Tangent)
    {f g : ℝ → Amp}
    (hf : ContinuousOn (fun t => ampLp ((R t).inverse (f t))) (uIcc 0 (waitTime d i)))
    (hg : ContinuousOn (fun t => ampLp ((R t).inverse (g t))) (uIcc 0 (waitTime d i)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ P : ScalarModel.Partition (ScalarModel.interior d i), P.mesh < δ →
      ∀ a b, Approximates P f a → Approximates P g b →
      ∀ᶠ n in atTop,
        ‖causalWeylPhase (ampLp (transportedWaitSum P R (a n)))
              (ampLp (transportedWaitSum P R (b n))) -
            causalWeylPhase
              (∫ t in min 0 (waitTime d i)..max 0 (waitTime d i), ampLp ((R t).inverse (f t)))
              (∫ t in min 0 (waitTime d i)..max 0 (waitTime d i), ampLp ((R t).inverse (g t)))‖ < ε := by
  let F := fun t => ampLp ((R t).inverse (f t))
  let G := fun t => ampLp ((R t).inverse (g t))
  let a₀ := min 0 (waitTime d i)
  let b₀ := max 0 (waitTime d i)
  let Z := ((∫ t in a₀..b₀, F t), (∫ t in a₀..b₀, G t))
  let Φ := fun p : RealFrameAmbient × RealFrameAmbient => causalWeylPhase p.1 p.2
  obtain ⟨η, hη, hnear⟩ := (Metric.continuousAt_iff.mp
    (causalWeylPhase_continuous.continuousAt (x := Z))) (ε / 2) (half_pos hε)
  obtain ⟨δf, hδf, hF⟩ := taggedWaitSum_uniform d i hf hη
  obtain ⟨δg, hδg, hG⟩ := taggedWaitSum_uniform d i hg hη
  refine ⟨min δf δg, lt_min hδf hδg, fun P hP a b ha hb => ?_⟩
  let ZP := (taggedWaitSum P F, taggedWaitSum P G)
  have hdist : dist ZP Z < η := by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa only [ZP, Z, dist_eq_norm] using hF P (hP.trans_le (min_le_left _ _)),
      by simpa only [ZP, Z, dist_eq_norm] using hG P (hP.trans_le (min_le_right _ _))⟩
  have hz := hnear hdist
  have hn := causalWeylPhase_continuous.continuousAt.tendsto.comp
    ((transportedWaitSum_node_limit P R ha).prodMk_nhds (transportedWaitSum_node_limit P R hb))
  filter_upwards [Metric.tendsto_nhds.mp hn (ε / 2) (half_pos hε)] with n h
  change dist (Φ (ampLp (transportedWaitSum P R (a n)), ampLp (transportedWaitSum P R (b n))))
    (Φ ZP) < ε / 2 at h
  rw [← dist_eq_norm]
  exact (dist_triangle _ (Φ ZP) _).trans_lt (by linarith)

/-- The half-weight letters returned by the wait and the common preparation. -/
def transportedHalfWaitWord (P : ScalarModel.Partition I) (T : Tangent) (R : ℝ → Tangent)
    (a : Fin P.n → Amp) : List Amp :=
  List.ofFn fun j => (P.width j / 2) • T.inverse ((R (P.node j)).inverse (a j))

private theorem transportedHalfWaitWord_valid (P : ScalarModel.Partition I) (T : Tangent)
    (R : ℝ → Tangent) {a : Fin P.n → Amp} (ha : ∀ j, Amplitude (a j)) :
    ∀ f ∈ transportedHalfWaitWord P T R a, Amplitude f := by
  intro f hf
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hf
  exact amplitudeReal _ (mapValid T.continuous.2 (mapValid (R (P.node j)).continuous.2 (ha j)))

private theorem transportedHalfWaitWord_sum (P : ScalarModel.Partition I) (T : Tangent)
    (R : ℝ → Tangent) {a : Fin P.n → Amp} (ha : ∀ j, Amplitude (a j)) :
    (2 : ℝ) • (transportedHalfWaitWord P T R a).sum =ᵐ[volume]
      T.inverse (transportedWaitSum P R a) := by
  have h := mapRealSum T.continuous.2 Finset.univ P.width
    (fun j _ => mapValid (R (P.node j)).continuous.2 (ha j))
  refine (EventuallyEq.of_eq ?_).trans h.symm
  rw [transportedHalfWaitWord, List.sum_ofFn, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_smul]
  congr 1
  ring

private theorem transportedWaitSum_valid (P : ScalarModel.Partition I) (R : ℝ → Tangent)
    {a : Fin P.n → Amp} (ha : ∀ j, Amplitude (a j)) :
    Amplitude (transportedWaitSum P R a) :=
  amplitudeSum _ fun j _ => amplitudeReal _ (mapValid (R (P.node j)).continuous.2 (ha j))

private theorem inversePrep_pair (T : Tangent) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    (pairAmp (T.inverse f) (T.inverse g)).im = (pairAmp f g).im := by
  rw [inversePairIm T hf (mapValid T.continuous.2 hg),
    realFrame_pair_congr EventuallyEq.rfl (T.onto g hg).1]

/-- A palindrome with the actual weighted slice labels has the finite mesh
Weyl phase. The common preparation inverse cancels by symplecticity. -/
theorem gaussianWord_transported_commutator (P : ScalarModel.Partition I) (T : Tangent)
    (R : ℝ → Tangent) {a b : Fin P.n → Amp}
    (ha : ∀ j, Amplitude (a j)) (hb : ∀ j, Amplitude (b j))
    {z : List Amp} (hz : ∀ f ∈ z, Amplitude f) :
    let x := transportedHalfWaitWord P T R a
    let y := transportedHalfWaitWord P T R b
    gaussianWord (z.reverse.map (-·) ++
      (x ++ x.reverse) ++ (y ++ y.reverse) ++
      (x.map (-·) ++ (x.map (-·)).reverse) ++ (y.map (-·) ++ (y.map (-·)).reverse) ++ z) =
      causalWeylPhase (ampLp (transportedWaitSum P R a)) (ampLp (transportedWaitSum P R b)) := by
  dsimp only
  rw [gaussianWord_palindrome_commutator (transportedHalfWaitWord_valid P T R ha)
    (transportedHalfWaitWord_valid P T R hb) hz, causalWeylPhase,
    realFrame_pair_congr (transportedHalfWaitWord_sum P T R ha) (transportedHalfWaitWord_sum P T R hb),
    inversePrep_pair T (transportedWaitSum_valid P R ha) (transportedWaitSum_valid P R hb),
    ampLp_inner (transportedWaitSum_valid P R ha) (transportedWaitSum_valid P R hb)]

/-- Both integrated inputs reverse sign together. Their commutator phase
therefore agrees with the one using signed wait integrals. -/
theorem causalWeylPhase_chronological (t : ℝ) (f g : ℝ → RealFrameAmbient) :
    causalWeylPhase (∫ s in min 0 t..max 0 t, f s) (∫ s in min 0 t..max 0 t, g s) =
      causalWeylPhase (∫ s in 0..t, f s) (∫ s in 0..t, g s) := by
  rw [chronologicalWaitIntegral, chronologicalWaitIntegral]
  split_ifs <;> simp [causalWeylPhase]

end QG.Scalar.Fields
