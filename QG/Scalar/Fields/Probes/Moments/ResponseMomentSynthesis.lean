import QG.Scalar.Fields.Probes.Moments.ResponseMomentGraphCut
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicOverlapNorm

/-! Synthesis of retained columns at their original incident prices. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel QG.Boson Recognition QG.Spectral
open private response_moment_graph_spectral responseMomentMultiplier_measurable from QG.Scalar.Fields.Probes.Moments.ResponseMomentGraphCut

variable {H : Hilbert} {ι : Type*} {X : Type} [MeasurableSpace X]

private theorem response_projected_sum_norm (S : Sectors H) (I : Finset ι)
    (A : ι → ShellObservable X) (D : ι → Set X) (hD : ∀ i, MeasurableSet (D i))
    {N : ℝ} (hN : 0 ≤ N)
    (hOverlap : ∀ n (k : Shell n), ∑ i ∈ I, ‖ind (D i) ((A i).value n k)‖^2 ≤ N)
    (v : ι → H.E) (hv : ∀ i ∈ I, ((A i).spectral S).P (D i) (v i) = v i) :
    ‖∑ i ∈ I, v i‖ ≤ Real.sqrt N * Real.sqrt (∑ i ∈ I, ‖v i‖^2) := by
  let P (i : ι) := ((A i).spectral S).P (D i)
  have hBessel (u : H.E) : ∑ i ∈ I, ‖P i u‖^2 ≤ N * ‖u‖^2 := by
    simpa only [P, boundedInd _ (hD _)] using
      wickVertexDyadic_fockBessel S I A (fun i => indBB (hD i)) hOverlap u
  have hAdj (i : ι) : (P i).adjoint = P i := by
    exact (((A i).spectral S).symm (D i) (hD i)).adjoint_eq
  have hPair (u : H.E) :
      ‖⟪u, ∑ i ∈ I, v i⟫_ℂ‖ ≤ (Real.sqrt N * Real.sqrt (∑ i ∈ I, ‖v i‖^2)) * ‖u‖ := by
    rw [inner_sum]
    calc
      _ ≤ ∑ i ∈ I, ‖⟪u, v i⟫_ℂ‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ I, ‖P i u‖ * ‖v i‖ := by
        apply Finset.sum_le_sum
        intro i hi
        have hp : ⟪u, v i⟫_ℂ = ⟪P i u, v i⟫_ℂ := by
          calc
            ⟪u, v i⟫_ℂ = ⟪u, P i (v i)⟫_ℂ := by rw [hv i hi]
            _ = ⟪P i u, v i⟫_ℂ := by rw [← ContinuousLinearMap.adjoint_inner_left, hAdj]
        rw [hp]
        exact norm_inner_le_norm _ _
      _ ≤ Real.sqrt (∑ i ∈ I, ‖P i u‖^2) * Real.sqrt (∑ i ∈ I, ‖v i‖^2) := by
        simpa only [Real.sqrt_sq (norm_nonneg _)] using
          Real.sum_sqrt_mul_sqrt_le I (fun i => sq_nonneg ‖P i u‖) (fun i => sq_nonneg ‖v i‖)
      _ ≤ _ := by
        have h := Real.sqrt_le_sqrt (hBessel u)
        rw [Real.sqrt_mul hN, Real.sqrt_sq (norm_nonneg _)] at h
        exact (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)).trans_eq (by ring)
  let z := ∑ i ∈ I, v i
  have h := hPair z
  change ‖⟪z, z⟫_ℂ‖ ≤ _ at h
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.ofReal_eq_complex_ofReal,
    Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] at h
  change ‖z‖ ≤ _
  by_cases hz : ‖z‖ = 0
  · rw [hz]
    positivity
  · exact (mul_le_mul_iff_left₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))).mp
      (by nlinarith only [h])

private theorem response_projected_wave_value (S : Sectors H) (A : ShellObservable X)
    {D : Set X} (hD : MeasurableSet D) {v z : H.E} (hv : (A.spectral S).P D v = v)
    (m : ∀ n, Shell n → ℂ)
    (hz : ∀ n, ∀ᵐ k ∂volume, S.wave n z k = m n k • S.wave n v k) :
    (A.spectral S).P D z = z := by
  apply S.ext
  intro n
  have hproj (u : H.E) : ∀ᵐ k ∂volume, S.wave n ((A.spectral S).P D u) k =
      ind D (A.value n k) • S.wave n u k := by
    rw [← boundedInd _ hD]
    exact A.spectral_bounded S (indBB hD) n u
  filter_upwards [hproj v, hproj z, hz n] with k hv' hz' hk
  rw [hv] at hv'
  rw [hz', hk, smul_comm (ind D (A.value n k)) _ _, ← hv']

private theorem response_graph_finset_sum {L : PartialOp H} (I : Finset ι) {u v : ι → H.E}
    (h : ∀ i ∈ I, Graph L (u i) (v i)) :
    Graph L (∑ i ∈ I, u i) (∑ i ∈ I, v i) := by
  have hsum := L.graph.sum_mem (fun i hi => graphMem.mp (h i hi))
  have he : (∑ i ∈ I, (u i, v i)) = (∑ i ∈ I, u i, ∑ i ∈ I, v i) := by
    ext <;> simp only [Prod.fst_sum, Prod.snd_sum]
  exact graphMem.mpr (he ▸ hsum)

/-- For any finite set of retained columns, the two required graph norms
    synthesize at the original prices with only the square root of the
    simultaneous support overlap. The index can be A or the pair (r,d). -/
theorem response_retained_moment_synthesis (S : Sectors H) {hbar : ℝ} (I : Finset ι)
    (A : ι → ShellObservable X) (D : ι → Set X) (hD : ∀ i, MeasurableSet (D i))
    {N : ℝ} (hN : 0 ≤ N)
    (hOverlap : ∀ n (k : Shell n), ∑ i ∈ I, ‖ind (D i) ((A i).value n k)‖^2 ≤ N)
    (v : ι → H.E) (hv : ∀ i ∈ I, ((A i).spectral S).P (D i) (v i) = v i)
    (price : ι → ℝ)
    (hRows : ∀ i ∈ I, ∃ z y, Graph ((S.fock hbar).energy.power (1 / 2)) (v i) z ∧
      ResponseMomentGraph S 2 (v i) y ∧ ‖z‖ ≤ price i * ‖v i‖ ∧ ‖y‖ ≤ price i * ‖v i‖) :
    ∃ z y, Graph ((S.fock hbar).energy.power (1 / 2)) (∑ i ∈ I, v i) z ∧
      ResponseMomentGraph S 2 (∑ i ∈ I, v i) y ∧
      ‖z‖ + ‖y‖ ≤ 2 * Real.sqrt N * Real.sqrt (∑ i ∈ I, (price i * ‖v i‖)^2) := by
  classical
  have ex (i : ι) : ∃ z y, i ∈ I →
      Graph ((S.fock hbar).energy.power (1 / 2)) (v i) z ∧
        ResponseMomentGraph S 2 (v i) y ∧ ‖z‖ ≤ price i * ‖v i‖ ∧ ‖y‖ ≤ price i * ‖v i‖ := by
    by_cases hi : i ∈ I
    · obtain ⟨z, y, hr⟩ := hRows i hi
      exact ⟨z, y, fun _ => hr⟩
    · exact ⟨0, 0, fun h => (hi h).elim⟩
  choose z y h using ex
  have hProjZ (i : ι) (hi : i ∈ I) : ((A i).spectral S).P (D i) (z i) = z i :=
    response_projected_wave_value S (A i) (hD i) (hv i hi) _
      ((S.energy_graph (powerMeas (1 / 2)) _ _).mp (h i hi).1)
  have hProjY (i : ι) (hi : i ∈ I) : ((A i).spectral S).P (D i) (y i) = y i :=
    response_projected_wave_value S (A i) (hD i) (hv i hi) _ (h i hi).2.1
  refine ⟨∑ i ∈ I, z i, ∑ i ∈ I, y i,
    response_graph_finset_sum I (fun i hi => (h i hi).1),
    (response_moment_graph_spectral S 2 _ _).mpr (response_graph_finset_sum I
      (fun i hi => (response_moment_graph_spectral S 2 _ _).mp (h i hi).2.1)), ?_⟩
  have hNorm (w : ι → H.E) (hP : ∀ i ∈ I, ((A i).spectral S).P (D i) (w i) = w i)
      (hW : ∀ i ∈ I, ‖w i‖ ≤ price i * ‖v i‖) :
      ‖∑ i ∈ I, w i‖ ≤ Real.sqrt N * Real.sqrt (∑ i ∈ I, (price i * ‖v i‖)^2) := by
    refine (response_projected_sum_norm S I A D hD hN hOverlap w hP).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i hi =>
      pow_le_pow_left₀ (norm_nonneg _) (hW i hi) _)
  exact (add_le_add (hNorm z hProjZ (fun i hi => (h i hi).2.2.1))
    (hNorm y hProjY (fun i hi => (h i hi).2.2.2))).trans_eq (by ring)

/-- Square-summable incident prices and bounded overlap synthesize the
    full retained series in both maximal graphs. The finite sums may use
    arbitrary sets of original dyadic indices. -/
theorem response_retained_moment_series (S : Sectors H) {hbar : ℝ}
    (A : ι → ShellObservable X) (D : ι → Set X) (hD : ∀ i, MeasurableSet (D i))
    {N : ℝ} (hN : 0 ≤ N)
    (hOverlap : ∀ (I : Finset ι) n (k : Shell n),
      ∑ i ∈ I, ‖ind (D i) ((A i).value n k)‖^2 ≤ N)
    (v : ι → H.E) (hv : ∀ i, ((A i).spectral S).P (D i) (v i) = v i)
    (price : ι → ℝ) (hPrice : ∀ i, 1 ≤ price i)
    (hSquare : Summable (fun i => (price i * ‖v i‖)^2))
    (hRows : ∀ i, ∃ z y, Graph ((S.fock hbar).energy.power (1 / 2)) (v i) z ∧
      ResponseMomentGraph S 2 (v i) y ∧ ‖z‖ ≤ price i * ‖v i‖ ∧ ‖y‖ ≤ price i * ‖v i‖) :
    Summable v ∧ ∃ z y, Graph ((S.fock hbar).energy.power (1 / 2)) (∑' i, v i) z ∧
      ResponseMomentGraph S 2 (∑' i, v i) y ∧
      ‖z‖ + ‖y‖ ≤ 2 * Real.sqrt N * Real.sqrt (∑' i, (price i * ‖v i‖)^2) := by
  choose z y hz hy hzN hyN using hRows
  let p (i : ι) := (price i * ‖v i‖)^2
  have hP (i : ι) : 0 ≤ p i := sq_nonneg _
  have hFinite (w : ι → H.E) (hw : ∀ i, ((A i).spectral S).P (D i) (w i) = w i)
      (hwN : ∀ i, ‖w i‖ ≤ price i * ‖v i‖) (I : Finset ι) :
      ‖∑ i ∈ I, w i‖ ≤ Real.sqrt N * Real.sqrt (∑ i ∈ I, p i) := by
    refine (response_projected_sum_norm S I A D hD hN (hOverlap I) w (fun i _ => hw i)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hwN i) _)
  have hSum (w : ι → H.E) (hw : ∀ i, ((A i).spectral S).P (D i) (w i) = w i)
      (hwN : ∀ i, ‖w i‖ ≤ price i * ‖v i‖) :
      Summable w ∧ ‖∑' i, w i‖ ≤ Real.sqrt N * Real.sqrt (∑' i, p i) := by
    have hN' : 0 < N + 1 := by positivity
    have hs : Summable w := by
      apply summable_iff_vanishing_norm.mpr
      intro ε hε
      obtain ⟨I, hI⟩ := summable_iff_vanishing_norm.mp hSquare (ε^2 / (N+1))
        (div_pos (sq_pos_of_pos hε) hN')
      refine ⟨I, fun J hJ => (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ?_⟩
      have htail := hI J hJ
      have hsum : 0 ≤ ∑ i ∈ J, p i := Finset.sum_nonneg fun i _ => hP i
      rw [Real.norm_of_nonneg hsum] at htail
      calc
        _ ≤ (Real.sqrt N * Real.sqrt (∑ i ∈ J, p i))^2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hFinite w hw hwN J) _
        _ = N * (∑ i ∈ J, p i) := by rw [mul_pow, Real.sq_sqrt hN, Real.sq_sqrt hsum]
        _ < ε^2 := by linarith only [(lt_div_iff₀ hN').mp htail, hsum]
    refine ⟨hs, le_of_tendsto' hs.hasSum.norm fun I => (hFinite w hw hwN I).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hSquare.sum_le_tsum I fun i _ => hP i))
      (Real.sqrt_nonneg _)
  have hzP (i : ι) : ((A i).spectral S).P (D i) (z i) = z i :=
    response_projected_wave_value S (A i) (hD i) (hv i) _
      ((S.energy_graph (powerMeas (1 / 2)) _ _).mp (hz i))
  have hyP (i : ι) : ((A i).spectral S).P (D i) (y i) = y i :=
    response_projected_wave_value S (A i) (hD i) (hv i) _ (hy i)
  obtain ⟨hV, _⟩ := hSum v hv fun i => le_mul_of_one_le_left (norm_nonneg _) (hPrice i)
  obtain ⟨hZ, hZN⟩ := hSum z hzP hzN
  obtain ⟨hY, hYN⟩ := hSum y hyP hyN
  refine ⟨hV, ∑' i, z i, ∑' i, y i, ?_, ?_, (add_le_add hZN hYN).trans_eq (by ring)⟩
  · exact graphLimit (multClosed _ (powerMeas (1 / 2))) hV.hasSum hZ.hasSum
      (Eventually.of_forall fun I => response_graph_finset_sum I fun i _ => hz i)
  · apply (response_moment_graph_spectral S 2 _ _).mpr
    exact graphLimit (multClosed _ (responseMomentMultiplier_measurable 2)) hV.hasSum hY.hasSum
      (Eventually.of_forall fun I => response_graph_finset_sum I fun i _ =>
        (response_moment_graph_spectral S 2 _ _).mp (hy i))

/-- For the third raised branch, aggregate all ordinary-energy dyads at
    each actual price before taking its carrying projection and applying the
    lowering isometry. Both the original price and the overlap in the
    ordinary-energy index are retained in the squared sum. -/
theorem response_aggregate_before_lowering {κ : Type*} (S : Sectors H) (R : Finset κ)
    (I : κ → Finset ι) (A : κ → ι → ShellObservable X)
    (D : κ → ι → Set X) (hD : ∀ r i, MeasurableSet (D r i))
    {N : ℝ} (hN : 0 ≤ N)
    (hOverlap : ∀ r n (k : Shell n), ∑ i ∈ I r, ‖ind (D r i) ((A r i).value n k)‖^2 ≤ N)
    (v : κ → ι → H.E) (hv : ∀ r i, i ∈ I r → ((A r i).spectral S).P (D r i) (v r i) = v r i)
    (P : κ → Op H) (hP : ∀ r, ‖P r‖ ≤ 1) (V : κ → Unitary H H) (price : κ → ℝ) :
    ∑ r ∈ R, (price r)^2 * ‖V r (P r (∑ i ∈ I r, v r i))‖^2 ≤
      N * ∑ r ∈ R, (price r)^2 * (∑ i ∈ I r, ‖v r i‖^2) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r _
  let w := ∑ i ∈ I r, v r i
  have hw : ‖P r w‖ ≤ ‖w‖ := (P r).le_of_opNorm_le (hP r) w |>.trans_eq (one_mul _)
  have h : ‖V r (P r w)‖^2 ≤ N * ∑ i ∈ I r, ‖v r i‖^2 := by
    rw [(V r).norm_map]
    have hs := response_projected_sum_norm S (I r) (A r) (D r) (hD r) hN
      (hOverlap r) (v r) (hv r)
    calc
      _ ≤ (Real.sqrt N * Real.sqrt (∑ i ∈ I r, ‖v r i‖^2))^2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hw.trans hs) _
      _ = _ := by
        rw [mul_pow, Real.sq_sqrt hN, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg (price r))).trans_eq (by ring)

end QG.Scalar.Fields
