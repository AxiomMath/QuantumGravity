import QG.Scalar.Measurements.NullFaces.Flux.FaceRadialHalfEnergy
import QG.Scalar.Measurements.NullFaces.Flux.PatchProfile
import QG.Scalar.Measurements.NullFaces.Operators.PatchWeyl
import QG.Scalar.Geometry.Flow.Composition

/-! Density on the full completed null profile domain of the same inverse. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Canonical.Null
open QG.ScalarModel.Null (ModeIndex Profile smoothList completed energyDomain energyForm halfSq order Harmonics)
open scoped ENNReal Topology ContDiff

namespace QG.Scalar.Laboratory

private theorem radialDerivative_le_energy {F : Profile} {b : ℝ} {positive : Bool}
    (j : ModeIndex) :
    (∫⁻ t in Ioo (0 : ℝ) b, ENNReal.ofReal (deriv (F j) t ^ 2)) ≤
      ∫⁻ t in Ioo (0 : ℝ) b, ENNReal.ofReal
        (deriv (F j) t ^ 2 + (order positive j : ℝ) * ((order positive j : ℝ)+1) *
          (F j t/t)^2) :=
  lintegral_mono fun _ => ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))

def halfEnergyConstant (b : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1/(2*Real.pi)) *
    ((2 + 8 * ENNReal.ofReal (b^2)) * ∫⁻ h : ℝ, ENNReal.ofReal ((1+h^2)⁻¹))

private theorem halfEnergyConstant_lt_top (b : ℝ) : halfEnergyConstant b < ⊤ := by
  have hi : (∫⁻ h : ℝ, ENNReal.ofReal ((1+h^2)⁻¹)) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal integrable_inv_one_add_sq
      (Eventually.of_forall fun _ => by positivity)]
    exact ENNReal.ofReal_lt_top
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top
    (ENNReal.add_lt_top.mpr ⟨by norm_num, ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top⟩) hi)

/-- On the original interval with zero extension, the whole-line half norm
of every completed absolutely continuous profile is controlled by the
canonical Dirichlet energy. The uniform constant is independent of the
angular index and applies in either positivity convention. -/
theorem faceHalfSq_le_energyForm {F : Profile} {b : ℝ} {positive : Bool}
    (hb : 0 < b) (hF : energyDomain positive b F) :
    halfSq F ≤ halfEnergyConstant b * energyForm positive b F := by
  let E (j : ModeIndex) := ∫⁻ t in Ioo (0:ℝ) b, ENNReal.ofReal
    (deriv (F j) t ^ 2 + (order positive j : ℝ) * ((order positive j : ℝ)+1) *
      (F j t/t)^2)
  have hfin (j : ModeIndex) :
      (∫⁻ t in Ioo (0 : ℝ) b, ENNReal.ofReal (deriv (F j) t ^ 2)) < ⊤ :=
    ((radialDerivative_le_energy (positive := positive) j).trans
      (ENNReal.le_tsum (f := E) j)).trans_lt hF.2.2
  unfold halfSq
  change ENNReal.ofReal (1/(2*Real.pi)) * (∑' j,
    ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (((F j p.1-F j p.2)/(p.1-p.2))^2)
      ∂(volume : Measure ℝ).prod volume) ≤ _
  have hBound (j : ModeIndex) := (radialHalf_le_dirichlet hb (hF.1.1 j).1
    (hF.2.1 j) (hF.1.1 j).2 (hfin j)).trans
      (mul_le_mul_of_nonneg_left (radialDerivative_le_energy (positive := positive) j) bot_le)
  refine (mul_le_mul_of_nonneg_left (ENNReal.tsum_le_tsum hBound) bot_le).trans_eq ?_
  rw [ENNReal.tsum_mul_left]
  unfold halfEnergyConstant energyForm
  simp only [mul_assoc]

private theorem smoothEnergyForm_lt_top {F : Profile} {b : ℝ} {positive : Bool}
    (hF : smoothList F (Ioo 0 b)) : energyForm positive b F < ⊤ := by
  obtain ⟨⟨K, hK, hKsub, hFsub⟩, hSmooth, hFin⟩ := hF
  obtain ⟨d, hd, hmin⟩ := (hK.insert 1).exists_isMinOn
    (insert_nonempty 1 K) continuous_id.continuousOn
  have hd₀ : 0 < d := by
    rcases mem_insert_iff.mp hd with rfl | hp
    · exact zero_lt_one
    · exact (hKsub hp).1
  have hco (j : ModeIndex) : (order positive j : ℝ) * ((order positive j : ℝ)+1) ≤
      12 * ((j.degree : ℝ)+1)^2 := by
    have hn : (order positive j : ℝ) ≤ (j.degree : ℝ)+2 := by
      unfold order
      split_ifs with h h
      · norm_num [h.2]
      · norm_num [h.2]
      · linarith
    have hdeg : (0 : ℝ) ≤ (j.degree : ℝ) := by positivity
    calc
      _ ≤ ((j.degree : ℝ)+2) * ((j.degree : ℝ)+3) :=
        mul_le_mul hn (by linarith) (by positivity) (by positivity)
      _ ≤ _ := by nlinarith
  let A (j : ModeIndex) (t : ℝ) := ENNReal.ofReal (deriv (F j) t ^ 2)
  let B (j : ModeIndex) (t : ℝ) := ENNReal.ofReal (((j.degree : ℝ)+1)^2 * F j t^2)
  let d₀ := ENNReal.ofReal (12/d^2)
  have hB (j : ModeIndex) (t : ℝ) :
      (order positive j : ℝ) * ((order positive j : ℝ)+1) * (F j t/t)^2 ≤
        12/d^2 * (((j.degree : ℝ)+1)^2 * F j t^2) := by
    by_cases ht : t ∈ K
    · have hdt := hmin (mem_insert_of_mem 1 ht)
      have hf : (F j t/t)^2 ≤ (F j t)^2/d^2 := by
        rw [div_pow]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hd₀)
          (pow_le_pow_left₀ hd₀.le hdt 2)
      calc
        _ ≤ (12 * ((j.degree : ℝ)+1)^2) * ((F j t)^2/d^2) :=
          mul_le_mul (hco j) hf (by positivity) (by positivity)
        _ = _ := by ring
    · have hz := image_eq_zero_of_notMem_tsupport (fun h => ht (hFsub j h))
      simp [hz]
  have hpoint (j : ModeIndex) (t : ℝ) :
      ENNReal.ofReal (deriv (F j) t^2 + (order positive j : ℝ) *
        ((order positive j : ℝ)+1) * (F j t/t)^2) ≤ A j t + d₀ * B j t := by
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 12/d^2),
      ← ENNReal.ofReal_add (sq_nonneg _) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (add_le_add_right (hB j t) _)
  have hAmeas (j : ModeIndex) : Measurable (A j) :=
    ((measurable_deriv _).pow_const 2).ennreal_ofReal
  have hBmeas (j : ModeIndex) : Measurable (B j) :=
    (measurable_const.mul (((hSmooth j 0).continuous.measurable).pow_const 2)).ennreal_ofReal
  have hA : (∑' j, ∫⁻ t : ℝ, A j t) < ⊤ := by
    simpa only [A, iteratedDeriv_one, pow_zero, one_mul] using hFin 1 0
  have hBfin : (∑' j, ∫⁻ t : ℝ, B j t) < ⊤ := by
    simpa only [B, iteratedDeriv_zero] using hFin 0 2
  refine (ENNReal.tsum_le_tsum (fun j => (lintegral_mono (hpoint j)).trans
    (lintegral_mono' Measure.restrict_le_self le_rfl))).trans_lt ?_
  simp_rw [lintegral_add_left (hAmeas _), lintegral_const_mul _ (hBmeas _),
    ENNReal.tsum_add, ENNReal.tsum_mul_left]
  exact ENNReal.add_lt_top.mpr ⟨hA, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hBfin⟩

private theorem energyDomain_of_completed_smooth {F : Profile} {b : ℝ}
    {positive : Bool} (hF : completed b F) (hs : smoothList F (Ioo 0 b)) :
    energyDomain positive b F :=
  ⟨hF, fun j => (hs.2.1 j 1).contDiffOn.absolutelyContinuousOnInterval,
    smoothEnergyForm_lt_top hs⟩

private theorem completed_of_smooth_approx {b : ℝ} {F G : Profile}
    (hF : completed b F) (hG : smoothList G (Ioo 0 b)) (hFG : halfSq (F-G) < ⊤) :
    completed b G := by
  have hm (j : ModeIndex) : Measurable (G j) := (hG.2.1 j 0).continuous.measurable
  refine ⟨fun j => ⟨hm j, ?_⟩, ?_, ?_⟩
  · intro t ht
    obtain ⟨K, _, hKb, hGK⟩ := hG.1
    exact image_eq_zero_of_notMem_tsupport (fun h => ht (hKb (hGK j h)))
  · have hs := halfSq_sub_le (fun j => (hF.1 j).1) (fun j => ((hF.1 j).1).sub (hm j))
    change halfSq (F-(F-G)) ≤ 2 * halfSq F + 2 * halfSq (F-G) at hs
    rw [show F-(F-G) = G by abel] at hs
    exact hs.trans_lt (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (by norm_num) hF.2.1, ENNReal.mul_lt_top (by norm_num) hFG⟩)
  · intro ε hε
    exact ⟨G, hG, by simpa [halfSq] using ENNReal.ofReal_pos.mpr hε⟩

/-- The actual complete Ward tests are dense in the half norm of the
completed profile domain. The proof first truncates in the defining
smooth completion and then uses the same inverse's energy-density axiom
with the Dirichlet estimate on the difference. -/
theorem wardProfile_half_dense {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
    {b C : ℝ} {z : Label} {D : Diamond e b z} {H : Harmonics} {positive : Bool}
    (V : Inverse H D positive C) {F : Profile} (hF : completed D.B F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ J, completeIn D J ∧ halfSq (V.read J - F) < ENNReal.ofReal ε := by
  let k := halfEnergyConstant D.B
  have hk : k < ⊤ := halfEnergyConstant_lt_top _
  let η := ε / (8 * (1 + k.toReal))
  have hη : 0 < η := by dsimp [η]; positivity
  have hε8 : 0 < ε/8 := by positivity
  obtain ⟨G, hG, hFG⟩ := hF.2.2 (ε/8) hε8
  have hGC := completed_of_smooth_approx hF hG (hFG.trans ENNReal.ofReal_lt_top)
  have hGE : energyDomain positive D.B G := energyDomain_of_completed_smooth hGC hG
  obtain ⟨J, hJ, hJG⟩ := V.dense G hGE η hη
  have hJE := (V.trace J hJ).1
  have hdiff : energyDomain positive D.B (V.read J-G) :=
    ⟨completed_sub_profiles hJE.1 hGC, fun j => (hJE.2.1 j).sub (hGE.2.1 j),
      hJG.trans ENNReal.ofReal_lt_top⟩
  have hB : 0 < D.B := D.regular.2.2.2.2.2.2.1
  have hbound := (faceHalfSq_le_energyForm hB hdiff).trans
    (mul_le_mul_of_nonneg_left hJG.le bot_le)
  change halfSq (V.read J-G) ≤ k * ENNReal.ofReal η at hbound
  have hkη : k * ENNReal.ofReal η ≤ ENNReal.ofReal (ε/8) := by
    rw [← ENNReal.ofReal_toReal hk.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    apply ENNReal.ofReal_le_ofReal
    dsimp [η]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < 8 * (1+k.toReal))).mpr
    nlinarith
  have hs := halfSq_sub_le
    (F := V.read J-G) (G := F-G)
    (fun j => ((hJE.1.1 j).1).sub ((hGC.1 j).1))
    (fun j => ((hF.1 j).1).sub ((hGC.1 j).1))
  rw [show V.read J-G-(F-G) = V.read J-F by abel] at hs
  have hnum : 2 * ENNReal.ofReal (ε/8) + 2 * ENNReal.ofReal (ε/8) =
      ENNReal.ofReal (ε/2) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  refine ⟨J, hJ, (hs.trans (add_le_add (mul_le_mul_of_nonneg_left (hbound.trans hkη) bot_le)
    (mul_le_mul_of_nonneg_left hFG.le bot_le))).trans_lt ?_⟩
  rw [hnum]
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith)

/-- The half-norm density transfers to the inverse amplitudes on the
original Lebesgue space without changing the Ward tests. -/
theorem wardImage_dense {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
    {b C : ℝ} {z : Label} {D : Diamond e b z} {H : Harmonics} {positive : Bool}
    (V : Inverse H D positive C) {F : Profile} (hF : completed D.B F) :
    ∃ J : ℕ → Source, (∀ n, completeIn D (J n)) ∧
      L2Limit atTop (fun n => V.f (V.read (J n))) (V.f F) := by
  have hExist (n : ℕ) : ∃ J, completeIn D J ∧
      halfSq (V.read J-F) < ENNReal.ofReal ((1/((n:ℝ)+1))^2) :=
    wardProfile_half_dense V hF (by positivity)
  choose J hJ hSmall using hExist
  have hC (n : ℕ) := (V.trace (J n) (hJ n)).1.1
  have h := inverseAmp_tendsto_of_completed_differences V hF hC
    (fun n => completed_sub_profiles (hC n) hF) (fun n => (hSmall n).le)
  have hv (n : ℕ) := (V.norm _ (hC n)).1
  have hf := (V.norm _ hF).1
  exact ⟨J, hJ, hf, Eventually.of_forall hv, (ampLp_tendsto hv hf).mp h⟩

open QG.Scalar.Geometry (boundedReal_limit)

/-- The full Ward density clause at the physical fixed mark, for the
same inverse and every positive common dilation. -/
theorem flatMark_completedDensity {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {b C : ℝ} {D : Diamond e b (0 : Label)}
    {H : Harmonics} (V : Inverse H D false C) (S : History → Tangent) {L : ℝ}
    (hL : 0 < L) {F : Profile} (hF : completed D.B F) :
    ∃ J : ℕ → Source, (∀ n, completeIn D (J n)) ∧
      L2Limit atTop (fun n => flatMarkedAmplitude S L (V.f (V.read (J n))))
        (flatMarkedAmplitude S L (V.f F)) := by
  obtain ⟨J, hJ, hlim⟩ := wardImage_dense V hF
  let T := (S [(0,0)]).direct
  let a (n : ℕ) := T (V.f (V.read (J n)))
  let f := T (V.f F)
  have h : L2Limit atTop a f := boundedReal_limit (S [(0,0)]).continuous.1 hlim
  refine ⟨J, hJ, dilate_valid hL h.1, h.2.1.mono (fun _ hn => dilate_valid hL hn), ?_⟩
  change Tendsto (fun n => normAmp (dilate L (a n) - dilate L f)) atTop (𝓝 0)
  apply h.2.2.congr
  intro n
  have he : dilate L (a n) - dilate L f = dilate L (a n-f) := by
    funext k i
    simp only [dilate, Pi.sub_apply, mul_sub]
  rw [he]
  unfold normAmp
  rw [dilate_pair hL]

end QG.Scalar.Laboratory
