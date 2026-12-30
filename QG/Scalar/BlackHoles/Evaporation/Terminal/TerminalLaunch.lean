import QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinCoherentWindow
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalIdealSection
import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalRetainedOrbit
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalLowBodyWave
import QG.Scalar.BlackHoles.Records.Outgoing.ClockParseval
import QG.Registration.Complement

/-! The coherent launch on the original terminal measure. The four counted
signs cancel the square of the factor one half in the occupied seed. -/

noncomputable section

open MeasureTheory Filter QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open QG.Canonical QG.Canonical.BH.IdleLaw
open scoped Classical InnerProductSpace ENNReal

namespace QG.Scalar.Evaporation.TerminalLaunch

open ClockJoinCoherentWindow (seedMap)
open QG.Scalar.Microscopic.PhysicalCutCenter (visitPositiveSlice visit_opened_norm_le visitPositiveSlice_sum_le)
open private unitaryOp_pow_apply from QG.Scalar.BlackHoles.Microscopic.Partners.VisitExit
open private terminalIdeal_norm_sq_entry from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalIdealSection
open private clockHilbertBasis_hasSum from QG.Scalar.BlackHoles.Records.Outgoing.ClockParseval

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {p : Body.Calibration b} {Y : Body.Assignment f p}
  {T : Table B} {D : Placement Y T} {L : Chart D} {N : Link D L}
  {A : QG.Canonical.BH.Occupation B} {i : Bool} {R : ℝ} {h : R ≥ A.first}

/-- On the actually opened input the whole family of old factors has
squared norm at most the initial letter's squared norm, for any finite
list of keys. This includes superpositions of the three letters. -/
theorem exitOld_sum_le (N : Link D L) (A : QG.Canonical.BH.Occupation B)
    (i : Bool) (h : R ≥ A.first) (t : ℝ) (K : Finset (Live B)) (v : Letters.E) :
    (∑ s ∈ K, ∑ j, ‖exitOld N A i h s t v j‖ ^ 2) ≤ ‖v‖ ^ 2 := by
  let u := QG.ScalarModel.BH.IdleLaw.lateInput f (actualAt A i h t v)
  have hu : ‖u‖ = ‖v‖ := by
    simp only [u, QG.ScalarModel.BH.IdleLaw.lateInput, LinearIsometryEquiv.norm_map,
      actualAt, LinearIsometry.norm_map]
  calc
    _ ≤ ∑ s ∈ K, ‖opened N A i h s t v‖ ^ 2 :=
      Finset.sum_le_sum fun s _ => (N.source s).switch _
    _ ≤ ∑ s ∈ K, ‖visitPositiveSlice L s u‖ ^ 2 :=
      Finset.sum_le_sum fun s _ => pow_le_pow_left₀ (norm_nonneg _)
        (visit_opened_norm_le (N := N) (Occ := A) (i := i) (h := h) s t v) 2
    _ ≤ ‖u‖ ^ 2 := visitPositiveSlice_sum_le L K u
    _ = _ := by rw [hu]

variable {s : QG.ScalarModel.BH.IdleLaw.Setting}

private theorem finished_smul (P : Opening B s) {ε : ℝ} {v : P.transport.K.E}
    (hv : PartnerComparison.Finished P.transport P.noSlots ε v) (a : ℂ) :
    PartnerComparison.Finished P.transport P.noSlots (ε * ‖a‖) (a • v) := by
  rw [mul_comm]
  refine ⟨?_, fun n hn => ?_⟩
  · rw [map_smul, map_smul, ← smul_sub, norm_smul]
    exact mul_le_mul_of_nonneg_left hv.1 (norm_nonneg _)
  · obtain ⟨h₁, h₂⟩ := hv.2 n hn
    rw [← unitaryOp_pow_apply, ← unitaryOp_pow_apply, map_smul, map_smul,
      map_smul, map_smul, norm_smul, norm_smul, unitaryOp_pow_apply, unitaryOp_pow_apply]
    exact ⟨mul_le_mul_of_nonneg_left h₁ (norm_nonneg _),
      mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)⟩

private def row {n : ℕ} (basis : HilbertBasis ℕ ℂ x.H.E)
    (old : Fin n → x.H.E) (l : ℕ) : (Dits n).E :=
  WithLp.toLp 2 fun j => ⟪basis l, old j⟫_ℂ

private theorem row_finished (P : Opening B s) (G : Feed p P) (g : Mat3) (a : PartnerFrame.Signs)
    {ε : ℝ} (hfinish : ∀ u : (Dits P.orient).E, ‖u‖ ≤ 1 →
      PartnerComparison.Finished P.transport P.noSlots ε (seedMap P G g a u))
    (basis : HilbertBasis ℕ ℂ x.H.E) (old : Fin P.orient → x.H.E) (l : ℕ) :
    PartnerComparison.Finished P.transport P.noSlots (ε * ‖row (x := x) basis old l‖)
      (∑ j, ⟪basis l, old j⟫_ℂ • seed G g a j) := by
  let u := row (x := x) basis old l
  let z : ℂ := ‖u‖
  have hz : ‖z‖ = ‖u‖ := by simp [z]
  have hn : ‖z⁻¹ • u‖ ≤ 1 := by
    rw [norm_smul, norm_inv, hz]
    by_cases h : u = 0
    · simp [h]
    · rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  have hu : z • (z⁻¹ • u) = u := by
    by_cases h : u = 0
    · simp [h]
    · exact smul_inv_smul₀ (by simp [z, h]) u
  have hs := finished_smul P (hfinish _ hn) z
  rw [hz, ← map_smul, hu] at hs
  have he : seedMap P G g a u = ∑ j, ⟪basis l, old j⟫_ℂ • seed G g a j := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin P.orient) ℂ).sum_repr u]
    simp only [map_sum, map_smul]
    rfl
  rw [he] at hs
  exact hs

private theorem row_parseval {n : ℕ} (basis : HilbertBasis ℕ ℂ x.H.E)
    (old : Fin n → x.H.E) (ε : ℝ) :
    HasSum (fun l => (ε * ‖row (x := x) basis old l‖) ^ 2)
      (ε ^ 2 * ∑ j, ‖old j‖ ^ 2) := by
  have h (j : Fin n) : HasSum (fun l => ‖⟪basis l, old j⟫_ℂ‖ ^ 2) (‖old j‖ ^ 2) :=
    clockHilbertBasis_hasSum basis (old j)
  have hs := hasSum_sum (s := Finset.univ) (fun j _ => h j)
  refine (hs.mul_left (ε ^ 2)).congr_fun fun l => ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq]
  rfl

variable (Z : Sorted N A i h)

private def sourceRows (v : Letters.E) (s : Live B) (q : ReceiptPoint) (j : Fin (T.atKey s).orient) :=
  exitOld N A i h s Z.col v j (OldSpectrum.offset Z.col q.1)

private theorem launch_mass (basis : HilbertBasis ℕ ℂ x.H.E)
    (v : Letters.E) (s : Live B) (δ : ℝ) :
    (∑' l, ∫⁻ q, ENNReal.ofReal ((δ / 2 * ‖row (x := x) basis (sourceRows Z v s q) l‖) ^ 2)
        ∂terminalMeasure (T.atKey s).frame.μ) =
      ENNReal.ofReal (δ ^ 2 * ∑ j, ‖exitOld N A i h s Z.col v j‖ ^ 2) := by
  let P := T.atKey s
  let := P.frame.uniform.1
  let μ := terminalMeasure P.frame.μ
  let ν := P.frame.μ.prod (Measure.count : Measure PartnerFrame.Signs)
  let u := terminalIdeal_section (i := i) N h s Z.col v
  have hrow (l : ℕ) : AEMeasurable (fun q =>
      ENNReal.ofReal ((δ / 2 * ‖row (x := x) basis (sourceRows Z v s q) l‖) ^ 2)) μ := by
    simp_rw [mul_pow, EuclideanSpace.norm_sq_eq]
    apply AEMeasurable.ennreal_ofReal
    apply AEMeasurable.const_mul
    apply Finset.aemeasurable_fun_sum
    intro j _
    have ho : AEStronglyMeasurable (fun q => sourceRows Z v s q j) μ :=
      ((Lp.memLp (exitOld N A i h s Z.col v j)).comp_measurePreserving
        (OldSpectrum.offset_preserves Z.col)).aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_fst (ν := ν))
    exact (((innerSL ℂ (basis l)).continuous.comp_aestronglyMeasurable ho).norm.pow 2).aemeasurable
  have hi : Integrable (fun q => ‖u q‖ ^ 2) μ :=
    (Lp.memLp u).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hnorm : (∫ q, ‖u q‖ ^ 2 ∂μ) = ‖u‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ) u, L2.inner_def,
      ← integral_re (L2.integrable_inner (𝕜 := ℂ) u u)]
    exact integral_congr_ae (ae_of_all _ fun q => norm_sq_eq_re_inner (𝕜 := ℂ) (u q))
  rw [← lintegral_tsum hrow, ← terminalIdeal_section_norm_sq (i := i) N h s Z.col v]
  change _ = ENNReal.ofReal (δ ^ 2 * ‖u‖ ^ 2)
  rw [← hnorm, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
    (hi.const_mul _) (ae_of_all _ fun _ => by positivity)]
  apply lintegral_congr_ae
  filter_upwards [terminalIdeal_section_ae (i := i) N h s Z.col v,
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Four))).ae
      ((Measure.quasiMeasurePreserving_fst (ν := (Measure.count : Measure PartnerFrame.Signs))).ae
        P.frame.uniform.2.1)] with q hq hg
  have hs := row_parseval (x := x) basis (sourceRows Z v s q) (δ / 2)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs.summable, hs.tsum_eq,
    show u q = _ from hq, terminalIdeal_norm_sq_entry (i := i) N h s Z.col v q hg]
  unfold sourceRows
  congr 1
  ring

/-- The signed finish on the admitted orientation ball pays the entire
coherent launch for any input in the unit ball, without a dimension factor.
All residual dates and both strong exits are tested before summing. -/
theorem terminalLaunch_of_finished (δ : ℝ)
    (hfinish : ∀ s ∈ Z.settings, ∀ g : Mat3, spinFrame g → ∀ a : PartnerFrame.Signs,
      let P := T.atKey s
      ∀ u : (Dits P.orient).E, ‖u‖ ≤ 1 →
        PartnerComparison.Finished P.transport P.noSlots (δ / 2) (seedMap P (N.source s) g a u)) :
    terminalLaunch Z δ := by
  have hInfinite : ¬FiniteDimensional ℂ x.H.E := by
    intro hf
    exact Module.Finite.not_linearIndependent_of_infinite (R := ℂ) _
      (QG.Scalar.Microscopic.PhysicalLowBodyWave.vector_orthonormal B.H (0,0,0) x).linearIndependent
  let basis := QG.Registration.natBasis hInfinite
  refine ⟨basis, fun v hv =>
    ⟨fun s l q => δ / 2 * ‖row (x := x) basis (sourceRows Z v s q) l‖, ?_, ?_⟩⟩
  · intro s hs l
    let := (T.atKey s).frame.uniform.1
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Four))).ae
      ((Measure.quasiMeasurePreserving_fst (ν := (Measure.count : Measure PartnerFrame.Signs))).ae
        (T.atKey s).frame.uniform.2.1)] with q hg
    exact row_finished (T.atKey s) (N.source s) q.2.1 q.2.2
      (hfinish s hs q.2.1 hg q.2.2) basis (sourceRows Z v s q) l
  · simp_rw [launch_mass Z basis v]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (sq_nonneg _) (by positivity)),
      ← Finset.mul_sum]
    apply ENNReal.ofReal_le_ofReal
    have hmass := (exitOld_sum_le N A i h Z.col Z.settings v).trans
      (pow_le_pow_left₀ (norm_nonneg _) hv 2)
    rw [one_pow] at hmass
    exact mul_le_of_le_one_right (sq_nonneg _) hmass

end QG.Scalar.Evaporation.TerminalLaunch
