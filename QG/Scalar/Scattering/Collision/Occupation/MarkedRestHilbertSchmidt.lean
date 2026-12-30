import QG.Scalar.Scattering.Collision.Occupation.MarkedRestPointwiseSquare

/-! The full physical marked rest column in a fixed unit-rest Hilbert space. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

/-- Multiplication by (m) incorporates the exact outgoing mass-squared
density into the unit-rest (L^2) norm. -/
def markedPhysicalRestColumn (A : CollisionData) (c : Constants) {P : Four}
    (hA : A.Rs ≤ 1/2) (hP : P ∈ futureCone) (hz : c.vertex * invariantMass P < 1)
    (u : AngularIndex) : Lp ℂ 2 markedRestPhase :=
  invariantMass P • markedRestColumn A c hA hP hz u

private theorem norm_markedPhysicalRestColumn_ofReal_sq_eq
    (A : CollisionData) (c : Constants) {P : Four}
    (hA : A.Rs ≤ 1/2) (hP : P ∈ futureCone) (hz : c.vertex * invariantMass P < 1)
    (u : AngularIndex) :
    ENNReal.ofReal (‖markedPhysicalRestColumn A c hA hP hz u‖^2) =
      restFibreWeight 1 P * ∫⁻ v, ENNReal.ofReal (‖markedRestKernel A c P u v‖^2) ∂markedRestPhase := by
  let k := markedRestColumn A c hA hP hz u
  have hk : Integrable (fun v => ‖markedRestKernel A c P u v‖^2) markedRestPhase := by
    have hi : Integrable (fun v => ‖k v‖^2) markedRestPhase :=
      (Lp.memLp k).integrable_norm_pow (by decide : 2 ≠ 0)
    exact hi.congr ((markedRestColumn_ae_eq A c hA hP hz u).mono fun v hv => by
      change ‖k v‖^2 = _
      rw [hv])
  rw [markedPhysicalRestColumn, norm_smul, Real.norm_of_nonneg (invariantMass_pos_of_future P hP).le,
    mul_pow, ENNReal.ofReal_mul (sq_nonneg _), norm_markedRestColumn_sq_eq A c hA hP hz,
    ofReal_integral_eq_lintegral_ofReal hk (ae_of_all _ fun _ => sq_nonneg _)]
  rfl

private theorem weighted_lintegral_spin_eq {X Y I J : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace J] [MeasurableSingletonClass J] [Fintype I] [Fintype J]
    {μ : Measure X} {ν : Measure Y} [SFinite ν] {w : ℝ≥0∞} (hw : w ≠ ⊤)
    {F : (X × I) × (Y × J) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ u, w * ∫⁻ v, F (u, v) ∂ν.prod Measure.count ∂μ.prod Measure.count) =
      ∑ i : I, ∑ j : J, w * ∫⁻ xy : X × Y, F ((xy.1, i), (xy.2, j)) ∂μ.prod ν := by
  have hM : Measurable (fun u => w * ∫⁻ v, F (u, v) ∂ν.prod Measure.count) :=
    measurable_const.mul hF.lintegral_prod_right'
  rw [lintegral_prod _ hM.aemeasurable]
  simp_rw [lintegral_count, tsum_fintype]
  have hMi (i : I) : Measurable (fun u : X => w * ∫⁻ v, F ((u, i), v) ∂ν.prod Measure.count) :=
    hM.comp (measurable_prodMk_right (y := i))
  rw [lintegral_finsetSum _ (fun i _ => hMi i)]
  apply Finset.sum_congr rfl
  intro i _
  have hG (u : X) : Measurable (fun v : Y × J => F ((u, i), v)) :=
    hF.comp (measurable_prodMk_left (x := (u, i)))
  have hQ (j : J) : Measurable (fun z : X × Y => F ((z.1, i), (z.2, j))) :=
    hF.comp ((measurable_fst.prodMk measurable_const).prodMk (measurable_snd.prodMk measurable_const))
  calc
    _ = ∫⁻ u : X, w * (∫⁻ y : Y, ∑ j : J, F ((u, i), (y, j)) ∂ν) ∂μ := by
      refine lintegral_congr fun u => ?_
      congr 1
      rw [lintegral_prod _ (hG u).aemeasurable]
      simp_rw [lintegral_count, tsum_fintype]
    _ = ∫⁻ u : X, ∑ j : J, w * ∫⁻ y, F ((u, i), (y, j)) ∂ν ∂μ := by
      refine lintegral_congr fun u => ?_
      have hU (j : J) : Measurable (fun y : Y => F ((u, i), (y, j))) :=
        (hQ j).comp (measurable_prodMk_left (x := u))
      rw [lintegral_finsetSum _ (fun j _ => hU j), Finset.mul_sum]
    _ = _ := by
      have hI (j : J) : Measurable (fun u : X =>
          w * ∫⁻ y : Y, F ((u, i), (y, j)) ∂ν) :=
        measurable_const.mul (hQ j).lintegral_prod_right'
      rw [lintegral_finsetSum _ (fun j _ => hI j)]
      apply Finset.sum_congr rfl
      intro j _
      rw [lintegral_const_mul' _ _ hw, lintegral_prod _ (hQ j).aemeasurable]

/-- Integrating the squared physical Hilbert norm of the column equals the
sum of all spin entries on the conserving rest chart. -/
theorem lintegral_norm_markedPhysicalRestColumn_sq_eq
    (A : CollisionData) (c : Constants) {P : Four}
    (hA : A.Rs ≤ 1/2) (hP : P ∈ futureCone) (hz : c.vertex * invariantMass P < 1) :
    (∫⁻ u, ENNReal.ofReal (‖markedPhysicalRestColumn A c hA hP hz u‖^2) ∂angularPhase) =
      ∑ i : Hel, ∑ j : Spins 3, markedRestEntrySquare A c i j P := by
  let F (uv : AngularIndex × MarkedRestIndex) :=
    ENNReal.ofReal (‖markedRestKernel A c P uv.1 uv.2‖^2)
  have hF : Measurable F :=
    (((measurable_markedRestKernel A c).comp
      (measurable_prodMk_left (x := P))).norm.pow_const 2).ennreal_ofReal
  simp_rw [norm_markedPhysicalRestColumn_ofReal_sq_eq A c hA hP hz]
  exact weighted_lintegral_spin_eq (μ := phaseTwo) (ν := restShapeVolume 1)
    (restFibreWeight_ne_top 1 P) hF

/-- Every future timelike total one passes to the marked rest fibre has the
sharp Hilbert–Schmidt square bound. The constant is independent of the
laboratory boost. -/
theorem exists_lintegral_norm_markedPhysicalRestColumn_sq_bound (c : Constants) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ b : ℕ, ∀ (A : CollisionData) (P : Four)
        (hA : A.Rs ≤ 1/2) (hP : P ∈ futureCone) (hz : c.vertex * invariantMass P < 1),
      (∫⁻ u, ENNReal.ofReal (‖markedPhysicalRestColumn A c hA hP hz u‖^2) ∂angularPhase) ≤
        (Fintype.card Hel : ℝ≥0∞) * (Fintype.card (Spins 3) : ℝ≥0∞) *
          (9 * addedMarkSquareBound (C * invariantMass P^3 *
            (1 + Real.log (1/(c.vertex * invariantMass P)))^b) (c.vertex * invariantMass P)) := by
  obtain ⟨C, hC, b, hB⟩ := exists_markedRestEntrySquare_bound c
  refine ⟨C, hC, b, ?_⟩
  intro A P hA hP hz
  rw [lintegral_norm_markedPhysicalRestColumn_sq_eq A c hA hP hz]
  calc
    _ ≤ ∑ _ : Hel, ∑ _ : Spins 3,
        9 * addedMarkSquareBound (C * invariantMass P^3 *
          (1 + Real.log (1/(c.vertex * invariantMass P)))^b) (c.vertex * invariantMass P) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hB A P hA hP hz i j
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

end QG.Scalar.Scattering
