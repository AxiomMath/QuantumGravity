import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureAngularProfile

/-! Paired compact profiles and exact momentum laws for the physical
Tomita graph. -/

noncomputable section

open Filter Function MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Canonical.Null
open QG.Scalar.Barriers
open scoped ComplexConjugate ENNReal

namespace QG.Scalar.Laboratory

open private offsetMeasure enclosureProfile_norm compactFourier_congr compactFourier_integrable from
  QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureProfileLimit
open private enclosurePhase from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCompactFourier

local notation "Angular" => AreaComplexModes

/-- The angular screen's real conjugation in the original real harmonic
basis, used on compact offset profiles. -/
def areaEnclosureProfileConj : Angular →ₗᵢ[ℝ] Angular where
  toFun := areaAngularConj ModeIndex
  map_add' := map_add (areaAngularConj ModeIndex)
  map_smul' := areaAngularConj_real_smul
  norm_map' := (areaAngularConj ModeIndex).norm_map

theorem areaEnclosureProfileConj_smul (z : ℂ) (x : Angular) :
    areaEnclosureProfileConj (z • x) = conj z • areaEnclosureProfileConj x :=
  (areaAngularConj ModeIndex).map_smulₛₗ z x

private theorem physicalFourier_add_smul {a b ℏ : ℝ} {f g : ℝ → Angular}
    (hf : Integrable f (offsetMeasure a b)) (hg : Integrable g (offsetMeasure a b))
    (w z : ℂ) :
    areaEnclosurePhysicalFourier ℏ a b (fun x => f x + w • g x) z =
      areaEnclosurePhysicalFourier ℏ a b f z + w • areaEnclosurePhysicalFourier ℏ a b g z := by
  unfold areaEnclosurePhysicalFourier areaEnclosureCompactFourier
  have he : (fun x : ℝ => Complex.exp (enclosurePhase x * z) • (f x + w • g x)) =
      (fun x => Complex.exp (enclosurePhase x * z) • f x) +
      w • (fun x => Complex.exp (enclosurePhase x * z) • g x) := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_add, smul_comm (Complex.exp (enclosurePhase x * z))]
  let F := fun x : ℝ => Complex.exp (enclosurePhase x * z) • f x
  let G := fun x : ℝ => Complex.exp (enclosurePhase x * z) • g x
  let μ := offsetMeasure a b
  have hAdd : integral μ (F + w • G) = integral μ F + integral μ (w • G) :=
    integral_add (compactFourier_integrable hf z) ((compactFourier_integrable hg z).smul w)
  have hSmul : integral μ (w • G) = w • integral μ G := integral_smul w G
  have hSum : integral μ (F + w • G) = integral μ F + w • integral μ G :=
    hAdd.trans (congrArg (integral μ F + ·) hSmul)
  let L : Angular →L[ℂ] Angular :=
    Real.sqrt (2/ℏ) • ((Real.sqrt (2*Real.pi))⁻¹ • ContinuousLinearMap.id ℂ Angular)
  rw [he]
  change L (integral μ (F + w • G)) = L (integral μ F) + w • L (integral μ G)
  rw [hSum, L.map_add, L.map_smul]

private theorem profileCoord_law {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} (B : FlatInverse e H I)
    (t : ℝ) (v w : AreaAngularLogit ModeIndex c) (z : ℂ)
    {f g : ℝ → Angular} (hf : MemLp f 2 (offsetMeasure I.A I.B))
    (hg : MemLp g 2 (offsetMeasure I.A I.B))
    (hF : ∀ j : ModeIndex, areaEnclosureScreenCoordinates t (areaEnclosureChiralScreenEquiv B t v) j
      =ᵐ[areaRadialMeasure] fun p =>
        (Real.sqrt p.val : ℂ) * (areaEnclosurePhysicalFourier c.hbar I.A I.B f p.val) j)
    (hG : ∀ j : ModeIndex, areaEnclosureScreenCoordinates t (areaEnclosureChiralScreenEquiv B t w) j
      =ᵐ[areaRadialMeasure] fun p =>
        (Real.sqrt p.val : ℂ) * (areaEnclosurePhysicalFourier c.hbar I.A I.B g p.val) j) :
    areaEnclosureScreenMomentum.law (areaEnclosureChiralScreenEquiv B t (v + z • w)) =
      areaEnclosureRadialLaw (fun p =>
        areaEnclosurePhysicalFourier c.hbar I.A I.B (fun s => f s + z • g s) p) := by
  apply areaEnclosureScreenMomentum_law_of_coordinates _ _ _
    ((areaEnclosurePhysicalFourier_differentiable (hf.add (hg.const_smul z))).continuous.comp
      Complex.continuous_ofReal)
  intro j
  let u := areaEnclosureScreenCoordinates t (areaEnclosureChiralScreenEquiv B t v) j
  let w' := areaEnclosureScreenCoordinates t (areaEnclosureChiralScreenEquiv B t w) j
  simp only [map_add, map_smul]
  filter_upwards [Lp.coeFn_add u (z • w'), Lp.coeFn_smul z w', hF j, hG j]
    with p ha hs hp hq
  change (u + z • w') p = _
  change _ = (Real.sqrt p.val : ℂ) *
    (areaEnclosurePhysicalFourier c.hbar I.A I.B (fun s => f s + z • g s) p.val) j
  rw [ha, Pi.add_apply, hs, Pi.smul_apply, show u p = _ from hp, show w' p = _ from hq,
    physicalFourier_add_smul (hf.integrable (by norm_num)) (hg.integrable (by norm_num))]
  simp only [smul_eq_mul]
  change _ = (Real.sqrt p.val : ℂ) * ((areaEnclosurePhysicalFourier c.hbar I.A I.B f p.val) j +
    z * (areaEnclosurePhysicalFourier c.hbar I.A I.B g p.val) j)
  ring

set_option maxHeartbeats 1200000 in
/-- Every pair in the completed physical graph shares a single compact
offset profile and its literal conjugate. The two laws use the actual
Cartesian momentum projection on every measurable radial cut. -/
theorem areaEnclosureChiralScreenTomita_compactProfiles {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} (B : FlatInverse e H I)
    (t : ℝ) {v sv : dialScreen} (h : (v,sv) ∈ areaEnclosureChiralScreenTomita B t) :
    ∃ q : ℝ → Angular, MemLp q 2 (offsetMeasure I.A I.B) ∧
      Real.sqrt (∫ s in Icc I.A I.B, ‖q s‖^2) ≤
        ((I.B+2-I.A) * Real.sqrt (2*Real.pi*c.hbar)) * (‖v‖+‖sv‖) ∧
      areaEnclosureScreenMomentum.law v =
        areaEnclosureRadialLaw (fun p => areaEnclosurePhysicalFourier c.hbar I.A I.B q p) ∧
      areaEnclosureScreenMomentum.law sv = areaEnclosureRadialLaw (fun p =>
        areaEnclosurePhysicalFourier c.hbar I.A I.B (fun s => areaEnclosureProfileConj (q s)) p) := by
  classical
  rcases h with ⟨⟨u,su⟩, hG, he⟩
  rw [areaAngularLogitTomita_coordinates] at hG
  rcases hG with ⟨⟨a,b⟩, ⟨ha,hb⟩, hRead⟩
  have hvin : areaEnclosureChiralScreenEquiv B t (a + Complex.I • b) = v :=
    (congrArg (fun w => areaEnclosureChiralScreenEquiv B t w) (congrArg Prod.fst hRead)).trans
      (congrArg Prod.fst he)
  have hsv : areaEnclosureChiralScreenEquiv B t (a - Complex.I • b) = sv :=
    (congrArg (fun w => areaEnclosureChiralScreenEquiv B t w) (congrArg Prod.snd hRead)).trans
      (congrArg Prod.snd he)
  obtain ⟨f,hf,hRealF,hF⟩ := areaEnclosureChiral_angularProfile B t ha
  obtain ⟨g,hg,hRealG,hG⟩ := areaEnclosureChiral_angularProfile B t hb
  let q : ℝ → Angular := fun s => f s + Complex.I • g s
  let C := (I.B+2-I.A) * Real.sqrt (2*Real.pi*c.hbar)
  have hC : 0 ≤ C := by
    have hAB : I.A < I.B := by unfold Band.A Band.B; linarith [I.inside.1]
    exact mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hq : MemLp q 2 (offsetMeasure I.A I.B) := by
    change MemLp ((f : ℝ → Angular) + Complex.I • (g : ℝ → Angular)) 2 _
    exact (Lp.memLp f).add ((Lp.memLp g).const_smul Complex.I)
  have hQ : hq.toLp q = f + Complex.I • g := by
    apply Lp.ext
    filter_upwards [hq.coeFn_toLp, Lp.coeFn_add f (Complex.I • g), Lp.coeFn_smul Complex.I g]
      with s hs ha hi
    rw [hs,ha]
    change q s = f s + (Complex.I • g) s
    rw [hi]
    rfl
  have hFin : Real.sqrt (∫ s in Icc I.A I.B, ‖q s‖^2) = ‖f + Complex.I • g‖ := by
    rw [← hQ, enclosureProfile_norm]
    congr 1
    exact integral_congr_ae (hq.coeFn_toLp.mono fun _ hp => congrArg (fun y : Angular => ‖y‖^2) hp.symm)
  have hPlus : ‖a + Complex.I • b‖ = ‖v‖ := by
    rw [← hvin, (areaEnclosureChiralScreenEquiv B t).norm_map]
  have hMinus : ‖a - Complex.I • b‖ = ‖sv‖ := by
    rw [← hsv, (areaEnclosureChiralScreenEquiv B t).norm_map]
  have hSum : ‖a‖ + ‖b‖ ≤ ‖v‖ + ‖sv‖ := by
    have h₁ : (a + Complex.I • b) + (a - Complex.I • b) = (2 : ℂ) • a := by
      rw [two_smul]
      abel
    have h₂ : (a + Complex.I • b) - (a - Complex.I • b) = (2 : ℂ) • (Complex.I • b) := by
      rw [two_smul]
      abel
    have ha := norm_add_le (a + Complex.I • b) (a - Complex.I • b)
    have hb := norm_sub_le (a + Complex.I • b) (a - Complex.I • b)
    rw [h₁, norm_smul, Complex.norm_ofNat, hPlus, hMinus] at ha
    rw [h₂, norm_smul, Complex.norm_ofNat, norm_smul, Complex.norm_I, one_mul, hPlus, hMinus] at hb
    linarith
  refine ⟨q,hq,?_,?_,?_⟩
  · rw [hFin]
    calc
      ‖f + Complex.I • g‖ ≤ ‖f‖ + ‖g‖ := by
        simpa only [norm_smul, Complex.norm_I, one_mul] using norm_add_le f (Complex.I • g)
      _ ≤ C * (‖a‖ + ‖b‖) := by rw [mul_add]; exact add_le_add hf hg
      _ ≤ C * (‖v‖ + ‖sv‖) := mul_le_mul_of_nonneg_left hSum hC
  · rw [← hvin]
    exact profileCoord_law B t a b Complex.I (Lp.memLp f) (Lp.memLp g) hF hG
  · have hConj : (fun s => areaEnclosureProfileConj (q s)) =ᵐ[offsetMeasure I.A I.B]
        (fun s => f s + (-Complex.I) • g s) := by
      filter_upwards [hRealF,hRealG] with s hf hg
      rw [show q s = f s + Complex.I • g s from rfl, map_add, areaEnclosureProfileConj_smul,
        Complex.conj_I, show areaEnclosureProfileConj (f s) = f s from hf,
        show areaEnclosureProfileConj (g s) = g s from hg]
    rw [← hsv, sub_eq_add_neg, ← neg_smul]
    refine (profileCoord_law B t a b (-Complex.I) (Lp.memLp f) (Lp.memLp g) hF hG).trans ?_
    congr 1
    funext p
    unfold areaEnclosurePhysicalFourier
    rw [compactFourier_congr hConj p |>.symm]

end QG.Scalar.Laboratory
