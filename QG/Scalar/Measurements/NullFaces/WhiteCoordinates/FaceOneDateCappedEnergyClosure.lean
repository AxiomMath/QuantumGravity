import QG.Scalar.Measurements.NullFaces.Operators.FaceStepEnergy
import QG.Boson.GraphCore
import QG.Spectral.Cuts
import QG.Spectral.Powers

/-! Removal of the one-particle energy cap on the maximal physical graph. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson QG.Recognition QG.Spectral

namespace QG.Scalar.Laboratory

private theorem cappedJointWeight_measurable (h D : ℝ) :
    Measurable (fun k : Space3 => min D (1 + h * ‖k‖)) := by fun_prop

/-- The additive physical energy-plus-count spectrum with a cap on each
particle separately. The particle and spectator coordinates are unchanged. -/
def oneDateCappedJointSpectrum {H : Hilbert} (S : Sectors H) (h D : ℝ) : Spectrum H :=
  (faceStepEnergyShell _ (cappedJointWeight_measurable h D)).spectral S

private theorem cappedJoint_sharpCut {h D : ℝ} (hh : 0 ≤ h) (m r : ℕ) (hD : (r : ℝ) < D)
    {n : ℕ} (k : Shell n) :
    cut (powerSymbol (m : ℝ)) r
        ((faceStepEnergyShell _ (cappedJointWeight_measurable h D)).value n k) =
      cut (powerSymbol (m : ℝ)) r ((shellEnergy h 1).value n k) := by
  classical
  let a (i : Fin n) := 1 + h * ‖k i‖
  let c : ℝ := ∑ i : Fin n, min D (a i)
  let e : ℝ := ∑ i : Fin n, a i
  change cut (powerSymbol (m : ℝ)) r c = cut (powerSymbol (m : ℝ)) r _
  have he : (shellEnergy h 1).value n k = e := by
    change (∑ i : Fin n, (h * ‖k i‖ + 1)) = ∑ i : Fin n, a i
    apply Finset.sum_congr rfl
    intro i _
    exact add_comm _ _
  rw [he]
  by_cases hall : ∀ i, a i ≤ D
  · have hce : c = e := Finset.sum_congr rfl fun i _ => min_eq_right (hall i)
    rw [hce]
  by_cases hm : m = 0
  · subst m
    have hzero : powerSymbol (↑(0 : ℕ)) = (1 : ℝ → ℂ) := by
      funext t
      simp [powerSymbol]
    rw [hzero]
    by_cases hr : (1 : ℝ) ≤ r
    · have hc' : c ∈ band (1 : ℝ → ℂ) r := by simpa [band] using hr
      have he' : e ∈ band (1 : ℝ → ℂ) r := by simpa [band] using hr
      simp [cut, hc', he']
    · have hc' : c ∉ band (1 : ℝ → ℂ) r := by simpa [band] using hr
      have he' : e ∉ band (1 : ℝ → ℂ) r := by simpa [band] using hr
      simp [cut, hc', he']
  push Not at hall
  obtain ⟨i, hi⟩ := hall
  have hD₀ : 0 ≤ D := (Nat.cast_nonneg r).trans hD.le
  have hA (j : Fin n) : 0 ≤ a j := by dsimp [a]; positivity
  have hc : D ≤ c := by
    change D ≤ ∑ j : Fin n, min D (a j)
    refine (min_eq_left hi.le).ge.trans ?_
    exact Finset.single_le_sum (f := fun j => min D (a j)) (fun j _ => le_min hD₀ (hA j))
      (Finset.mem_univ i)
  have hce : c ≤ e := Finset.sum_le_sum fun j _ => min_le_right D (a j)
  have outside {x : ℝ} (hx : D ≤ x) : x ∉ band (powerSymbol (m : ℝ)) r := by
    have hx₀ : 0 ≤ x := hD₀.trans hx
    have h1 : 1 ≤ 1 + x := by linarith
    have hpow : 1 + x ≤ (1 + x)^m := by
      simpa only [pow_one] using pow_le_pow_right₀ h1 (Nat.one_le_iff_ne_zero.mpr hm)
    have hnorm : ‖powerSymbol (m : ℝ) x‖ = (1 + x)^m := by
      unfold powerSymbol
      rw [Real.rpow_natCast, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (by linarith) m)]
    change ¬ ‖powerSymbol (m : ℝ) x‖ ≤ (r : ℝ)
    rw [hnorm]
    exact not_le.mpr (hD.trans_le (hx.trans ((by linarith : x ≤ 1 + x).trans hpow)))
  simp [cut, outside hc, outside (hc.trans hce)]

/-- Uniform maximal graph bounds at every one-particle cap imply the
bound for the original joint energy at the same integer order and price. -/
theorem oneDateCappedJointSpectrum_uncap {H : Hilbert} (S : Sectors H) {h : ℝ} (hh : 0 ≤ h)
    (m : ℕ) (v : H.E) (C : ℝ)
    (hBound : ∀ D ≥ (1 : ℝ), (oneDateCappedJointSpectrum S h D).graphBound m v C) :
    (S.jointEnergy h 1).graphBound m v C := by
  let E := S.jointEnergy h 1
  change ∃ w, Graph (E.mult (powerSymbol (m : ℝ))) v w ∧ ‖w‖ ≤ C
  apply (sharpCutBound E (powerMeas (m : ℝ)) v C).mpr
  intro r
  let D : ℝ := (r : ℝ) + 1
  let A := oneDateCappedJointSpectrum S h D
  have hD : (1 : ℝ) ≤ D := le_add_of_nonneg_left (Nat.cast_nonneg r)
  have hR : (r : ℝ) < D := by dsimp only [D]; linarith
  let f := cut (powerSymbol (m : ℝ)) r
  have hf := cutBB (powerMeas (m : ℝ)) r
  have hEq : E.bounded f v = A.bounded f v := by
    apply S.ext
    intro n
    filter_upwards [(shellEnergy h 1).spectral_bounded S hf n v,
      (faceStepEnergyShell _ (cappedJointWeight_measurable h D)).spectral_bounded S hf n v]
      with k hk hk'
    change S.wave n (((shellEnergy h 1).spectral S).bounded f v) k =
      S.wave n (((faceStepEnergyShell _ (cappedJointWeight_measurable h D)).spectral S).bounded f v) k
    dsimp only [f]
    rw [hk, hk', cappedJoint_sharpCut hh m r hR k]
  rw [hEq]
  exact (sharpCutBound A (powerMeas (m : ℝ)) v C).mp (hBound D hD) r

/-- Putting a cap on each particle contracts every nonnegative power on
the original joint-energy graph. -/
theorem oneDateCappedJointSpectrum_domination {H : Hilbert} (S : Sectors H) {h D : ℝ}
    (hh : 0 ≤ h) (hD : 1 ≤ D) {p : ℝ} (hp : 0 ≤ p) {v w : H.E}
    (hw : Graph ((S.jointEnergy h 1).power p) v w) :
    (oneDateCappedJointSpectrum S h D).graphBound p v ‖w‖ := by
  let F := shellEnergy h 1
  let A := faceStepEnergyShell _ (cappedJointWeight_measurable h D)
  let J : ShellObservable (ℝ × ℝ) :=
    ⟨fun n k => (F.value n k, A.value n k),
      fun n => (F.measurable n).prodMk (A.measurable n),
      fun n σ k => Prod.ext (F.perm n σ k) (A.perm n σ k)⟩
  let E := J.spectral S
  let f := powerSymbol p ∘ (Prod.fst : ℝ × ℝ → ℝ)
  let g := powerSymbol p ∘ (Prod.snd : ℝ × ℝ → ℝ)
  have hf : Measurable f := (powerMeas p).comp measurable_fst
  have hg : Measurable g := (powerMeas p).comp measurable_snd
  have hW : Graph (E.mult f) v w := (J.spectral_graph S hf v w).mpr
    ((F.spectral_graph S (powerMeas p) v w).mp hw)
  have hDom : ∀ᵐ t ∂E.law v, ‖g t‖ ≤ (1 : ℝ) * ‖f t‖ := by
    change ∀ᵐ t ∂(J.spectral S).law v, ‖g t‖ ≤ (1 : ℝ) * ‖f t‖
    rw [J.spectral_law, Measure.ae_sum_iff]
    intro i
    rw [ae_map_iff (J.label_measurable i).aemeasurable (measurableSet_le hg.norm (hf.norm.const_mul 1))]
    apply ae_of_all
    intro k
    let c : ℝ := ∑ j : Fin i.1, min D (1 + h * ‖k j‖)
    let e : ℝ := ∑ j : Fin i.1, (h * ‖k j‖ + 1)
    change ‖powerSymbol p c‖ ≤ 1 * ‖powerSymbol p e‖
    have hc : 0 ≤ c := Finset.sum_nonneg fun j _ => le_min (zero_le_one.trans hD) (by positivity)
    have hce : c ≤ e := Finset.sum_le_sum fun j _ =>
      (min_le_right D (1 + h * ‖k j‖)).trans_eq (add_comm _ _)
    have he : 0 ≤ e := hc.trans hce
    rw [one_mul, powerSymbol, powerSymbol, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    exact Real.rpow_le_rpow (by linarith) (by linarith) hp
  obtain ⟨z, hz, hZ⟩ := graphOfDomination hg hf hW zero_le_one hDom
  refine ⟨z, (A.spectral_graph S (powerMeas p) v z).mpr ((J.spectral_graph S hg v z).mp hz), ?_⟩
  simpa only [one_mul] using hZ

/-- A cap-uniform transfer for a fixed unitary gives the maximal physical
transfer with the very same price. Apply this once to each direction of
an ordered metaplectic lift. -/
theorem oneDateCappedJointSpectrum_transfer {H : Hilbert} (S : Sectors H) {h : ℝ} (hh : 0 ≤ h)
    (U : Unitary H H) {p : ℝ} (hp : 0 ≤ p) (m : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hTransfer : ∀ D ≥ (1 : ℝ), let A := oneDateCappedJointSpectrum S h D
      ∀ v w, Graph (A.power p) v w → A.graphBound m (U v) (C * ‖w‖)) :
    let E := S.jointEnergy h 1
    ∀ v w, Graph (E.power p) v w → E.graphBound m (U v) (C * ‖w‖) := by
  intro E v w hw
  apply oneDateCappedJointSpectrum_uncap S hh m (U v) (C * ‖w‖)
  intro D hD
  obtain ⟨r, hr, hR⟩ := oneDateCappedJointSpectrum_domination S hh hD hp hw
  obtain ⟨z, hz, hZ⟩ := hTransfer D hD v r hr
  exact ⟨z, hz, hZ.trans (mul_le_mul_of_nonneg_left hR hC)⟩


end QG.Scalar.Laboratory
