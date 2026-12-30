import QG.Scalar.Geometry.CalibrationNative.PhysicalNumberWindow
import QG.Scalar.Fields.Returns.Sharp.SharpReturnUntouchedEnergy
import QG.Scalar.Fields.Occupation.GuardDiagonals

/-! Energy-window estimates for the active additive observable on the physical Fock carrier. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Geometry.PhysicalEnergyWindow

open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral
open PhysicalNumberWindow
open private dampSymbol dampSymbol_bb damp_coherent number_graph_split undoSymbol undoSymbol_bb damp_undo
  lossSymbol lossSymbol_bb loss_apply norm_loss_le from QG.Scalar.Geometry.CalibrationNative.PhysicalNumberWindow

variable {H : Hilbert} {hbar : ℝ}

private def mulAmp (m : Space3 → ℝ) (f : Amp) : Amp :=
  fun k i => (m k : ℂ) * f k i

private theorem mulAmp_valid {m : Space3 → ℝ} (hm : Measurable m) {C : ℝ}
    (hC : ∀ k, |m k| ≤ C) {f : Amp} (hf : Amplitude f) : Amplitude (mulAmp m f) := by
  refine ⟨fun i => (hf.1 i).of_le_mul (c := C)
    (hm.complex_ofReal.aestronglyMeasurable.mul (hf.1 i).aestronglyMeasurable)
    (.of_forall fun k => ?_), ?_⟩
  · exact (norm_mul _ _).trans_le
      (mul_le_mul_of_nonneg_right (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hC k)
        (norm_nonneg _))
  · exact hf.2.mono fun k hk => screen_smul (m k : ℂ) hk

private theorem mulAmp_add (m : Space3 → ℝ) (f g : Amp) :
    mulAmp m (f + g) = mulAmp m f + mulAmp m g := by
  funext k i
  exact mul_add _ _ _

private theorem pair_mulAmp (m : Space3 → ℝ) (f g : Amp) :
    pairAmp (mulAmp m f) g = pairAmp f (mulAmp m g) := by
  apply integral_congr_ae
  apply ae_of_all
  intro k
  apply Finset.sum_congr rfl
  intro i _
  simp only [mulAmp, map_mul, Complex.conj_ofReal]
  ring

private def additiveSpectrum (F : Fock H hbar) (w : Space3 → ℝ) (hw : Measurable w) : Spectrum H :=
  (Fields.sharpAdditiveObservable w hw).spectral (NativeAntiWickOperator.sectors F)

private def gamma (F : Fock H hbar) (w : Space3 → ℝ) (hw : Measurable w) : Op H :=
  (additiveSpectrum F w hw).bounded (dampSymbol (Real.exp (-1)))

private theorem gamma_norm (F : Fock H hbar) (w : Space3 → ℝ) (hw : Measurable w) :
    ‖gamma F w hw‖ ≤ 1 := by
  have hq := Real.exp_pos (-1)
  have hq₁ : Real.exp (-1 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  refine boundedNorm _ (dampSymbol_bb hq hq₁) zero_le_one fun x => ?_
  rw [dampSymbol, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hq.le _)]
  exact Real.rpow_le_one hq.le hq₁ (le_max_right _ _)

private theorem gamma_coherent (F : Fock H hbar) {w : Space3 → ℝ} (hw : Measurable w)
    (hw₀ : ∀ k, 0 ≤ w k) {f : Amp} (hf : Amplitude f) :
    gamma F w hw (F.expVec f) = F.expVec (mulAmp (fun k => Real.exp (-w k)) f) := by
  let S := NativeAntiWickOperator.sectors F
  have hq := Real.exp_pos (-1)
  have hq₁ : Real.exp (-1 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hNew := mulAmp_valid (C := 1) hw.neg.exp
    (fun k => (abs_of_pos (Real.exp_pos _)).trans_le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hw₀ k)))) hf
  apply S.ext
  intro n
  filter_upwards [(Fields.sharpAdditiveObservable w hw).spectral_bounded S
      (dampSymbol_bb hq hq₁) n (F.expVec f), F.exponential f hf n,
    F.exponential _ hNew n] with k hG hF hV
  change F.wave n (gamma F w hw (F.expVec f)) k = _ • F.wave n (F.expVec f) k at hG
  change F.wave n (F.expVec (mulAmp (fun k => Real.exp (-w k)) f)) k = _ at hV
  change F.wave n (gamma F w hw (F.expVec f)) k =
    F.wave n (F.expVec (mulAmp (fun k => Real.exp (-w k)) f)) k
  rw [hG, hF, hV]
  have hPos : 0 ≤ ∑ i, w (k i) := Finset.sum_nonneg fun i _ => hw₀ (k i)
  have hProd : dampSymbol (Real.exp (-1)) ((Fields.sharpAdditiveObservable w hw).value n k) =
      ∏ i, ((Real.exp (-w (k i)) : ℝ) : ℂ) := by
    change ((Real.exp (-1) ^ max (∑ i, w (k i)) 0 : ℝ) : ℂ) = _
    rw [max_eq_left hPos, Real.rpow_def_of_pos hq, Real.log_exp, neg_one_mul, ← Finset.sum_neg_distrib,
      Real.exp_sum, Complex.ofReal_prod]
  funext i
  simp only [hProd, exponentialSector, mulAmp, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    mul_div_assoc]

/-- The real additive damping factors are on the original carrier. The two
displacement labels solve the coherent normal-ordering equations pointwise. -/
theorem weighted_damp_displacement (F : Fock H hbar)
    {w : Space3 → ℝ} (hw : Measurable w) (hw₀ : ∀ k, 0 ≤ w k)
    {L : ℝ} (hL : ∀ k, w k ≤ L)
    {f α β : Amp} (hf : Amplitude f) (hα : Amplitude α) (hβ : Amplitude β)
    (hA : mulAmp (fun k => Real.exp (-w k)) (α + mulAmp (fun k => Real.exp (w k - L)) β) = f)
    (hB : β + mulAmp (fun k => Real.exp (w k - L)) α = (Real.exp (-L) : ℂ) • f)
    (v : H.E) :
    let C := (pairAmp α α + pairAmp β β - pairAmp f f) / 2 +
      pairAmp α (mulAmp (fun k => Real.exp (w k - L)) β)
    F.D f (damp F (Real.exp (-L)) v) = Complex.exp C •
      gamma F w hw (F.D α (gamma F (fun k => L - w k) (measurable_const.sub hw) (F.D β v))) := by
  let q := Real.exp (-L)
  let M : Space3 → ℝ := fun k => Real.exp (w k - L)
  let G := gamma F (fun k => L - w k) (measurable_const.sub hw)
  let C := (pairAmp α α + pairAmp β β - pairAmp f f) / 2 + pairAmp α (mulAmp M β)
  let U (g : Amp) : Op H := (F.D g).toContinuousLinearEquiv.toContinuousLinearMap
  have hL₀ := (hw₀ (0 : Space3)).trans (hL 0)
  have hq := Real.exp_pos (-L)
  have hq₁ : q ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hL₀)
  have hM : Measurable M := (hw.sub measurable_const).exp
  have hbdd : ∀ k, |M k| ≤ (1 : ℝ) := fun k =>
    (abs_of_pos (Real.exp_pos _)).trans_le (Real.exp_le_one_iff.mpr (sub_nonpos.mpr (hL k)))
  have heq : U f * damp F q = Complex.exp C • (gamma F w hw * U α * G * U β) := by
    let e := fun z : {z : Amp // Amplitude z} => F.expVec z.1
    have hTotal : Total e := by
      apply (totalSpan e).mpr
      rw [show Set.range e = F.expVec '' {z | Amplitude z} by
        ext z
        exact ⟨fun ⟨g, h⟩ => ⟨g.1, g.2, h⟩, fun ⟨g, hg, h⟩ => ⟨⟨g, hg⟩, h⟩⟩]
      exact F.total
    apply onTotal hTotal
    intro z
    let g := z.1
    have hg := z.2
    have hMid : Amplitude (mulAmp M (β + g)) := mulAmp_valid hM hbdd (amplitude_add hβ hg)
    have hΓ {u : Amp} (hu : Amplitude u) : G (F.expVec u) = F.expVec (mulAmp M u) := by
      have hwL : Measurable (fun k => L - w k) := measurable_const.sub hw
      simpa only [G, M, neg_sub] using gamma_coherent F hwL (fun k => sub_nonneg.mpr (hL k)) hu
    change F.D f (damp F q (F.expVec g)) =
      Complex.exp C • gamma F w hw (F.D α (G (F.D β (F.expVec g))))
    rw [damp_coherent F hq hq₁ hg, F.ordinary _ _ hf (amplitude_smul _ hg), F.ordinary _ _ hβ hg,
      map_smul, hΓ (amplitude_add hβ hg), map_smul, F.ordinary _ _ hα hMid, map_smul, map_smul,
      gamma_coherent F hw hw₀ (amplitude_add hα hMid)]
    have hArg :
        mulAmp (fun k => Real.exp (-w k)) (α + mulAmp M (β + g)) = f + (q : ℂ) • g := by
      rw [mulAmp_add M β g, ← add_assoc, mulAmp_add, hA]
      congr 1
      funext k i
      simp only [mulAmp, Pi.smul_apply, smul_eq_mul, M, q]
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
      congr 3
      ring
    rw [hArg, smul_smul, smul_smul, ← Complex.exp_add, ← Complex.exp_add]
    apply congrArg (fun t : ℂ => t • F.expVec (f + (q : ℂ) • g))
    apply congrArg Complex.exp
    have hMix : pairAmp β g + pairAmp α (mulAmp M g) = (q : ℂ) * pairAmp f g := by
      rw [← pair_mulAmp, ← pair_add_left hβ (mulAmp_valid hM hbdd hα) hg, hB, pair_smul_left,
        Complex.conj_ofReal]
    rw [mulAmp_add, pair_add_right (mulAmp_valid hM hbdd hβ) (mulAmp_valid hM hbdd hg) hα,
      pair_smul_right]
    dsimp only [C]
    linear_combination hMix
  exact DFunLike.congr_fun heq v

private def tiltSymbol (t : ℝ) (x : ℝ) : ℂ := dampSymbol (Real.exp (-1)) (t*x)

private theorem tiltSymbol_bb (t : ℝ) : IsBoundedBorel (tiltSymbol t) := by
  obtain ⟨hm, B, hB⟩ := dampSymbol_bb (Real.exp_pos (-1))
    (Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0))
  exact ⟨hm.comp (measurable_const.mul measurable_id), B, fun x => hB (t*x)⟩

private theorem tiltSymbol_eq (t x : ℝ) : tiltSymbol t x = (Real.exp (-max (t*x) 0) : ℂ) := by
  unfold tiltSymbol dampSymbol
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, neg_one_mul]

private theorem gamma_tilt (F : Fock H hbar) {w : Space3 → ℝ} (hw : Measurable w) (t : ℝ)
    (v : H.E) : gamma F (fun k => t*w k) (measurable_const.mul hw) v =
      (additiveSpectrum F w hw).bounded (tiltSymbol t) v := by
  let S := NativeAntiWickOperator.sectors F
  have ht : Measurable (fun k => t*w k) := measurable_const.mul hw
  have hB := dampSymbol_bb (Real.exp_pos (-1))
    (Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0))
  apply S.ext
  intro n
  filter_upwards [(Fields.sharpAdditiveObservable _ ht).spectral_bounded S hB n v,
    (Fields.sharpAdditiveObservable _ hw).spectral_bounded S (tiltSymbol_bb t) n v] with k h₁ h₂
  change S.wave n (gamma F (fun k => t*w k) ht v) k =
    dampSymbol (Real.exp (-1)) (∑ i, t*w (k i)) • S.wave n v k at h₁
  change S.wave n ((additiveSpectrum F w hw).bounded (tiltSymbol t) v) k =
    tiltSymbol t (∑ i, w (k i)) • S.wave n v k at h₂
  rw [h₁, h₂, ← Finset.mul_sum, tiltSymbol]

private theorem loss_tilt_le (A : Spectrum H) (b : Plateau) (j : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (v : H.E) : ‖A.bounded (lossSymbol b j 1) (A.bounded (tiltSymbol t) v)‖ ≤
      Real.exp (-t*b.edge j) * ‖v‖ := by
  have hLoss := lossSymbol_bb b j 1
  have hTilt := tiltSymbol_bb t
  have hNorm : ‖A.bounded (lossSymbol b j 1 * tiltSymbol t)‖ ≤ Real.exp (-t*b.edge j) := by
    refine boundedNorm A (bbMul hLoss hTilt) (Real.exp_nonneg _) fun x => ?_
    obtain ⟨h₀, h₁⟩ := Fields.step_bounds (b.smooth j).2 x
    simp only [Pi.mul_apply, norm_mul, lossSymbol, div_one, tiltSymbol_eq, Complex.norm_real,
      Real.norm_of_nonneg h₀, Real.norm_of_nonneg (Real.exp_nonneg _)]
    by_cases hx : x ≤ b.edge j
    · rw [(b.smooth j).2.2.2.2.1 _ hx, zero_mul]
      exact Real.exp_nonneg _
    · refine (mul_le_of_le_one_left (Real.exp_nonneg _) h₁).trans ?_
      apply Real.exp_le_exp.mpr
      rw [neg_mul]
      exact neg_le_neg <| (mul_le_mul_of_nonneg_left (le_of_not_ge hx) ht).trans (le_max_left _ _)
  rw [boundedMul _ hLoss hTilt]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hNorm (norm_nonneg _))

/-- Low-count compression for the energy half, using the exact weighted
damping coefficient and the original displaced number-graph residual. -/
theorem displaced_additive_window_le (F : Fock H hbar) (b : Plateau) (j : ℕ)
    {w : Space3 → ℝ} (hw : Measurable w) (hw₀ : ∀ k, 0 ≤ w k)
    {t L K G : ℝ} (ht : 0 ≤ t) (hL : ∀ k, t*w k ≤ L) (hK : 0 ≤ K)
    {f α β : Amp} (hf : Amplitude f) (hα : Amplitude α) (hβ : Amplitude β)
    (hA : mulAmp (fun k => Real.exp (-(t*w k)))
      (α + mulAmp (fun k => Real.exp (t*w k - L)) β) = f)
    (hB : β + mulAmp (fun k => Real.exp (t*w k - L)) α = (Real.exp (-L) : ℂ) • f)
    {p : ℕ} {v : H.E} (hv : F.number.graphBound p v G) :
    let A := additiveSpectrum F w hw
    let C := (pairAmp α α + pairAmp β β - pairAmp f f) / 2 +
      pairAmp α (mulAmp (fun k => Real.exp (t*w k - L)) β)
    ‖b.window A j 1 (F.D f v) - F.D f v‖ ≤
      ((1+K)^(-(p : ℝ)) + Real.exp (C.re - t*b.edge j + L*K)) * G := by
  let A := additiveSpectrum F w hw
  let C := (pairAmp α α + pairAmp β β - pairAmp f f) / 2 +
    pairAmp α (mulAmp (fun k => Real.exp (t*w k - L)) β)
  let q := Real.exp (-L)
  let T := A.bounded (lossSymbol b j 1)
  have hL₀ := (mul_nonneg ht (hw₀ (0 : Space3))).trans (hL 0)
  have hq := Real.exp_pos (-L)
  have hq₁ : q ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hL₀)
  let u := F.number.bounded (undoSymbol q K) v
  let z := F.D α (gamma F (fun k => L - t*w k) (measurable_const.sub (measurable_const.mul hw)) (F.D β u))
  have hGraph := number_graph_split F hK hv
  have hU : ‖u‖ ≤ (q⁻¹)^K * G := by
    obtain ⟨hU, hUB⟩ := undoSymbol_bb hq hq₁ hK
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right (boundedNorm F.number hU (by positivity) hUB) (norm_nonneg _)).trans ?_
    exact mul_le_mul_of_nonneg_left hGraph.1 (by positivity)
  have hZ : ‖z‖ ≤ ‖u‖ := by
    dsimp only [z]
    rw [(F.D _).norm_map]
    apply (ContinuousLinearMap.le_opNorm _ _).trans
    rw [(F.D _).norm_map]
    exact mul_le_of_le_one_left (norm_nonneg _) (gamma_norm _ _ _)
  have hDamp := weighted_damp_displacement F (measurable_const.mul hw)
    (fun k => mul_nonneg ht (hw₀ k)) hL hf hα hβ hA hB u
  change F.D f (damp F q u) = Complex.exp C •
    gamma F (fun k => t*w k) (measurable_const.mul hw) z at hDamp
  have hLow : ‖T (F.D f (F.number.P (Iic K) v))‖ ≤ Real.exp (C.re - t*b.edge j + L*K) * G := by
    rw [← damp_undo F hq hq₁ hK v, hDamp, map_smul, norm_smul, Complex.norm_exp, gamma_tilt F hw]
    have hQ : (q⁻¹)^K = Real.exp (L*K) := by
      simp only [q, ← Real.exp_neg, neg_neg, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm L]
    calc
      _ ≤ Real.exp C.re * (Real.exp (-t*b.edge j) * ‖z‖) :=
        mul_le_mul_of_nonneg_left (loss_tilt_le A b j ht z) (Real.exp_nonneg _)
      _ ≤ Real.exp C.re * (Real.exp (-t*b.edge j) * ((q⁻¹)^K * G)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hZ.trans hU) (by positivity))
          (Real.exp_nonneg _)
      _ = _ := by rw [hQ, sub_eq_add_neg, ← neg_mul, Real.exp_add, Real.exp_add]; ring
  have hHigh : ‖T (F.D f (v - F.number.P (Iic K) v))‖ ≤ (1+K)^(-(p : ℝ)) * G := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [(F.D f).norm_map]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_loss_le _ _ _ _)).trans hGraph.2
  change ‖b.window A j 1 (F.D f v) - F.D f v‖ ≤ _
  rw [norm_sub_rev, ← loss_apply]
  have hDecomp : T (F.D f v) = T (F.D f (v - F.number.P (Iic K) v)) +
      T (F.D f (F.number.P (Iic K) v)) := by rw [← map_add, ← map_add, sub_add_cancel]
  change ‖T (F.D f v)‖ ≤ _
  rw [hDecomp]
  exact (norm_add_le _ _).trans ((add_le_add hHigh hLow).trans_eq (by ring))

/-- The active-energy operator installed in `Windows.low` is the original
additive weight, including its inclusive frequency threshold. -/
theorem active_energy_transport {c : Constants} {x : Realized c} {s : Schedule}
    {J : ℝ} {b : Guard.Cut x s J} (h : Canonical.BH.Windows b) (j : ℕ) :
    let w := fun k => scaledEdge (s.band j) (r j) (frequency c k)
    let hw : Measurable w := (Fields.measurable_scaledEdge (s.band j) (r j)).comp (by unfold frequency; fun_prop)
    Transported (additiveSpectrum x.F w hw) (h.activeEnergy j) (LinearIsometryEquiv.refl ℂ x.H.E) := by
  classical
  dsimp only
  intro D hD v
  let S := NativeAntiWickOperator.sectors x.F
  let w := fun k => scaledEdge (s.band j) (r j) (frequency c k)
  have hw : Measurable w := (Fields.measurable_scaledEdge (s.band j) (r j)).comp (by unfold frequency; fun_prop)
  apply S.ext
  intro n
  filter_upwards [(Fields.sharpAdditiveObservable w hw).spectral_event S D hD n v,
    h.low j D hD n v] with k h₁ h₂
  have hsum : (Fields.sharpAdditiveObservable w hw).value n k = sumEnergy c k (scaledEdge (s.band j) (r j)) := rfl
  rw [hsum] at h₁
  funext i
  have hEq := congrFun h₁ i
  change S.wave n ((Fields.sharpAdditiveObservable w hw).spectral S |>.P D v) k i =
    x.F.wave n ((h.activeEnergy j).P D v) k i
  change ∀ σ, x.F.wave n ((h.activeEnergy j).P D v) k σ =
    if sumEnergy c k (scaledEdge (s.band j) (r j)) ∈ D then S.wave n v k σ else 0 at h₂
  by_cases hm : sumEnergy c k (scaledEdge (s.band j) (r j)) ∈ D
  · exact (by simpa only [ite_eq_left hm] using hEq : _ = S.wave n v k i).trans
      (by simpa only [ite_eq_left hm] using (h₂ i).symm)
  · exact (by simpa only [ite_eq_right hm, Pi.zero_apply] using hEq : _ = (0 : ℂ)).trans
      (by simpa only [ite_eq_right hm] using (h₂ i).symm)

private def tiltAlpha (u : ℝ) : ℝ :=
  Real.exp u * (1 - (Real.exp (-1))^2) / (1 - (Real.exp (u-1))^2)

private def tiltBeta (u : ℝ) : ℝ :=
  Real.exp (-1) * (1 - (Real.exp u)^2) / (1 - (Real.exp (u-1))^2)

private theorem tilt_coefficients {u : ℝ} (hu : 0 ≤ u) (hu₁ : u ≤ 1/8) :
    let a := Real.exp u
    let q := Real.exp (-1)
    let m := Real.exp (u-1)
    let α := tiltAlpha u
    let β := tiltBeta u
    α + m*β = a ∧ β + m*α = q ∧ |α| ≤ 4 ∧ |β| ≤ 4 ∧
      (α^2 + β^2 - 1)/2 + α*m*β ≤ u + 7*u^2 := by
  let a := Real.exp u
  let q := Real.exp (-1)
  let m := Real.exp (u-1)
  let d := 1 - m^2
  let α := tiltAlpha u
  let β := tiltBeta u
  have ha : 0 < a := Real.exp_pos _
  have hq : 0 < q := Real.exp_pos _
  have hm : m = a*q := by
    dsimp only [m, a, q]
    rw [sub_eq_add_neg, Real.exp_add]
  have hqMax : q ≤ 1/2 := by
    dsimp only [q]
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hTwo : a^2 = Real.exp (2*u) := by
    dsimp only [a]
    rw [pow_two, ← Real.exp_add, two_mul]
  have hRemainder := Real.abs_exp_sub_one_sub_id_le
    (show |2*u| ≤ 1 by rw [abs_of_nonneg (by positivity)]; linarith)
  have haSq : 0 ≤ a^2 - 1 := by rw [hTwo]; linarith [Real.add_one_le_exp (2*u)]
  have haApprox : a^2 - 1 ≤ 2*u + 4*u^2 := by
    rw [hTwo]
    nlinarith only [le_abs_self (Real.exp (2*u)-1-2*u), hRemainder]
  have huSq : u^2 ≤ u/8 := by nlinarith only [mul_nonneg hu (sub_nonneg.mpr hu₁)]
  have haLin : a^2-1 ≤ 3*u := by linarith
  have haTwo : a ≤ 2 := by nlinarith only [haLin, hu₁, ha.le, sq_nonneg (a-2)]
  have hd : 1/2 ≤ d := by
    have hqSq : q^2 ≤ (1/2)^2 := pow_le_pow_left₀ hq.le hqMax _
    have hmSq : m^2 ≤ (1 + 3*u) * (1/2)^2 := by
      rw [hm, mul_pow]
      exact mul_le_mul (by linarith) hqSq (sq_nonneg _) (by positivity)
    dsimp only [d]
    linarith
  have hd₀ : 0 < d := by linarith
  have hd₁ : d ≤ 1 := sub_le_self _ (sq_nonneg _)
  have hαd : α*d = a*(1-q^2) := div_mul_cancel₀ _ hd₀.ne'
  have hβd : β*d = q*(1-a^2) := div_mul_cancel₀ _ hd₀.ne'
  have hA : α+m*β = a := by
    apply (mul_right_cancel₀ hd₀.ne')
    rw [add_mul, mul_assoc, hαd, hβd]
    dsimp [d]
    rw [hm]
    ring
  have hB : β+m*α = q := by
    apply (mul_right_cancel₀ hd₀.ne')
    rw [add_mul, mul_assoc, hβd, hαd]
    dsimp [d]
    rw [hm]
    ring
  have hα₀ : 0 ≤ α := by
    have h : q^2 ≤ 1 := by simpa using pow_le_pow_left₀ hq.le (show q ≤ 1 by linarith) 2
    exact div_nonneg (mul_nonneg ha.le (sub_nonneg.mpr h)) hd₀.le
  have hαMax : |α| ≤ 4 := by
    rw [abs_of_nonneg hα₀]
    change a*(1-q^2)/d ≤ 4
    apply (div_le_iff₀ hd₀).mpr
    have hLe := mul_le_of_le_one_right ha.le (sub_le_self (1 : ℝ) (sq_nonneg q))
    linarith
  have hβLin : |β| ≤ 3*u := by
    change |q*(1-a^2)/d| ≤ 3*u
    rw [abs_div, abs_mul, abs_of_pos hq, abs_of_pos hd₀, abs_of_nonpos (by linarith : 1-a^2 ≤ 0)]
    apply (div_le_iff₀ hd₀).mpr
    have hUpper := mul_le_mul hqMax haLin haSq (by norm_num : (0 : ℝ) ≤ 1/2)
    have hLower := mul_le_mul_of_nonneg_left hd (show 0 ≤ 3*u by positivity)
    linarith
  have hβSq : β^2 ≤ (3*u)^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg β) hβLin 2
    rwa [sq_abs] at h
  have hCost : (α^2 + β^2 - 1)/2 + α*m*β = (a^2-1)/2 + d*β^2/2 := by
    rw [← hA]
    dsimp only [d]
    ring
  refine ⟨hA, hB, hαMax, hβLin.trans (by linarith), ?_⟩
  rw [hCost]
  have hLe := mul_le_of_le_one_left (sq_nonneg β) hd₁
  nlinarith only [haApprox, hLe, hβSq, sq_nonneg u]

private def ampDensity (f : Amp) (k : Space3) : ℝ := ∑ i, ‖f k i‖^2

private theorem pair_weight_eq (a b : Space3 → ℝ) (f : Amp) :
    pairAmp (mulAmp a f) (mulAmp b f) = (∫ k, (a k*b k) * ampDensity f k : ℝ) := by
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  refine ae_of_all _ fun k => ?_
  simp only [mulAmp, map_mul, Complex.conj_ofReal, ampDensity, Finset.mul_sum, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_pow]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Complex.conj_mul']
  ring

private theorem ampDensity_mass {f : Amp} (hf : Amplitude f) :
    (∫ k, ampDensity f k) = (normAmp f)^2 := by
  have h := pair_weight_eq (fun _ => 1) (fun _ => 1) f
  have hId : mulAmp (fun _ => 1) f = f := by funext k i; simp [mulAmp]
  rw [hId, pair_norm_sq hf] at h
  simpa only [one_mul, Complex.ofReal_re, ← Complex.ofReal_pow] using congrArg Complex.re h.symm

/-- One-particle weighted mean of the physical coherent centre. -/
def additiveCentreMean (w : Space3 → ℝ) (f : Amp) : ℝ := ∫ k, w k * ampDensity f k

/-- The weighted window on a displaced number-graph ball. The edge margin
is measured relative to its actual active weighted mean. The quadratic
tilt price uses that same mean. -/
theorem displaced_additive_window_quantitative (F : Fock H hbar) (b : Plateau) (j : ℕ)
    {w : Space3 → ℝ} (hw : Measurable w) {W t K G : ℝ}
    (hw₀ : ∀ k, 0 ≤ w k) (hw₁ : ∀ k, w k ≤ W) (ht : 0 ≤ t) (hSmall : t*W ≤ 1/8)
    (hK : 0 ≤ K) {f : Amp} (hf : Amplitude f) {p : ℕ} {v : H.E}
    (hv : F.number.graphBound p v G) :
    let A := additiveSpectrum F w hw
    ‖b.window A j 1 (F.D f v) - F.D f v‖ ≤
      ((1+K)^(-(p : ℝ)) +
        Real.exp (-(t*(b.edge j - additiveCentreMean w f)) + 7*t*(t*W)*additiveCentreMean w f + K)) * G := by
  let u := fun k => t*w k
  let m := fun k => Real.exp (u k - 1)
  let a := tiltAlpha ∘ u
  let b₀ := tiltBeta ∘ u
  let α := mulAmp a f
  let β := mulAmp b₀ f
  have hu : ∀ k, 0 ≤ u k := fun k => mul_nonneg ht (hw₀ k)
  have huW : ∀ k, u k ≤ t*W := fun k => mul_le_mul_of_nonneg_left (hw₁ k) ht
  have hu₁ : ∀ k, u k ≤ 1/8 := fun k => (huW k).trans hSmall
  have hL : ∀ k, t*w k ≤ 1 := fun k => (hu₁ k).trans (by norm_num)
  have humeas : Measurable u := measurable_const.mul hw
  have hm : Measurable m := (humeas.sub measurable_const).exp
  have ha : Measurable a := by unfold a tiltAlpha; fun_prop
  have hb : Measurable b₀ := by unfold b₀ tiltBeta; fun_prop
  have haBound : ∀ k, |a k| ≤ 4 := fun k => (tilt_coefficients (hu k) (hu₁ k)).2.2.1
  have hbBound : ∀ k, |b₀ k| ≤ 4 := fun k => (tilt_coefficients (hu k) (hu₁ k)).2.2.2.1
  have hAlpha := mulAmp_valid ha haBound hf
  have hBeta := mulAmp_valid hb hbBound hf
  have hA : mulAmp (fun k => Real.exp (-(t*w k))) (α + mulAmp m β) = f := by
    funext k i
    have h := (tilt_coefficients (hu k) (hu₁ k)).1
    change a k + m k * b₀ k = Real.exp (u k) at h
    have hc : (a k : ℂ) + (m k : ℂ) * (b₀ k : ℂ) = (Real.exp (u k) : ℂ) := by exact_mod_cast h
    change (Real.exp (-u k) : ℂ) * ((a k : ℂ)*f k i + (m k : ℂ)*((b₀ k : ℂ)*f k i)) = _
    rw [← mul_assoc (m k : ℂ), ← add_mul, hc, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]
  have hB : β + mulAmp m α = (Real.exp (-1) : ℂ) • f := by
    funext k i
    have h := (tilt_coefficients (hu k) (hu₁ k)).2.1
    change b₀ k + m k * a k = Real.exp (-1) at h
    have hc : (b₀ k : ℂ) + (m k : ℂ) * (a k : ℂ) = (Real.exp (-1) : ℂ) := by exact_mod_cast h
    change (b₀ k : ℂ)*f k i + (m k : ℂ)*((a k : ℂ)*f k i) = _
    rw [← mul_assoc (m k : ℂ), ← add_mul, hc]
    rfl
  let C := (pairAmp α α + pairAmp β β - pairAmp f f) / 2 + pairAmp α (mulAmp m β)
  have hmβ : mulAmp m β = mulAmp (fun k => m k*b₀ k) f := by
    funext k i
    simp only [mulAmp, β, Complex.ofReal_mul, mul_assoc]
  have hAA (k : Space3) : |a k * a k| ≤ 16 := by
    rw [abs_mul]
    exact (mul_le_mul (haBound k) (haBound k) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hBB (k : Space3) : |b₀ k * b₀ k| ≤ 16 := by
    rw [abs_mul]
    exact (mul_le_mul (hbBound k) (hbBound k) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hmBound (k : Space3) : |m k| ≤ 1 := by
    dsimp only [m]
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (sub_nonpos.mpr (hL k))
  have hAB (k : Space3) : |a k * (m k*b₀ k)| ≤ 16 := by
    rw [abs_mul, abs_mul]
    have hx := mul_le_mul (hmBound k) (hbBound k) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    exact (mul_le_mul (haBound k) hx (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)).trans_eq (by norm_num)
  have hD : Integrable (ampDensity f) volume := integrable_finsetSum _ fun i _ => sqInt (hf.1 i)
  have hAAint := hD.bdd_mul (c := (16 : ℝ)) (ha.mul ha).aestronglyMeasurable
    (ae_of_all _ fun k => by simpa only [Real.norm_eq_abs, Pi.mul_apply] using hAA k)
  have hBBint := hD.bdd_mul (c := (16 : ℝ)) (hb.mul hb).aestronglyMeasurable
    (ae_of_all _ fun k => by simpa only [Real.norm_eq_abs, Pi.mul_apply] using hBB k)
  have hABint := hD.bdd_mul (c := (16 : ℝ)) (ha.mul (hm.mul hb)).aestronglyMeasurable
    (ae_of_all _ fun k => by simpa only [Real.norm_eq_abs, Pi.mul_apply] using hAB k)
  have hUInt := hD.bdd_mul (c := t*W) humeas.aestronglyMeasurable
    (ae_of_all _ fun k => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hu k)] using huW k)
  let cost := fun k => (((a k*a k)*ampDensity f k + (b₀ k*b₀ k)*ampDensity f k - ampDensity f k) / 2
    + (a k*(m k*b₀ k))*ampDensity f k)
  have hCostEq : C.re = ∫ k, cost k := by
    dsimp only [C]
    rw [hmβ, show α = mulAmp a f from rfl, show β = mulAmp b₀ f from rfl,
      pair_weight_eq, pair_weight_eq, pair_weight_eq, pair_norm_sq hf, ← Complex.ofReal_pow, ← ampDensity_mass hf]
    rw [← Complex.ofReal_add, ← Complex.ofReal_sub, ← Complex.ofReal_ofNat,
      ← Complex.ofReal_div, ← Complex.ofReal_add, Complex.ofReal_re]
    have hMix := integral_add (((hAAint.add hBBint).sub hD).div_const 2) hABint
    have hSub := integral_sub (hAAint.add hBBint) hD
    have hAdd := integral_add hAAint hBBint
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply] at hMix hSub hAdd
    change _ = ∫ k, (a k*a k*ampDensity f k + b₀ k*b₀ k*ampDensity f k - ampDensity f k)/2 +
      a k*(m k*b₀ k)*ampDensity f k
    rw [hMix, integral_div, hSub, hAdd]
  have hCostBound : C.re ≤ t*additiveCentreMean w f + 7*t*(t*W)*additiveCentreMean w f := by
    rw [hCostEq]
    have hMono : (∫ k, cost k) ≤ ∫ k, (1 + 7*(t*W)) * (u k*ampDensity f k) := by
      refine integral_mono (((hAAint.add hBBint).sub hD).div_const 2 |>.add hABint)
        (hUInt.const_mul _) fun k => ?_
      have hPoint := (tilt_coefficients (hu k) (hu₁ k)).2.2.2.2
      change ((a k)^2 + (b₀ k)^2 - 1)/2 + a k*m k*b₀ k ≤ u k + 7*(u k)^2 at hPoint
      have hSquare : (u k)^2 ≤ (t*W) * u k := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (huW k) (hu k)
      have hDen : 0 ≤ ampDensity f k := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hStep := mul_le_mul_of_nonneg_right
        (hPoint.trans (show u k + 7*(u k)^2 ≤ (1 + 7*(t*W)) * u k by linarith)) hDen
      convert hStep using 1 <;> dsimp [cost] <;> ring
    refine hMono.trans_eq ?_
    rw [integral_const_mul, show (∫ k, u k*ampDensity f k) = t*additiveCentreMean w f by
      rw [additiveCentreMean, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun k => by dsimp [u]; ring)]
    ring
  have hPrice := displaced_additive_window_le F b j hw hw₀ ht hL hK hf hAlpha hBeta hA hB hv
  refine hPrice.trans ?_
  have hG := (norm_nonneg _).trans (number_graph_split F hK hv).1
  refine mul_le_mul_of_nonneg_right (add_le_add le_rfl (Real.exp_le_exp.mpr ?_)) hG
  change C.re - t*b.edge j + 1*K ≤ _
  linarith

def activeWeight (c : Constants) (s : Schedule) (j : ℕ) (k : Space3) : ℝ :=
  scaledEdge (s.band j) (r j) (frequency c k)

def activeWeightBound (s : Schedule) (j : ℕ) : ℝ := (s.band j)^2/(r j)^2

/-- Apply the bound to the exact energy window of the fitted stage. -/
theorem displaced_active_energy_window_le {c : Constants} {x : Realized c} {s : Schedule}
    {J : ℝ} {b : Guard.Cut x s J} (h : Canonical.BH.Windows b) (j : ℕ) {t K G : ℝ}
    (ht : 0 ≤ t) (hSmall : t*activeWeightBound s j ≤ 1/8) (hK : 0 ≤ K)
    {f : Amp} (hf : Amplitude f) {p : ℕ} {v : x.H.E} (hv : x.F.number.graphBound p v G) :
    let E := h.energy.window (h.activeEnergy j) j 1
    ‖E (x.F.D f v) - x.F.D f v‖ ≤
      ((1+K)^(-(p : ℝ)) + Real.exp (-(t*(h.energy.edge j - additiveCentreMean (activeWeight c s j) f)) +
        7*t*(t*activeWeightBound s j)*additiveCentreMean (activeWeight c s j) f + K)) * G := by
  have hw : Measurable (activeWeight c s j) :=
    (Fields.measurable_scaledEdge (s.band j) (r j)).comp (by unfold frequency; fun_prop)
  have hr : 0 < r j := by unfold r; positivity
  have hFrequency (k : Space3) : 0 ≤ frequency c k := by
    unfold frequency Constants.length
    positivity
  have hBounds (k : Space3) := Fields.scaledEdge_bounds (s.band j) hr (hFrequency k)
  have hPrice := displaced_additive_window_quantitative x.F h.energy j hw
    (fun k => (hBounds k).1) (fun k => (hBounds k).2.2) ht hSmall hK hf hv
  have hTransfer := transportBounded (active_energy_transport h j)
    (Fields.plateauWindow_borel h.energy j 1) (x.F.D f v)
  change h.energy.window (additiveSpectrum x.F (activeWeight c s j) hw) j 1 (x.F.D f v) =
    h.energy.window (h.activeEnergy j) j 1 (x.F.D f v) at hTransfer
  change ‖h.energy.window (h.activeEnergy j) j 1 (x.F.D f v) - x.F.D f v‖ ≤ _
  rwa [← hTransfer]

end QG.Scalar.Geometry.PhysicalEnergyWindow
