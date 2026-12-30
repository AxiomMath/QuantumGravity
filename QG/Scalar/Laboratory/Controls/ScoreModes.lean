import QG.Canonical.CarrierLabels
import QG.Geometry.Constraints.Gauge
import QG.Scalar.Fields.Returns.Laws.ClosingPulse
import QG.ScalarModel.LabEnclosures
import Mathlib.Analysis.Distribution.TemperateGrowth

/-! Finite angular scores on the physical carrier and restart marks. -/

noncomputable section

open Set
open scoped ContDiff ENNReal SchwartzMap

namespace QG.Scalar.Laboratory
open ScalarModel Canonical
open Boson.Labels (sliceComponent)

private def phaseCoordinate (Q : ℝ) (l : ℤ) : Four →L[ℝ] ℝ :=
  (l : ℝ) • (ContinuousLinearMap.fst ℝ ℝ Space3 -
    Q • (EuclideanSpace.proj 2 : Space3 →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Space3))

private theorem phaseCoordinate_apply (Q : ℝ) (l : ℤ) (p : Four) :
    phaseCoordinate Q l p = l * (p.1 - Q * p.2 2) := rfl

private theorem rapid_of_bounded_phase (L : Four →L[ℝ] ℝ) (F : ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) (hBound : ∀ n x, ‖iteratedFDeriv ℝ n F x‖ ≤ 1) (u : Test) :
    Rapid (fun t x => F (L (t,x)) * u x) := by
  intro k n
  let P := ContinuousLinearMap.snd ℝ ℝ Space3
  let h₁ : Four → ℝ := F ∘ L
  let h₂ : Four → ℝ := u ∘ P
  have hs₁ : ContDiff ℝ ∞ h₁ := hF.comp L.contDiff
  have hs₂ : ContDiff ℝ ∞ h₂ := (u.smooth ⊤).comp P.contDiff
  refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖L‖ ^ i *
    (SchwartzMap.seminorm ℝ k (n-i) u * ‖P‖ ^ (n-i)), ?_⟩
  intro t x
  let y : Four := (t,x)
  have hd₁ (i : ℕ) : ‖iteratedFDeriv ℝ i h₁ y‖ ≤ ‖L‖ ^ i := by
    rw [show h₁ = F ∘ L from rfl, L.iteratedFDeriv_comp_right hF y (by simp)]
    have h := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ i F (L y)) (fun _ => L)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    exact h.trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (hBound i (L y)) (pow_nonneg (norm_nonneg L) i))
  have hd₂ (i : ℕ) : ‖x‖ ^ k * ‖iteratedFDeriv ℝ i h₂ y‖ ≤
      SchwartzMap.seminorm ℝ k i u * ‖P‖ ^ i := by
    rw [show h₂ = u ∘ P from rfl, P.iteratedFDeriv_comp_right (u.smooth ⊤) y (by simp)]
    have h := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ i (u : Space3 → ℝ) (P y)) (fun _ => P)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    apply (mul_le_mul_of_nonneg_left h (by positivity)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (u.le_seminorm ℝ k i x) (by positivity)
  change ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun y => h₁ y * h₂ y) y‖ ≤ _
  apply (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_mul_le hs₁ hs₂ y (by simp)) (by positivity)).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [show ‖x‖ ^ k * ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i h₁ y‖ * ‖iteratedFDeriv ℝ (n - i) h₂ y‖) =
     (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i h₁ y‖ * (‖x‖ ^ k * ‖iteratedFDeriv ℝ (n - i) h₂ y‖) by ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hd₁ i) (by positivity)) (hd₂ (n-i))
    (by positivity) (by positivity)

private theorem rapid_add {f g : Periodic} (hf : Rapid f) (hg : Rapid g)
    (sf : ContDiff ℝ ∞ (Function.uncurry f)) (sg : ContDiff ℝ ∞ (Function.uncurry g)) :
    Rapid (fun t x => f t x + g t x) := by
  intro k n
  obtain ⟨C, hC⟩ := hf k n
  obtain ⟨D, hD⟩ := hg k n
  refine ⟨C+D, fun t x => ?_⟩
  change ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (Function.uncurry f + Function.uncurry g) (t,x)‖ ≤ _
  rw [iteratedFDeriv_add_apply ((sf.of_le (by simp)).contDiffAt) ((sg.of_le (by simp)).contDiffAt)]
  exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans (by
    rw [mul_add]; exact add_le_add (hC t x) (hD t x))

private theorem boundedPhase_smoothPeriodic (Q : ℝ) (l : ℤ) (F : ℝ → ℝ)
    (hF : F.HasTemperateGrowth) (hp : ∀ t, F (t + l * (2 * Real.pi)) = F t) (u : Test) :
    SmoothPeriodic (fun t x => F (phaseCoordinate Q l (t,x)) * u x) := by
  refine ⟨fun t => funext fun x => ?_, fun n => ?_, fun t => ?_⟩
  · change F (phaseCoordinate Q l (t + 2 * Real.pi,x)) * u x = F (phaseCoordinate Q l (t,x)) * u x
    simp only [phaseCoordinate_apply]
    rw [
      show (l : ℝ) * (t + 2 * Real.pi - Q*x 2) = l * (t-Q*x 2) + l*(2*Real.pi) by ring, hp]
  · exact ((hF.1.of_le (by simp)).comp (phaseCoordinate Q l).contDiff).mul
      ((u.smooth n).comp (ContinuousLinearMap.snd ℝ ℝ Space3).contDiff)
  · let g : Space3 → ℝ := fun x => F (phaseCoordinate Q l (t,x))
    have hX : (fun x : Space3 => x 2).HasTemperateGrowth :=
      (EuclideanSpace.proj 2 : Space3 →L[ℝ] ℝ).hasTemperateGrowth
    have hg : g.HasTemperateGrowth := hF.comp (show
      (fun x : Space3 => (l : ℝ) * (t-Q*x 2)).HasTemperateGrowth by fun_prop)
    exact ⟨SchwartzMap.smulLeftCLM ℝ g u, funext fun x => SchwartzMap.smulLeftCLM_apply_apply hg u x⟩

/-- A finite score uses the real and imaginary spatial quadratures of
each demodulated slot. The fixed phase slope is used before all cuts. -/
def scoreProfile {ι : Type*} [Fintype ι] (Q : ℝ) (tone : ι → ℤ)
    (u v : ι → Test) : Periodic := fun t x => ∑ i,
  (Real.cos (phaseCoordinate Q (tone i) (t,x)) * u i x +
    Real.sin (phaseCoordinate Q (tone i) (t,x)) * v i x)

theorem scoreProfile_apply {ι : Type*} [Fintype ι] (Q : ℝ) (tone : ι → ℤ)
    (u v : ι → Test) (t : ℝ) (x : Space3) :
    scoreProfile Q tone u v t x = ∑ i,
      (Real.cos ((tone i : ℝ) * (t - Q * x 2)) * u i x +
        Real.sin ((tone i : ℝ) * (t - Q * x 2)) * v i x) := rfl

/-- Finite score quadratures have the canonical joint rapid estimates,
with constants uniform in the whole angular period and in space. -/
theorem scoreProfile_regular {ι : Type*} [Fintype ι] (Q : ℝ) (tone : ι → ℤ)
    (u v : ι → Test) :
    SmoothPeriodic (scoreProfile Q tone u v) ∧ Rapid (scoreProfile Q tone u v) := by
  let F (i : ι) (t : ℝ) (x : Space3) := Real.cos (phaseCoordinate Q (tone i) (t,x)) * u i x
  let G (i : ι) (t : ℝ) (x : Space3) := Real.sin (phaseCoordinate Q (tone i) (t,x)) * v i x
  have hf (i) := boundedPhase_smoothPeriodic Q (tone i) Real.cos Real.hasTemperateGrowth_cos
    (fun t => Real.cos_add_int_mul_two_pi t (tone i)) (u i)
  have hg (i) := boundedPhase_smoothPeriodic Q (tone i) Real.sin Real.hasTemperateGrowth_sin
    (fun t => Real.sin_add_int_mul_two_pi t (tone i)) (v i)
  have hc (i) : ContDiff ℝ ∞ (Function.uncurry (F i)) := contDiff_infty.mpr (hf i).2.1
  have hs (i) : ContDiff ℝ ∞ (Function.uncurry (G i)) := contDiff_infty.mpr (hg i).2.1
  have hfR (i) : Rapid (F i) := rapid_of_bounded_phase _ _ Real.contDiff_cos (by
    intro n x
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] using
      Real.abs_iteratedDeriv_cos_le_one n x) (u i)
  have hgR (i) : Rapid (G i) := rapid_of_bounded_phase _ _ Real.contDiff_sin (by
    intro n x
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] using
      Real.abs_iteratedDeriv_sin_le_one n x) (v i)
  let C (i : ι) : Periodic := F i + G i
  classical
  have finite (s : Finset ι) :
      SmoothPeriodic (fun t x => ∑ i ∈ s, C i t x) ∧ Rapid (fun t x => ∑ i ∈ s, C i t x) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨⟨fun _ => rfl, fun _ => contDiff_const, fun _ => ⟨0, rfl⟩⟩,
        fun k n => ⟨0, fun t x => by
          change ‖x‖^k * ‖iteratedFDeriv ℝ n (0 : Four → ℝ) (t,x)‖ ≤ 0
          simp⟩⟩
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      have hct : ContDiff ℝ ∞ (Function.uncurry (fun t x => ∑ j ∈ s, C j t x)) :=
        contDiff_infty.mpr ih.1.2.1
      have hC : ContDiff ℝ ∞ (Function.uncurry (C i)) := (hc i).add (hs i)
      refine ⟨⟨?_, fun n => (hC.add hct).of_le (by simp), ?_⟩,
        rapid_add (rapid_add (hfR i) (hgR i) (hc i) (hs i)) ih.2 hC hct⟩
      · intro t
        funext x
        have hf' : F i (t + 2 * Real.pi) x = F i t x := congrFun ((hf i).1 t) x
        have hg' : G i (t + 2 * Real.pi) x = G i t x := congrFun ((hg i).1 t) x
        have hp' : (∑ j ∈ s, C j (t + 2 * Real.pi) x) = ∑ j ∈ s, C j t x :=
          congrFun (ih.1.1 t) x
        change (F i (t + 2 * Real.pi) x + G i (t + 2 * Real.pi) x) + _ = _
        rw [hf', hg', hp']
        rfl
      · intro t
        obtain ⟨a, ha⟩ := (hf i).2.2 t
        obtain ⟨b, hb⟩ := (hg i).2.2 t
        obtain ⟨d, hd⟩ := ih.1.2.2 t
        refine ⟨a+b+d, funext fun x => ?_⟩
        have ha' : a x = F i t x := congrFun ha x
        have hb' : b x = G i t x := congrFun hb x
        have hd' : d x = ∑ j ∈ s, C j t x := congrFun hd x
        rw [add_apply, add_apply, ha', hb', hd']
        rfl
  exact finite Finset.univ

/-- The carrier trace exactly removes the artificial spatial phase
from each printed quadrature. -/
theorem scoreProfile_alongCarrier {ι : Type*} [Fintype ι] (Q : ℝ) (tone : ι → ℤ)
    (u v : ι → Test) (t : ℝ) (x : Space3) :
    alongCarrier Q t (scoreProfile Q tone u v) x = ∑ i,
      (Real.cos (tone i * t) * u i x + Real.sin (tone i * t) * v i x) := by
  unfold alongCarrier scoreProfile
  apply Finset.sum_congr rfl
  intro i _
  rw [phaseCoordinate_apply, add_sub_cancel_right]

private def scoreSlice {ι : Type*} [Fintype ι] (tone : ι → ℤ)
    (u v : ι → Slice) (t : ℝ) : Slice := ∑ i,
  (Real.cos (tone i * t) • u i + Real.sin (tone i * t) • v i)

/-- If both quadratures are physical slices, the finite profile has
exact modulated divergence, trace and symmetry. -/
theorem scoreProfile_dtt {ι : Type*} [Fintype ι] (Q : ℝ) (tone : ι → ℤ)
    (u v : ι → Slice) : DTT Q (fun a => scoreProfile Q tone
      (fun i => sliceComponent a (u i)) (fun i => sliceComponent a (v i))) := by
  let F (a : Component) := scoreProfile Q tone
    (fun i => sliceComponent a (u i)) (fun i => sliceComponent a (v i))
  have hphys (a : Component) (t : ℝ) : alongCarrier Q t (F a) =
      (sliceComponent a (scoreSlice tone u v t) : Function3) := by
    funext x
    rw [show F a = scoreProfile Q tone _ _ from rfl, scoreProfile_alongCarrier]
    simp only [scoreSlice, map_sum, map_add, map_smul, sum_apply, add_apply, smul_apply, smul_eq_mul]
  have hAt (i j : Axis) (t : ℝ) (x : Space3) :
      F (tt i j) t x = (scoreSlice tone u v (t-Q*x 2)).1.val i j x := by
    have h := congrFun (hphys (tt i j) (t-Q*x 2)) x
    change F (tt i j) (t-Q*x 2+Q*x 2) x = _ at h
    rwa [sub_add_cancel] at h
  change DTT Q F
  refine ⟨fun i j => ?_, ?_, fun j => ?_⟩
  · funext t x
    rw [hAt, hAt, (Geometry.tt_spec (scoreSlice tone u v (t-Q*x 2)).1).1 i j]
  · funext t x
    change (∑ i, F (tt i i)) t x = 0
    simp only [Finset.sum_apply, hAt]
    exact (Geometry.tt_spec (scoreSlice tone u v (t-Q*x 2)).1).2.1 x
  · funext t x
    change (∑ i, modulationD Q (F (tt i j)) i) t x = 0
    simp only [Finset.sum_apply]
    have hAtD (i : Axis) : modulationD Q (F (tt i j)) i t x =
        partialD ((scoreSlice tone u v (t-Q*x 2)).1.val i j) i x := by
      have hreg : SmoothPeriodic (F (tt i j)) := (scoreProfile_regular Q tone _ _).1
      have h := congrFun (Canonical.Rapid.spatial hreg Q (t-Q*x 2) i) x
      rw [hphys] at h
      change partialD ((scoreSlice tone u v (t-Q*x 2)).1.val i j) i x =
        modulationD Q (F (tt i j)) i (t-Q*x 2+Q*x 2) x at h
      simpa only [sub_add_cancel] using h.symm
    simp only [hAtD]
    exact (Geometry.tt_spec (scoreSlice tone u v (t-Q*x 2)).1).2.2 j x

/-- Configuration and momentum use the same finite addresses and phase
slope. Every spatial quadrature is a single ordinary label. -/
def scoreData {ι : Type*} [Fintype ι] (Q : ℝ) (tone : ι → ℤ) (u v : ι → Label) : CarrierData where
  q a := scoreProfile Q tone (fun i => sliceComponent a (u i).1) (fun i => sliceComponent a (v i).1)
  p a := scoreProfile Q tone (fun i => sliceComponent a (u i).2) (fun i => sliceComponent a (v i).2)
  regular _a := ⟨(scoreProfile_regular Q tone _ _).1, (scoreProfile_regular Q tone _ _).1⟩

theorem scoreData_decay {ι : Type*} [Fintype ι] (Q : ℝ) (tone : ι → ℤ) (u v : ι → Label) :
    CarrierDecay (scoreData Q tone u v) :=
  fun _ => ⟨(scoreProfile_regular Q tone _ _).2, (scoreProfile_regular Q tone _ _).2⟩

/-- The common finite score realizes the original carrier input once
its two Fourier prices are proved at the chosen physical aperture. -/
theorem scoreData_carrierInput {ι : Type*} [Fintype ι] {S Q B : ℝ} (tone : ι → ℤ)
    (u v : ι → Label) (hS : S ≤ Q) (hQ : Q ≤ S * Real.log S ^ (1/20 : ℝ))
    (hPrice : ∀ i, let U := scoreData Q tone u v
      aNorm 45 (U.q i) + aNorm 45 (U.p i) Q true + aNorm 45 (U.p i) 0 false true ≤
        ENNReal.ofReal (B*weakScale S^2) ∧
      aNorm 45 (U.p i) + ∑ j, aNorm 45 (modulationD Q (U.q i) j) ≤
        ENNReal.ofReal (B*weakScale S)) :
    CarrierInput S Q B (scoreData Q tone u v) :=
  ⟨⟨hS, hQ, scoreProfile_dtt Q tone (fun i => (u i).1) (fun i => (v i).1),
    scoreProfile_dtt Q tone (fun i => (u i).2) (fun i => (v i).2), hPrice⟩,
    scoreData_decay Q tone u v⟩

/-- The restart retains the zero angular mode and the original
low-mode Fourier budget. -/
theorem scoreData_restartInput {ι : Type*} [Fintype ι] {S δ : ℝ}
    (u v : ι → Label)
    (hPrice : ∀ i, let U := scoreData 0 (fun _ => 0) u v
      aNorm 25 (U.p i) + aNorm 25 (U.q i) + ∑ j, aNorm 25 (modulationD 0 (U.q i) j) ≤
        ENNReal.ofReal (weakScale S ^ 2 * S ^ δ)) :
    RestartInput S δ (scoreData 0 (fun _ => 0) u v) := by
  refine ⟨⟨scoreProfile_dtt 0 (fun _ => 0) (fun i => (u i).1) (fun i => (v i).1),
    scoreProfile_dtt 0 (fun _ => 0) (fun i => (u i).2) (fun i => (v i).2),
    fun i t => ⟨?_, ?_⟩, hPrice⟩, scoreData_decay _ _ _ _⟩
  all_goals
    funext x
    simp [scoreData, scoreProfile, phaseCoordinate_apply]

open Boson ScalarModel.Lab

private def scoreDilation {b : ℝ} (hb : 0 < b) : Space3 ≃L[ℝ] Space3 where
  toFun x := b • x
  invFun x := b⁻¹ • x
  left_inv x := inv_smul_smul₀ hb.ne' x
  right_inv x := smul_inv_smul₀ hb.ne' x
  map_add' _ _ := smul_add _ _ _
  map_smul' _ _ := smul_comm _ _ _
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def scoreRescale {b : ℝ} (hb : 0 < b) (s : Slice) : Slice := by
  let A : Test →L[ℝ] Test := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (scoreDilation hb)
  let f : TensorTest := fun i j => A (s.1.val i j)
  have hf (i j : Axis) (x : Space3) : f i j x = s.1.val i j (b • x) := rfl
  have hs := Geometry.tt_spec s.1
  refine (⟨f, Submodule.subset_span ⟨?_, ?_, ?_⟩⟩, A s.2)
  · intro i j
    exact congrArg A (hs.1 i j)
  · intro x
    simpa only [hf] using hs.2.1 (b • x)
  · intro j x
    have hder (i : Axis) : partialD (f i j) i x =
        b * partialD (s.1.val i j) i (b • x) := by
      have he : ⇑(f i j) = fun y => s.1.val i j (b • y) := funext (hf i j)
      simp only [partialD, he, fderiv_comp_smul, smul_apply, smul_eq_mul]
    rw [show (∑ i, partialD (f i j) i x) = b * ∑ i, partialD (s.1.val i j) i (b • x) by
      simp only [hder, Finset.mul_sum], hs.2.2 j (b • x), mul_zero]

private theorem scoreRescale_apply {b : ℝ} (hb : 0 < b) (s : Slice) (a : Component) (x : Space3) :
    sliceComponent a (scoreRescale hb s) x = sliceComponent a s (b • x) := by
  rcases a with ⟨i,j⟩ | ⟨⟩ <;> rfl

def scoreRescaleLabel {b : ℝ} (hb : 0 < b) (z : Label) : Label :=
  (scoreRescale hb z.1, b • scoreRescale hb z.2)

theorem scoreRescaleLabel_apply {b : ℝ} (hb : 0 < b) (z : Label) (a : Component) (x : Space3) :
    sliceComponent a (scoreRescaleLabel hb z).1 x = sliceComponent a z.1 (b • x) ∧
    sliceComponent a (scoreRescaleLabel hb z).2 x = b * sliceComponent a z.2 (b • x) := by
  simp [scoreRescaleLabel, scoreRescale_apply, map_smul, smul_apply, smul_eq_mul]

private theorem score_screen {f : Amp} (hf : Annular f) (k : Space3) : Screen k (f k) := by
  have he {g h : Space3 → ℂ} (hg : Continuous g) (hh : Continuous h)
      (e : g =ᵐ[MeasureTheory.volume] h) : g k = h k :=
    MeasureTheory.Measure.eqOn_open_of_ae_eq (by simpa using e)
      isOpen_univ hg.continuousOn hh.continuousOn (mem_univ k)
  have hc (a : Component) : Continuous (fun k => f k a) := (hf.2.1 a 0).continuous
  refine ⟨fun i j => he (hc _) (hc _) (hf.1.2.mono fun _ h => h.1 i j),
    he (continuous_finsetSum _ (fun _ _ => hc _)) continuous_const (hf.1.2.mono fun _ h => h.2.1),
    fun j => ?_⟩
  have hcoord (i : Axis) : Continuous (fun k : Space3 => (k i : ℂ)) := by fun_prop
  exact he (continuous_finsetSum _ fun i _ => (hcoord i).mul (hc _))
    continuous_const (hf.1.2.mono fun _ h => h.2.2 j)

private theorem score_annular_smul {f : Amp} (hf : Annular f) (a : ℂ) : Annular (a • f) := by
  refine ⟨amplitude_smul a hf.1, fun i m => ?_, ?_⟩
  · simpa only [Pi.smul_apply, smul_eq_mul] using contDiff_const.mul (hf.2.1 i m)
  · obtain ⟨r, R, hr, hR, hzero⟩ := hf.2.2
    exact ⟨r, R, hr, hR, fun k hk => by simp [Pi.smul_apply, hzero k hk]⟩

private def scoreTone : Option (Fin 40) → ℤ
  | none => 0
  | some i => if i.val % 4 = 0 ∨ i.val % 4 = 3 then 100 + (i.val : ℤ) else -(100 + (i.val : ℤ))

private theorem scoreTone_cast (s : Option (Fin 40)) : (scoreTone s : ℝ) = tone s := by
  cases s with
  | none => simp [scoreTone, tone]
  | some i =>
    by_cases hi : i.val % 4 = 0 ∨ i.val % 4 = 3
    · simp [scoreTone, tone, side, hi]
    · simp [scoreTone, tone, side, hi]

private theorem amplitude_sum_score {ι : Type*} (s : Finset ι) (c : Constants) (u : ι → Label) :
    amplitude c.hbar (∑ i ∈ s, u i) = ∑ i ∈ s, amplitude c.hbar (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [amplitude_zero_label]
  | @insert i t hi ih => simp [Finset.sum_insert hi, amplitude_add_label, ih]

def apertureSlope (j : ℕ) (low : Bool) : ℝ :=
  if low then 0 else physicalS j * carrier j

def apertureTone {c : Constants} {x : Realized c} {w : Field x} {j d : ℕ}
    (Z : Aperture w j d) (low : Bool) (i : Fin d) : ℤ :=
  if low then 0 else scoreTone (Z.tag i)

/-- The integer Fourier tone uses the exact physical aperture tag frequency. -/
theorem apertureTone_high_cast {c : Constants} {x : Realized c} {w : Field x} {j d : ℕ}
    (Z : Aperture w j d) (i : Fin d) : (apertureTone Z false i : ℝ) = tone (Z.tag i) :=
  scoreTone_cast (Z.tag i)

def apertureWeight {c : Constants} {x : Realized c} {w : Field x} {j d : ℕ}
    (Z : Aperture w j d) (low : Bool) (z : Readings d) (i : Fin d) : ℂ :=
  if low ∧ (Z.tag i).isSome then 0 else z i

private theorem aperture_sum_eq {c : Constants} {x : Realized c} {w : Field x} {j d : ℕ}
    (Z : Aperture w j d) (low : Bool) (z : Readings d) (t : ℝ) (p : Space3) :
    highOrLow Z low z (t - physicalS j * carrier j * p 2) =
      ∑ i, (cis (phaseCoordinate (apertureSlope j low) (apertureTone Z low i) (t,p))) •
        (apertureWeight Z low z i • Z.f i) := by
  apply Finset.sum_congr rfl
  intro i _
  cases low with
  | false =>
    simp only [false_and, ite_false, apertureTone, Bool.false_eq_true, apertureSlope,
      apertureWeight, phaseCoordinate_apply, scoreTone_cast]
    rw [smul_smul, mul_comm]
  | true =>
    cases ht : Z.tag i with
    | none =>
      simp only [ht, apertureTone, ite_true, apertureSlope, apertureWeight, Option.isSome_none,
        Bool.false_eq_true, and_false, ite_false, phaseCoordinate_apply, Int.cast_zero, zero_mul,
        cis, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, tone, mul_one]
    | some k =>
      simp only [ht, apertureWeight, Option.isSome_some, and_self, ite_true, zero_smul, smul_zero]

private theorem cis_smul_quadratures (θ : ℝ) (f : Amp) :
    cis θ • f = Real.cos θ • f + Real.sin θ • (Complex.I • f) := by
  funext k a
  simp only [cis, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Pi.smul_apply, Pi.add_apply, Complex.real_smul, smul_eq_mul]
  ring

theorem apertureLength_pos (c : Constants) (j : ℕ) : 0 < physicalS j * c.length :=
  mul_pos (pow_pos (by norm_num) _) (Real.sqrt_pos.2 (mul_pos c.gravity c.quantum))

/-- The unscaled real labels for both quadratures of each measured aperture mode. -/
structure ApertureScoreQuadratures {c : Constants} {x : Realized c} {w : Field x} {j d : ℕ}
    (Z : Aperture w j d) (z : Readings d) (low : Bool) where
  u : Fin d → Label
  v : Fin d → Label
  amplitude_u : ∀ i, amplitude c.hbar (u i) = apertureWeight Z low z i • Z.f i
  amplitude_v : ∀ i, amplitude c.hbar (v i) = Complex.I • (apertureWeight Z low z i • Z.f i)

theorem exists_apertureScoreQuadratures {c : Constants} {x : Realized c} {w : Field x} {j d : ℕ}
    (Z : Aperture w j d) (z : Readings d) (low : Bool) :
    Nonempty (ApertureScoreQuadratures Z z low) := by
  let f (i : Fin d) : Amp := apertureWeight Z low z i • Z.f i
  have hf (i : Fin d) : Annular (f i) := score_annular_smul (Z.finite.2 i).1 _
  choose u hu using fun i => Fields.annularAmplitude_exists_label c.quantum
    (hf i) (score_screen (hf i))
  choose v hv using fun i => Fields.annularAmplitude_exists_label c.quantum
    (score_annular_smul (hf i) Complex.I) (score_screen (score_annular_smul (hf i) Complex.I))
  exact ⟨⟨u, v, hu, hv⟩⟩

def ApertureScoreQuadratures.data {c : Constants} {x : Realized c} {w : Field x} {j d : ℕ}
    {Z : Aperture w j d} {z : Readings d} {low : Bool} (A : ApertureScoreQuadratures Z z low) :
    CarrierData :=
  scoreData (apertureSlope j low) (apertureTone Z low)
    (fun i => scoreRescaleLabel (apertureLength_pos c j) (A.u i))
    (fun i => scoreRescaleLabel (apertureLength_pos c j) (A.v i))

/-- Both physical lifts on one aperture use real Schwartz labels for the measured
quadratures. The low lift retains precisely the untagged modes. -/
theorem ApertureScoreQuadratures.physical {c : Constants} {x : Realized c} {w : Field x} {j d : ℕ}
    {Z : Aperture w j d} {z : Readings d} {low : Bool} (A : ApertureScoreQuadratures Z z low) :
    liftScores Z z low A.data ∧ CarrierDecay A.data ∧
      DTT (apertureSlope j low) A.data.q ∧ DTT (apertureSlope j low) A.data.p ∧
      (low = true → ∀ a t, A.data.q a t = A.data.q a 0 ∧ A.data.p a t = A.data.p a 0) := by
  let b := physicalS j * c.length
  have hb : 0 < b := apertureLength_pos c j
  obtain ⟨u,v,hu,hv⟩ := A
  let Q := apertureSlope j low
  let l := apertureTone Z low
  let U := scoreData Q l (fun i => scoreRescaleLabel hb (u i)) (fun i => scoreRescaleLabel hb (v i))
  change liftScores Z z low U ∧ CarrierDecay U ∧ DTT Q U.q ∧ DTT Q U.p ∧
    (low = true → ∀ a t, U.q a t = U.q a 0 ∧ U.p a t = U.p a 0)
  have hQ : DTT Q U.q := scoreProfile_dtt Q l
    (fun i => (scoreRescaleLabel hb (u i)).1) (fun i => (scoreRescaleLabel hb (v i)).1)
  have hP : DTT Q U.p := scoreProfile_dtt Q l
    (fun i => (scoreRescaleLabel hb (u i)).2) (fun i => (scoreRescaleLabel hb (v i)).2)
  refine ⟨?_, scoreData_decay _ _ _ _, hQ, hP, ?_⟩
  · intro a t p
    let θ (i : Fin d) := phaseCoordinate Q (l i) (t,p)
    let W : Label := ∑ i, (Real.cos (θ i) • u i + Real.sin (θ i) • v i)
    have hW : amplitude c.hbar W = highOrLow Z low z (t - physicalS j * carrier j * p 2) := by
      rw [aperture_sum_eq, show W = _ from rfl, amplitude_sum_score]
      apply Finset.sum_congr rfl
      intro i _
      rw [amplitude_add_label, amplitude_smul_label, amplitude_smul_label, hu, hv,
        cis_smul_quadratures]
    have hread := CarrierLabels.readLabel c W a
    have hq (i : Fin d) := (scoreRescaleLabel_apply hb (u i) a p).1
    have hq' (i : Fin d) := (scoreRescaleLabel_apply hb (v i) a p).1
    have hp (i : Fin d) := (scoreRescaleLabel_apply hb (u i) a p).2
    have hp' (i : Fin d) := (scoreRescaleLabel_apply hb (v i) a p).2
    change U.q a t p = position (toEnergy c _) a (b • p) ∧
      U.p a t p = b * velocity (toEnergy c _) a (b • p)
    rw [← hW, ← energyData, hread.1, hread.2]
    have hWq : W.1 = ∑ i, (Real.cos (θ i) • (u i).1 + Real.sin (θ i) • (v i).1) := by
      change (LinearMap.fst ℝ Slice Slice) W = _
      simp [W, map_sum, map_add, map_smul]
    have hWp : W.2 = ∑ i, (Real.cos (θ i) • (u i).2 + Real.sin (θ i) • (v i).2) := by
      change (LinearMap.snd ℝ Slice Slice) W = _
      simp [W, map_sum, map_add, map_smul]
    constructor
    · simp only [U, scoreData, scoreProfile, θ, hq, hq', hWq, map_sum, map_add,
        map_smul, sum_apply, add_apply, smul_apply, smul_eq_mul]
    · simp only [U, scoreData, scoreProfile, θ, hp, hp', hWp, map_sum, map_add,
        map_smul, sum_apply, add_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
  · intro h a t
    subst low
    constructor <;> funext p <;>
      simp [U, scoreData, scoreProfile, l, apertureTone, phaseCoordinate_apply]

theorem exists_apertureScore {c : Constants} {x : Realized c} {w : Field x} {j d : ℕ}
    (Z : Aperture w j d) (z : Readings d) (low : Bool) :
    ∃ U : CarrierData, liftScores Z z low U ∧ CarrierDecay U ∧
      DTT (if low then 0 else physicalS j * carrier j) U.q ∧
      DTT (if low then 0 else physicalS j * carrier j) U.p ∧
      (low = true → ∀ a t, U.q a t = U.q a 0 ∧ U.p a t = U.p a 0) := by
  obtain ⟨A⟩ := exists_apertureScoreQuadratures Z z low
  exact ⟨A.data, A.physical⟩

end QG.Scalar.Laboratory
