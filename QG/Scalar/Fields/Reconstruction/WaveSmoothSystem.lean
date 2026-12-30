import QG.Scalar.Fields.Reconstruction.WaveFirstJet

/-! Bounded spatial coefficient derivatives for a symmetric first-order
system. The same class of coefficients governs every differentiated jet. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace QG.Scalar.Fields

open ScalarModel

/-- Full spatial derivative data for a scalar multiplier. Derivative words
are in differentiation order, with the outermost derivative first. -/
structure WaveSmoothMultiplier where
  point : List Axis → ℝ → Space3 → ℝ
  lp : List Axis → ℝ → WaveCoefficient
  repr : ∀ w t, ⇑(lp w t) =ᵐ[volume] fun x => (point w t x : ℂ)
  smooth : ∀ w t, ContDiff ℝ 1 (point w t)
  spatialDerivative : ∀ w t j x, partialD (point w t) j x = point (j :: w) t x
  time : ∀ w, Continuous (lp w)
  bound : ∀ w, ∃ C : ℝ≥0, (∀ t, ‖lp w t‖ ≤ C) ∧ ∀ t x, ‖point w t x‖ ≤ C

namespace WaveSmoothMultiplier

def zero : WaveSmoothMultiplier where
  point := 0
  lp := 0
  repr := fun _ _ => by
    change (⇑(0 : WaveCoefficient)) =ᵐ[volume] (0 : Space3 → ℂ)
    exact Lp.coeFn_zero ℂ ∞ volume
  smooth := fun _ _ => contDiff_const
  spatialDerivative := fun _ _ _ _ => by simp [partialD]
  time := fun _ => continuous_const
  bound := fun _ => ⟨0, by simp, by simp⟩

def add (u v : WaveSmoothMultiplier) : WaveSmoothMultiplier where
  point := u.point + v.point
  lp := u.lp + v.lp
  repr := fun w t => by
    filter_upwards [Lp.coeFn_add (u.lp w t) (v.lp w t), u.repr w t, v.repr w t] with x hx hu hv
    simpa only [Pi.add_apply, Complex.ofReal_add, hu, hv] using hx
  smooth := fun w t => (u.smooth w t).add (v.smooth w t)
  spatialDerivative := fun w t j x => by
    change partialD (u.point w t + v.point w t) j x = u.point (j :: w) t x + v.point (j :: w) t x
    unfold partialD
    rw [fderiv_add ((u.smooth w t).differentiable (by simp) x)
      ((v.smooth w t).differentiable (by simp) x), add_apply]
    exact congrArg₂ (· + ·) (u.spatialDerivative w t j x) (v.spatialDerivative w t j x)
  time := fun w => (u.time w).add (v.time w)
  bound := fun w => by
    obtain ⟨C, hC, hC'⟩ := u.bound w
    obtain ⟨D, hD, hD'⟩ := v.bound w
    exact ⟨C + D, fun t => (norm_add_le _ _).trans (add_le_add (hC t) (hD t)),
      fun t x => (norm_add_le _ _).trans (add_le_add (hC' t x) (hD' t x))⟩

/-- Differentiation shifts the inner end of the derivative word. -/
def derivative (u : WaveSmoothMultiplier) (j : Axis) : WaveSmoothMultiplier where
  point := fun w => u.point (w ++ [j])
  lp := fun w => u.lp (w ++ [j])
  repr := fun w => u.repr (w ++ [j])
  smooth := fun w => u.smooth (w ++ [j])
  spatialDerivative := fun w => u.spatialDerivative (w ++ [j])
  time := fun w => u.time (w ++ [j])
  bound := fun w => u.bound (w ++ [j])

theorem lp_derivative_repr (u : WaveSmoothMultiplier) (w : List Axis) (t : ℝ) (j : Axis) :
    ⇑(u.lp (j :: w) t) =ᵐ[volume] fun x =>
      fderiv ℝ (fun y => (u.point w t y : ℂ)) x (axis j) := by
  refine (u.repr (j :: w) t).mono fun x hx => ?_
  rw [hx]
  change (u.point (j :: w) t x : ℂ) =
    fderiv ℝ (fun y => (u.point w t y : ℂ)) x (axis j)
  rw [← u.spatialDerivative w t j x]
  change (partialD (u.point w t) j x : ℂ) =
    fderiv ℝ (Complex.ofRealCLM ∘ u.point w t) x (axis j)
  have hd := Complex.ofRealCLM.hasFDerivAt.comp x
    ((u.smooth w t).differentiable_one x).hasFDerivAt
  rw [hd.fderiv]
  rfl

end WaveSmoothMultiplier

/-- Time-continuous forcing and initial data in every spatial derivative
norm. Compatibility uses Lebesgue L² and the same Fourier projection. -/
structure WaveSmoothData (ι : Type*) [Fintype ι] where
  initial : List Axis → ι → WaveFourierL2
  forcing : List Axis → ℝ → ι → WaveFourierL2
  initial_derivative : ∀ n w j, waveProjectDerivative n j (initial w) =
    waveProject n (initial (j :: w))
  forcing_derivative : ∀ n w j t, waveProjectDerivative n j (forcing w t) =
    waveProject n (forcing (j :: w) t)
  forcing_continuous : ∀ w, Continuous (forcing w)
  forcing_bound : ∀ w, ∃ C : ℝ≥0, ∀ t, ‖forcing w t‖ ≤ C

namespace WaveSmoothData

def firstJet {ι : Type*} [Fintype ι] (s : WaveSmoothData ι) :
    WaveSmoothData (WaveJetIndex ι) where
  initial := fun w i => i.1.elim (s.initial w i.2) (fun j => s.initial (w ++ [j]) i.2)
  forcing := fun w t i => i.1.elim (s.forcing w t i.2) (fun j => s.forcing (w ++ [j]) t i.2)
  initial_derivative := fun n w j => by
    funext ⟨o,i⟩
    cases o with
    | none => exact congrFun (s.initial_derivative n w j) i
    | some k => exact congrFun (s.initial_derivative n (w ++ [k]) j) i
  forcing_derivative := fun n w j t => by
    funext ⟨o,i⟩
    cases o with
    | none => exact congrFun (s.forcing_derivative n w j t) i
    | some k => exact congrFun (s.forcing_derivative n (w ++ [k]) j t) i
  forcing_continuous := fun w => continuous_pi fun ⟨o,i⟩ => by
    cases o with
    | none => exact (continuous_apply i).comp (s.forcing_continuous w)
    | some k => exact (continuous_apply i).comp (s.forcing_continuous (w ++ [k]))
  forcing_bound := fun w => by
    choose C hC using s.forcing_bound
    let B := C w + ∑ j : Axis, C (w ++ [j])
    refine ⟨B, fun t => (pi_norm_le_iff_of_nonneg B.coe_nonneg).mpr ?_⟩
    rintro ⟨o,i⟩
    cases o with
    | none =>
      have hb : C w ≤ B := le_self_add
      exact (norm_le_pi_norm (s.forcing w t) i).trans ((hC w t).trans (by exact_mod_cast hb))
    | some j =>
      have hb : C (w ++ [j]) ≤ B := (Finset.single_le_sum (f := fun k : Axis => C (w ++ [k])) (fun _ _ => zero_le)
        (Finset.mem_univ j) : C (w ++ [j]) ≤ ∑ k : Axis, C (w ++ [k])).trans le_add_self
      exact (norm_le_pi_norm (s.forcing (w ++ [j]) t) i).trans
        ((hC (w ++ [j]) t).trans (by exact_mod_cast hb))

end WaveSmoothData

/-- Real coefficient families of a symmetric principal wave system. -/
structure WaveSmoothSystem (ι : Type*) where
  principal : Axis → ι → ι → WaveSmoothMultiplier
  lower : ι → ι → WaveSmoothMultiplier
  symmetric : ∀ t k x, (Matrix.of fun i j => (principal k i j).point [] t x).IsSymm

namespace WaveSmoothSystem

def firstJet {ι : Type*} (s : WaveSmoothSystem ι) : WaveSmoothSystem (WaveJetIndex ι) where
  principal := fun k i l =>
    if i.1 = l.1 then s.principal k i.2 l.2 else WaveSmoothMultiplier.zero
  lower := fun i l =>
    (if i.1 = l.1 then s.lower i.2 l.2 else WaveSmoothMultiplier.zero).add (match i.1, l.1 with
      | none, _ => WaveSmoothMultiplier.zero
      | some j, none => (s.lower i.2 l.2).derivative j
      | some j, some k => (s.principal k i.2 l.2).derivative j)
  symmetric := fun t k x => by
    convert waveJetPrincipal_isSymm
      (fun k => Matrix.of fun i j => (s.principal k i j).point [] t x)
      (s.symmetric t · x) k using 2
    ext i j
    by_cases h : i.1 = j.1 <;> simp [waveJetPrincipal, WaveSmoothMultiplier.zero, h]

def A {ι : Type*} (s : WaveSmoothSystem ι) (w : List Axis)
    (t : ℝ) (k : Axis) (i j : ι) : WaveCoefficient := (s.principal k i j).lp w t

def B {ι : Type*} (s : WaveSmoothSystem ι) (w : List Axis)
    (t : ℝ) (i j : ι) : WaveCoefficient := (s.lower i j).lp w t

theorem firstJet_A {ι : Type*} (s : WaveSmoothSystem ι) (t : ℝ) :
    s.firstJet.A [] t = waveJetPrincipal (s.A [] t) := by
  funext k i j
  by_cases h : i.1 = j.1 <;> simp [firstJet, A, waveJetPrincipal, WaveSmoothMultiplier.zero, h]

theorem firstJet_B {ι : Type*} (s : WaveSmoothSystem ι) (t : ℝ) :
    s.firstJet.B [] t = waveJetLower (fun j => s.A [j] t) (s.B [] t) (fun j => s.B [j] t) := by
  funext ⟨i,a⟩ ⟨j,b⟩
  cases i <;> cases j <;>
    simp [B, A, firstJet, waveJetLower, WaveSmoothMultiplier.add, WaveSmoothMultiplier.derivative,
      WaveSmoothMultiplier.zero, apply_ite]
  split <;> simp_all

set_option maxHeartbeats 1000000 in
/-- Bounds over all entries of one derivative word, independent of all cutoffs. -/
theorem bounds {ι : Type*} [Fintype ι] (s : WaveSmoothSystem ι) (w : List Axis) :
    ∃ C : ℝ≥0, (∀ t k i j, ‖s.A w t k i j‖ ≤ C) ∧ (∀ t i j, ‖s.B w t i j‖ ≤ C) ∧
      (∀ t k i j x, ‖(s.principal k i j).point w t x‖ ≤ C) := by
  choose A hA using fun (k : Axis) (i j : ι) => (s.principal k i j).bound w
  choose B hB using fun (i j : ι) => (s.lower i j).bound w
  let C := (∑ k, ∑ i, ∑ j, A k i j) + ∑ i, ∑ j, B i j
  have ha (k : Axis) (i j : ι) : A k i j ≤ C := by
    calc
      _ ≤ ∑ l : ι, A k i l := Finset.single_le_sum (f := A k i)
        (fun _ _ => zero_le) (Finset.mem_univ j)
      _ ≤ ∑ p : ι, ∑ l : ι, A k p l := Finset.single_le_sum
        (f := fun p : ι => ∑ l : ι, A k p l) (fun _ _ => zero_le) (Finset.mem_univ i)
      _ ≤ ∑ q : Axis, ∑ p : ι, ∑ l : ι, A q p l := Finset.single_le_sum
        (f := fun q : Axis => ∑ p : ι, ∑ l : ι, A q p l) (fun _ _ => zero_le) (Finset.mem_univ k)
      _ ≤ C := le_self_add
  have hb (i j : ι) : B i j ≤ C := by
    calc
      _ ≤ ∑ l : ι, B i l := Finset.single_le_sum (f := B i)
        (fun _ _ => zero_le) (Finset.mem_univ j)
      _ ≤ ∑ p : ι, ∑ l : ι, B p l := Finset.single_le_sum
        (f := fun p : ι => ∑ l : ι, B p l) (fun _ _ => zero_le) (Finset.mem_univ i)
      _ ≤ C := le_add_self
  exact ⟨C, fun t k i j => (hA k i j).1 t |>.trans (by exact_mod_cast ha k i j),
    fun t i j => (hB i j).1 t |>.trans (by exact_mod_cast hb i j),
    fun t k i j x => (hA k i j).2 t x |>.trans (by exact_mod_cast ha k i j)⟩

/-- The same cut paths solve the extended symmetric jet equations. -/
theorem firstJet_evolution {ι : Type*} [Fintype ι] (s : WaveSmoothSystem ι)
    (data : WaveSmoothData ι) (n : ℕ) (U : ℝ → ι → WaveFourierL2) {a b : ℝ}
    (ha : U a = waveProject n (data.initial []))
    (hU : ∀ t ∈ Icc a b, waveProject n (U t) = U t ∧
      HasDerivAt U (waveProject n (waveCutCore n (s.A [] t) (s.B [] t) (U t) + data.forcing [] t)) t) :
    waveFirstJet n (U a) = waveProject n (data.firstJet.initial []) ∧
      ∀ t ∈ Icc a b, waveProject n (waveFirstJet n (U t)) = waveFirstJet n (U t) ∧
        HasDerivAt (fun τ => waveFirstJet n (U τ))
          (waveProject n (waveCutCore n (s.firstJet.A [] t) (s.firstJet.B [] t) (waveFirstJet n (U t)) +
            data.firstJet.forcing [] t)) t := by
  constructor
  · rw [ha]
    funext ⟨o,i⟩
    cases o with
    | none => rfl
    | some j =>
      change waveProjectDerivative n j (waveProject n (data.initial [])) i =
        waveProject n (data.initial [j]) i
      rw [waveProjectDerivative_project, data.initial_derivative]
  · intro t ht
    refine ⟨waveFirstJet_inRange n _ (hU t ht).1, ?_⟩
    rw [firstJet_A, firstJet_B]
    exact waveFirstJet_hasDerivAt n _ _ _ _
      (fun k i j x => (s.principal k i j).point [] t x)
      (fun i j x => (s.lower i j).point [] t x)
      (fun k i j => Complex.ofRealCLM.differentiable.comp ((s.principal k i j).smooth [] t).differentiable_one)
      (fun i j => Complex.ofRealCLM.differentiable.comp ((s.lower i j).smooth [] t).differentiable_one)
      (fun k i j => (s.principal k i j).repr [] t)
      (fun i j => (s.lower i j).repr [] t)
      (fun j k i l => (s.principal k i l).lp_derivative_repr [] t j)
      (fun j i l => (s.lower i l).lp_derivative_repr [] t j)
      U (data.forcing [] t) (fun j => data.forcing [j] t) t
      (fun j => data.forcing_derivative n [] j t) (hU t ht).2

end WaveSmoothSystem
end QG.Scalar.Fields
