import QG.Scalar.Fields.Peierls.WaitAngularFourierJets

/-! The angular Fourier transform applied to combinations of real slots. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry

/-- Apply the fixed angular transform to a real Lebesgue-square-integrable
spatial slot. -/
abbrev slotFourier (f : Function3) (hf : MemLp f 2 volume) : Space3 → ℂ :=
  ⇑(angularFourierL2 (hf.toLp f))

theorem slotFourier_congr {f g : Function3} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (h : f = g) : slotFourier f hf = slotFourier g hg := by
  subst g
  rfl

theorem slotFourier_zero (h : MemLp (0 : Function3) 2 volume) :
    slotFourier 0 h =ᵐ[volume] 0 := by
  have h₀ : h.toLp 0 = 0 := by
    apply Lp.ext
    exact h.coeFn_toLp.trans (Lp.coeFn_zero ℝ 2 volume).symm
  unfold slotFourier
  rw [show angularFourierL2 (h.toLp 0) = 0 from h₀ ▸ map_zero _]
  exact Lp.coeFn_zero ℂ 2 volume

theorem slotFourier_sum {ι : Type*} (s : Finset ι) {f : ι → Function3}
    (hf : ∀ i, MemLp (f i) 2 volume) {g : Function3} (hg : MemLp g 2 volume)
    (h : g = ∑ i ∈ s, f i) :
    slotFourier g hg =ᵐ[volume] fun k => ∑ i ∈ s, slotFourier (f i) (hf i) k := by
  classical
  have he : hg.toLp g = ∑ i ∈ s, (hf i).toLp (f i) := by
    apply Lp.ext
    filter_upwards [hg.coeFn_toLp, Lp.coeFn_fun_finsetSum s (fun i => (hf i).toLp (f i)),
      (Filter.eventually_all_finset s).mpr fun i _ => (hf i).coeFn_toLp] with x h₁ h₂ h₃
    rw [h₁,h₂,congrFun h x,Finset.sum_apply]
    exact Finset.sum_congr rfl fun i hi => (h₃ i hi).symm
  unfold slotFourier
  rw [show angularFourierL2 (hg.toLp g) =
      ∑ i ∈ s, angularFourierL2 ((hf i).toLp (f i)) by rw [he,map_sum]]
  exact Lp.coeFn_fun_finsetSum s fun i => angularFourierL2 ((hf i).toLp (f i))

theorem slotFourier_add_scaled {f g h : Function3} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) (hh : MemLp h 2 volume) (r : ℝ)
    (he : ∀ x, f x = g x + r * h x) :
    slotFourier f hf =ᵐ[volume] fun k => slotFourier g hg k + (r : ℂ) * slotFourier h hh k := by
  have hEq : hf.toLp f = hg.toLp g + r • hh.toLp h := by
    apply Lp.ext
    filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp,hh.coeFn_toLp,Lp.coeFn_add (hg.toLp g) (r • hh.toLp h),
      Lp.coeFn_smul r (hh.toLp h)] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₄,Pi.add_apply,h₂,h₅,Pi.smul_apply,h₃,he]
    rfl
  unfold slotFourier
  rw [show angularFourierL2 (hf.toLp f) = angularFourierL2 (hg.toLp g) + r • angularFourierL2 (hh.toLp h) by
    rw [hEq,map_add,map_smul]]
  filter_upwards [Lp.coeFn_add (angularFourierL2 (hg.toLp g)) (r • angularFourierL2 (hh.toLp h)),
    Lp.coeFn_smul r (angularFourierL2 (hh.toLp h))] with k hA hS
  rw [hA,Pi.add_apply,hS,Pi.smul_apply,Complex.real_smul]

end QG.Scalar.Fields
