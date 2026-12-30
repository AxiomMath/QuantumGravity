import QG.Boson.Labels.Fourier

noncomputable section
open scoped ComplexConjugate SchwartzMap LineDeriv
namespace QG.Boson.Annulus
open ScalarModel Labels

/-- A screen-valued Schwartz profile satisfying Fourier reality is the transform of a real slice. -/
theorem fourierSlice_preimage (u : Component → 𝓢(Space3, ℂ))
    (hu : ∀ k, Screen k (fun a => u a k))
    (hr : ∀ a k, conj (u a (-k)) = u a k) :
    ∃ s : Slice, ∀ k a, fourierSlice s k a = u a k := by
  classical
  choose f hf using (fun a => transformSchwartz_preimage (u a) (hr a))
  let q : TensorTest := fun i j => f (tt i j)
  have hq : q ∈ transverseTraceless := by
    apply Submodule.subset_span
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      apply transformSchwartz_injective
      rw [show q i j = f (tt i j) from rfl, show q j i = f (tt j i) from rfl, hf, hf]
      ext1 k
      exact (hu k).1 i j
    · have htrace : (∑ i, q i i) = 0 := by
        apply transformSchwartz_injective
        rw [map_sum, map_zero]
        ext1 k
        simp only [sum_apply, q, hf, zero_apply]
        exact (hu k).2.1
      intro x
      rw [← sum_apply, htrace, zero_apply]
    · intro j
      have hdiv : (∑ i, ∂_{axis i} (q i j)) = 0 := by
        apply transformSchwartz_injective
        rw [map_sum, map_zero]
        ext1 k
        simp only [sum_apply, transformSchwartz_lineDeriv, q, hf, zero_apply, mul_assoc,
          ← Finset.mul_sum]
        rw [(hu k).2.2 j, mul_zero]
      intro x
      have hx := congrArg (fun g : Test => g x) hdiv
      simpa only [sum_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv, partialD, zero_apply] using hx
  refine ⟨(⟨q, hq⟩, f sc), ?_⟩
  intro k a
  have ha (a : Component) : transform (f a) k = u a k := by
    rw [← transformSchwartz_apply, hf]
  rcases a with ⟨i, j⟩ | a
  · exact ha (tt i j)
  · cases a
    exact ha sc

private def reflectedProfile (u : 𝓢(Space3, ℂ)) : 𝓢(Space3, ℂ) :=
  SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (LinearIsometryEquiv.neg ℝ (E := Space3)) u)

private theorem reflectedProfile_apply (u : 𝓢(Space3, ℂ)) (k : Space3) :
    reflectedProfile u k = conj (u (-k)) := rfl

/-- Real part for the involution given by reflection and conjugation. -/
def fixedPart (u : 𝓢(Space3, ℂ)) : 𝓢(Space3, ℂ) :=
  (1 / 2 : ℂ) • (u + reflectedProfile u)

/-- Imaginary part for the involution given by reflection and conjugation. -/
def otherFixedPart (u : 𝓢(Space3, ℂ)) : 𝓢(Space3, ℂ) :=
  (Complex.I / 2) • (reflectedProfile u - u)

theorem fixedPart_reflect (u : 𝓢(Space3, ℂ)) (k : Space3) :
    conj (fixedPart u (-k)) = fixedPart u k := by
  simp [fixedPart, reflectedProfile_apply, smul_eq_mul, add_comm, map_ofNat]

theorem otherFixedPart_reflect (u : 𝓢(Space3, ℂ)) (k : Space3) :
    conj (otherFixedPart u (-k)) = otherFixedPart u k := by
  simp [otherFixedPart, reflectedProfile_apply, smul_eq_mul, map_ofNat]
  ring

theorem fixedParts_sum (u : 𝓢(Space3, ℂ)) (k : Space3) :
    fixedPart u k + Complex.I * otherFixedPart u k = u k := by
  simp only [fixedPart, otherFixedPart, smul_apply, add_apply, sub_apply, smul_eq_mul]
  linear_combination ((reflectedProfile u k - u k) / 2) * Complex.I_sq

theorem fixedPart_zero {u : 𝓢(Space3, ℂ)} {k : Space3} (h : u k = 0) (hn : u (-k) = 0) :
    fixedPart u k = 0 := by
  simp [fixedPart, reflectedProfile_apply, h, hn]

theorem otherFixedPart_zero {u : 𝓢(Space3, ℂ)} {k : Space3} (h : u k = 0) (hn : u (-k) = 0) :
    otherFixedPart u k = 0 := by
  simp [otherFixedPart, reflectedProfile_apply, h, hn]

private theorem reflected_screen {u : Component → 𝓢(Space3, ℂ)}
    (hu : ∀ k, Screen k (fun a => u a k)) (k : Space3) :
    Screen k (fun a => reflectedProfile (u a) k) := by
  obtain ⟨hs, ht, hp⟩ := hu (-k)
  simp only [reflectedProfile_apply]
  refine ⟨fun i j => congrArg (starRingEnd ℂ) (hs i j), ?_, fun j => ?_⟩
  · rw [← map_sum, ht, map_zero]
  · have ht' : ∑ i, (k i : ℂ) * u (tt i j) (-k) = 0 := by
      simpa only [PiLp.neg_apply, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib,
        neg_eq_zero] using hp j
    simpa only [map_sum, map_mul, Complex.conj_ofReal, map_zero] using
      congrArg (starRingEnd ℂ) ht'

theorem fixedPart_screen {u : Component → 𝓢(Space3, ℂ)}
    (hu : ∀ k, Screen k (fun a => u a k)) (k : Space3) :
    Screen k (fun a => fixedPart (u a) k) :=
  screen_smul _ (screen_add (hu k) (reflected_screen hu k))

theorem otherFixedPart_screen {u : Component → 𝓢(Space3, ℂ)}
    (hu : ∀ k, Screen k (fun a => u a k)) (k : Space3) :
    Screen k (fun a => otherFixedPart (u a) k) := by
  change Screen k ((Complex.I / 2) •
    ((fun a => reflectedProfile (u a) k) - fun a => u a k))
  rw [sub_eq_add_neg]
  have hneg : Screen k (-fun a => u a k) := by
    simpa only [neg_one_smul] using screen_smul (-1 : ℂ) (hu k)
  exact screen_smul _ (screen_add (reflected_screen hu k) hneg)

end QG.Boson.Annulus
