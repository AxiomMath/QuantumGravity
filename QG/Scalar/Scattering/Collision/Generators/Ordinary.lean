import QG.Scalar.Scattering.PhaseSpace.Kinematics

/-! The virtuality cut before multiplication by the action tree. -/

noncomputable section
namespace QG.Scalar.Scattering
open ScalarModel Canonical

theorem outgoing_internal (a b : Fin 3) (hab : a ≠ b) :
    outgoing a b ∈ internal (PairIndex 2 3) := by
  have h : (outgoing a b).card = 2 := by simp [outgoing, hab]
  simp [internal, h, PairIndex]

theorem continuous_virtuality (a b : Fin 3) :
    Continuous (fun u => virtuality u a b) := by
  have h (i : PairIndex 2 3) :
      Continuous (fun u : FiveShell => signedLegs u.val.1 u.val.2 i) := by
    cases i <;> simp only [signedLegs, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
      nullVec] <;> fun_prop
  refine Continuous.div ?_ (continuous_mass.pow 2) (fun u => pow_ne_zero 2 (mass_pos u).ne')
  have hs := continuous_finsetSum (outgoing a b) (fun i _ => h i)
  unfold squareMass minkowski
  exact ((hs.fst.neg.mul hs.fst).add (hs.snd.inner hs.snd)).abs

theorem ordinary_cut {r s : ℕ} (A : CollisionData) (c : Constants)
    (p : Shell r) (q : Shell s) (h : ordinaryWindow A c p q ≠ 0)
    (B : Finset (PairIndex r s)) (hB : B ∈ internal (PairIndex r s)) :
    let m := invariantMass (total p)
    1 < (1 + Real.log (1 / (c.vertex * m))) * |squareMass (signedLegs p q) B| / m ^ 2 := by
  intro m
  have hn := (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h)) B hB
  exact lt_of_not_ge fun he => hn (A.step.2.1 _ he)

/-- The weak inequality survives closure even at zeros of the angular cut. -/
theorem ordinary_bound (A : CollisionData) (c : Constants) (a b : Fin 3) (hab : a ≠ b)
    (u : FiveShell) (hu : u ∈ tsupport (fun v : FiveShell =>
      ordinaryWindow A c v.val.1 v.val.2)) :
    1 ≤ (1 + Real.log (1 / (c.vertex * mass u))) * virtuality u a b := by
  let f := fun v : FiveShell => 1 / (c.vertex * mass v)
  have hz (v : FiveShell) := mul_pos (vertex_pos c) (mass_pos v)
  have hc : Continuous f :=
    continuous_const.div (continuous_const.mul continuous_mass) fun v => (hz v).ne'
  have hl := hc.log (fun v => (one_div_pos.mpr (hz v)).ne')
  have closed := isClosed_le (continuous_const (y := (1 : ℝ)))
    (((continuous_const (y := (1 : ℝ))).add hl).mul (continuous_virtuality a b))
  refine closure_minimal ?_ closed hu
  intro v hv
  have h := ordinary_cut A c v.val.1 v.val.2 hv (outgoing a b) (outgoing_internal a b hab)
  change 1 ≤ (1 + Real.log (1 / (c.vertex * mass v))) * virtuality v a b
  rw [virtuality, ← mul_div_assoc]
  exact h.le

theorem ordinary_zero_mass {r s : ℕ} (A : CollisionData) (c : Constants)
    (p : Shell r) (q : Shell s) (hm : invariantMass (total p) = 0)
    (B : Finset (PairIndex r s)) (hB : B ∈ internal (PairIndex r s)) :
    ordinaryWindow A c p q = 0 := by
  by_contra h
  have hcut := ordinary_cut A c p q h B hB
  norm_num [hm] at hcut

end QG.Scalar.Scattering
