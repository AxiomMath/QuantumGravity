import QG.Scalar.Scattering.SoftLimits.Packets.SoftShellCuts
import QG.Scalar.Scattering.SoftLimits.Packets.SoftPhysicalRho
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkPlateau

/-! The prescribed block on the observed band. Remove the ordinary
five-leg term, both competing mark slots, all three radial factors
and the four hard energies. The angular masks are kept explicitly. -/

noncomputable section
open Filter Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel
open scoped Classical

def softLastAngular (A : CollisionData) (c : Constants) (p : Shell 2) (q : Shell 3) : ℝ :=
  let angular := fun v u => A.χ ((1 + Real.log (1 / markedZ c p)) * markedAngle p v u)
  (∏ i, angular (q 2) (p i)) *
    ∏ j ∈ Finset.univ.erase (2 : Fin 3), angular (q 2) (q j) * ∏ i, angular (p i) (q j)

/-- The scalar mark retains the exact boost of the two hard outgoing
legs after removing the soft leg. -/
def softLastScalar (A : CollisionData) (c : Constants) (p : Shell 2) (q : Shell 3)
    (i j : Axis) : ℝ :=
  let P := total p
  let m := invariantMass P
  let n := unitDirection (rest P (nullVec (p 0))).2
  let B := rest P (P - nullVec (q 2))
  let n' := unitDirection (rest B (rest P (nullVec (q 0)))).2
  let b := ⟪n,n'⟫_ℝ
  let d := (1-b)/2 * (1-(1-b)/2)
  let w := A.χ ((1-b^2)*(1+|Real.log (m/c.mass)|))
  let diff := softSum c P n (unitDirection (q 2)) - softSum c P n' (unitDirection (q 2))
  w * ((c.vertex*m)^2/8 * (d⁻¹-2+d)) * diff i j / ‖q 2‖ / Real.sqrt 3

def softLastBlock (A : CollisionData) (c : Constants) (p : Shell 2) (q : Shell 3)
    (i : Spins 2) (j : Spins 3) : ℂ :=
  match j 2 with
  | .inr _ => 0
  | .inl (u,v) =>
    if allScalar i ∧ (∀ b, b ≠ 2 → j b = sc) then ↑(softLastScalar A c p q u v)
    else softLastAngular A c p q * treeEntry c p q i j / Real.sqrt 12

private theorem softLastAngular_eq (A : CollisionData) (c : Constants)
    (p : Shell 2) (q : Shell 3)
    (hz : A.zeta (markedZ c p / A.Rs) = 1)
    (hl : A.χ (markedRho p q 2 / markedZ c p ^ 6) = 1)
    (hu : A.χ (markedZ c p ^ 4 / markedRho p q 2) = 1)
    (hp : ∀ i, A.χ (12 * (rest (total p) (nullVec (p i))).1 / invariantMass (total p) - 2) = 1)
    (hq : ∀ j, j ≠ 2 →
      A.χ (12 * (rest (total p) (nullVec (q j))).1 / invariantMass (total p) - 2) = 1) :
    markedWindow A c p q 2 = softLastAngular A c p q := by
  let m := invariantMass (total p)
  let f v := A.χ (12 * (rest (total p) (nullVec v)).1 / m - 2)
  let g v u := A.χ ((1 + Real.log (1 / markedZ c p)) * markedAngle p v u)
  change A.zeta (markedZ c p / A.Rs) * A.χ (markedRho p q 2 / markedZ c p ^ 6) *
    A.χ (markedZ c p ^ 4 / markedRho p q 2) * (∏ i, f (p i) * g (q 2) (p i)) *
      ∏ j ∈ Finset.univ.erase (2 : Fin 3), f (q j) * g (q 2) (q j) * ∏ i, g (p i) (q j) = _
  have hf (i) : f (p i) = 1 := hp i
  simp only [softLastAngular,hz,hl,hu,hf,one_mul]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [show f (q j) = 1 from hq j (Finset.mem_erase.mp hj).1, one_mul]

private theorem softLastScalar_eq (A : CollisionData) (c : Constants)
    (p : Shell 2) (q : Shell 3)
    (hc : A.ceiling (invariantMass (total p) / c.mass) = 1)
    (hr : A.ratio (invariantMass (total p) / c.mass) (markedRho p q 2) = 1)
    (i j : Axis) :
    originalMark A c p q 2 i j = softLastScalar A c p q i j := by
  unfold markedRho at hr
  simp only [originalMark, hc, hr, one_mul, mul_one]
  rfl

set_option maxHeartbeats 900000 in
/-- The statement uses just the mass and fraction bands. They also
apply after radial motion at fixed unit shape and bounded mass ratio. -/
theorem softLastBlock_band (A : CollisionData) (c : Constants)
    {δ K : ℝ} (hd : 0 < δ) (hK : 0 < K) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ (p : Shell 2) (q : Shell 3), total p = total q →
      invariantMass (total p) ∈ Icc (δ*a) (K*a) →
      markedRho p q 2 ∈ Icc (δ*a^5) (K*a^5) →
      (∀ j, j ≠ 2 → δ ≤ markedRho p q j) →
      ordinaryWindow A c p q = 0 ∧
      prescribedBlock A c true 2 3 p q = softLastBlock A c p q := by
  obtain ⟨M,hM,hcut⟩ := softShell_cuts A c
  filter_upwards [Ioc_mem_nhdsGT (div_pos hM hK), softMarkPlateau A c hd hK]
    with a ha hplateau p q htot hm hr hhard
  obtain ⟨hceil,hratio,hz,hl,hu,hoff⟩ := hplateau p q hm hr hhard
  have hr' : markedRho p q 2 ≤ markedZ c p ^ 4 := by
    have hpos := (mul_pos hd (pow_pos ha.1 5)).trans_le hr.1
    by_contra! hbad
    have hzero := A.step.2.1 _ ((div_le_one hpos).mpr hbad.le)
    exact zero_ne_one (hzero.symm.trans hu)
  have hM' : invariantMass (total p) ≤ M :=
    hm.2.trans ((mul_comm K a).trans_le ((le_div_iff₀ hK).mp ha.2))
  obtain ⟨ho,hp,hq⟩ := hcut p q htot ⟨(mul_pos hd ha.1).trans_le hm.1,hM'⟩ hr'
  have hA := softLastAngular_eq A c p q hz hl hu hp hq
  have hS := softLastScalar_eq A c p q hceil hratio
  refine ⟨ho,?_⟩
  funext i j
  simp only [prescribedBlock, ite_true, Pi.add_apply, ordinaryBlock, ho,
    Complex.ofReal_zero, zero_mul, zero_div, add_zero, marked]
  rw [Finset.sum_eq_single (2 : Fin 3)]
  · cases h : j 2 with
    | inr => simp [softLastBlock,h]
    | inl v =>
      rcases v with ⟨u,v⟩
      simp only [softLastBlock,h,hA,hS]
  · intro b _ hb
    obtain ⟨hb₁,hb₂⟩ := hoff b hb
    cases j b with
    | inr => rfl
    | inl h =>
      rcases h with ⟨u,v⟩
      simp [hb₁,hb₂]
  · simp

/-- The cutoffs on the actual observed label, uniformly in the incident
orientation, polarizations and the full hard and soft observation band. -/
theorem softLastBlock_physical (A : CollisionData) (c : Constants)
    {U V : Set (Shell 2)} (hUV : Hard U V) {r R : ℝ} (hr : 0 < r) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ k : Shell 3, firstTwo k ∈ V → ‖k 2‖ ∈ Icc r R →
      let q : Shell 3 := ![a • k 0, a • k 1, a ^ 6 • k 2]
      ∀ p : Shell 2, total p = total q →
        ordinaryWindow A c p q = 0 ∧
        prescribedBlock A c true 2 3 p q = softLastBlock A c p q := by
  obtain ⟨_,hd,_,hK,hband⟩ := softPhysicalRho_bounds (R := R) hUV hr
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one, softLastBlock_band A c hd hK]
    with a ha he k hk hl q p hp
  obtain ⟨hm,hr',hj⟩ := hband a ha k hk hl p hp
  exact he p q hp hm hr' hj

end QG.Scalar.Scattering
