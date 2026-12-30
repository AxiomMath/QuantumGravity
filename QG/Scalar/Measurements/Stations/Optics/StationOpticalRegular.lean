import QG.Scalar.Measurements.NullFaces.Charts.SeedDipoleJointTaylor
import QG.ScalarModel.NullFace

/-! Smooth angular and mass remainders on the signed optical chart. -/

noncomputable section

open Filter Set QG.Scalar.Laboratory
open QG.ScalarModel.Null (Param)
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private theorem stationOpticalRegular_axisDeriv {X : Type} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {O : Set X} {I : Set ℝ} (ho : IsOpen O) (hi : IsOpen I)
    (h₀ : (0 : ℝ) ∈ I) {f : X × ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (O ×ˢ I))
    {a : X} (ha : a ∈ O) : seedFibreDerivative f (a,0) = deriv (fun x => f (a,x)) 0 := by
  have hNear := (ho.prod hi).mem_nhds (show (a,0) ∈ O ×ˢ I from ⟨ha,h₀⟩)
  have hLine := (hasDerivAt_const (0 : ℝ) a).prodMk (hasDerivAt_id' (0 : ℝ))
  have hD := ((hf.contDiffAt hNear).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hLine
  exact hD.deriv.symm

private theorem stationOpticalRegular_evenFactor {X : Type} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] {O : Set X} {I : Set ℝ}
    (ho : IsOpen O) (hi : IsOpen I) (hc : Convex ℝ I) (h₀ : (0 : ℝ) ∈ I)
    {f : X × ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (O ×ˢ I))
    (hEven : ∀ p ∈ O ×ˢ I, f (p.1,-p.2) = f p) (hAxis : ∀ a ∈ O, f (a,0) = 0) :
    ∃ G : X × ℝ → ℝ, ContDiffOn ℝ ∞ G (O ×ˢ I) ∧
      ∀ p ∈ O ×ˢ I, f p = p.2^2 * G p := by
  let M := seedFibreMean (seedFibreDerivative f)
  let G := seedFibreMean (seedFibreDerivative M)
  have hM := seedFibreMean_smooth ho hi hc h₀ (seedFibreDerivative_smooth ho hi hf)
  have hG : ContDiffOn ℝ ∞ G (O ×ˢ I) :=
    seedFibreMean_smooth ho hi hc h₀ (seedFibreDerivative_smooth ho hi hM)
  have hM₀ (a : X) (ha : a ∈ O) : M (a,0) = 0 := by
    have hGerm : (fun x => f (a,-x)) =ᶠ[𝓝 0] fun x => f (a,x) :=
      (hi.eventually_mem h₀).mono fun x hx => hEven (a,x) ⟨ha,hx⟩
    have hd := hGerm.deriv_eq
    rw [deriv_comp_neg (fun x => f (a,x)) 0, neg_zero] at hd
    have hd₀ : seedFibreDerivative f (a,0) = 0 :=
      (stationOpticalRegular_axisDeriv ho hi h₀ hf ha).trans (by linarith)
    simp [M, seedFibreMean, hd₀]
  refine ⟨G,hG,?_⟩
  rintro ⟨a,x⟩ hp
  have h := seedFibreTaylor_one ho hi hc h₀ hf hp.1 hp.2
  have hm := seedFibreTaylor_one ho hi hc h₀ hM hp.1 hp.2
  change f (a,x) = f (a,0) + x * M (a,x) at h
  change M (a,x) = M (a,0) + x * G (a,x) at hm
  rw [h,hm,hAxis a hp.1,hM₀ a hp.1]
  ring

theorem stationOpticalRegular {O : Set (Param × ℝ)} (ho : IsOpen O) {ε : ℝ} (hε : 0 < ε)
    {r E A : (Param × ℝ) × ℝ → ℝ} :
    let U := O ×ˢ Ioo (-ε) ε
    ContDiffOn ℝ ∞ r U → ContDiffOn ℝ ∞ E U → ContDiffOn ℝ ∞ A U →
    (∀ p ∈ U, r (p.1,-p.2) = -r p ∧ E (p.1,-p.2) = E p ∧ A (p.1,-p.2) = A p) →
    (∀ p ∈ U, 0 < E p ∧ (0 < p.2 → 0 < r p)) →
    (∀ a ∈ O, E (a,0) = (deriv (fun x => r (a,x)) 0)^2 ∧ A (a,0) = E (a,0)) →
    ∃ u v : (Param × ℝ) × ℝ → ℝ, ContDiffOn ℝ ∞ u U ∧ ContDiffOn ℝ ∞ v U ∧
      ∀ p ∈ U, 0 < 1+p.2^2*u p ∧ (0 < p.2 →
        (1+p.2^2*u p)/p.2^2 = E p/(r p)^2 ∧ v p = -(3*(E p-A p)/(r p)^2)) := by
  intro U hr hE hA hParity hPos hAxes
  let I := Ioo (-ε) ε
  have hi : IsOpen I := isOpen_Ioo
  have hc : Convex ℝ I := convex_Ioo _ _
  have h₀ : (0 : ℝ) ∈ I := ⟨neg_lt_zero.mpr hε,hε⟩
  let R := seedFibreMean (seedFibreDerivative r)
  have hR : ContDiffOn ℝ ∞ R U :=
    seedFibreMean_smooth ho hi hc h₀ (seedFibreDerivative_smooth ho hi hr)
  have hr₀ (a : Param × ℝ) (ha : a ∈ O) : r (a,0) = 0 := by
    have h := (hParity (a,0) ⟨ha,h₀⟩).1
    rw [neg_zero] at h
    linarith
  have hFactor (p : (Param × ℝ) × ℝ) (hp : p ∈ U) : r p = p.2 * R p := by
    rcases p with ⟨a,x⟩
    have h := seedFibreTaylor_one ho hi hc h₀ hr hp.1 hp.2
    change r (a,x) = r (a,0) + x * R (a,x) at h
    simpa only [hr₀ a hp.1,zero_add] using h
  have hR₀ (a : Param × ℝ) (ha : a ∈ O) : R (a,0) = deriv (fun x => r (a,x)) 0 := by
    rw [← stationOpticalRegular_axisDeriv ho hi h₀ hr ha]
    simp [R, seedFibreMean]
  have hReflect (p : (Param × ℝ) × ℝ) (hp : p ∈ U) : (p.1,-p.2) ∈ U :=
    ⟨hp.1, neg_lt_neg hp.2.2, by simpa only [neg_neg] using neg_lt_neg hp.2.1⟩
  have hREven (p : (Param × ℝ) × ℝ) (hp : p ∈ U) : R (p.1,-p.2) = R p := by
    by_cases hz : p.2 = 0
    · exact congrArg R (Prod.ext rfl (by simp [hz]))
    apply mul_left_cancel₀ (neg_ne_zero.mpr hz)
    calc
      (-p.2) * R (p.1,-p.2) = r (p.1,-p.2) := (hFactor _ (hReflect p hp)).symm
      _ = -(p.2 * R p) := by rw [(hParity p hp).1,hFactor p hp]
      _ = (-p.2) * R p := (neg_mul _ _).symm
  have hRNePos (p : (Param × ℝ) × ℝ) (hp : p ∈ U) (hx : 0 < p.2) : R p ≠ 0 := by
    intro hz
    exact ((hPos p hp).2 hx).ne' (by rw [hFactor p hp,hz,mul_zero])
  have hRNe (p : (Param × ℝ) × ℝ) (hp : p ∈ U) : R p ≠ 0 := by
    rcases p with ⟨a,x⟩
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · exact (hREven (a,x) hp) ▸ hRNePos (a,-x) (hReflect (a,x) hp) (neg_pos.mpr hx)
    · intro hz
      have hE₀ := (hAxes a hp.1).1
      rw [← hR₀ a hp.1,hz] at hE₀
      exact (hPos (a,0) hp).1.ne' (by simpa using hE₀)
    · exact hRNePos (a,x) hp hx
  let F (p : (Param × ℝ) × ℝ) := E p - R p^2
  let G (p : (Param × ℝ) × ℝ) := E p - A p
  have hF : ContDiffOn ℝ ∞ F U := hE.sub (hR.pow 2)
  have hG : ContDiffOn ℝ ∞ G U := hE.sub hA
  have hFEven (p : (Param × ℝ) × ℝ) (hp : p ∈ U) : F (p.1,-p.2) = F p := by
    simp only [F,(hParity p hp).2.1,hREven p hp]
  have hGEven (p : (Param × ℝ) × ℝ) (hp : p ∈ U) : G (p.1,-p.2) = G p := by
    simp only [G,(hParity p hp).2.1,(hParity p hp).2.2]
  have hF₀ (a : Param × ℝ) (ha : a ∈ O) : F (a,0) = 0 := by
    simp only [F,hR₀ a ha,(hAxes a ha).1,sub_self]
  have hG₀ (a : Param × ℝ) (ha : a ∈ O) : G (a,0) = 0 := by
    simp only [G,(hAxes a ha).2,sub_self]
  obtain ⟨B,hB,hBF⟩ := stationOpticalRegular_evenFactor ho hi hc h₀ hF hFEven hF₀
  obtain ⟨C,hC,hCG⟩ := stationOpticalRegular_evenFactor ho hi hc h₀ hG hGEven hG₀
  let u (p : (Param × ℝ) × ℝ) := B p / R p^2
  let v (p : (Param × ℝ) × ℝ) := -(3 * C p / R p^2)
  have hR₂ (p : (Param × ℝ) × ℝ) (hp : p ∈ U) : R p^2 ≠ 0 := pow_ne_zero _ (hRNe p hp)
  have hu : ContDiffOn ℝ ∞ u U := hB.div (hR.pow 2) hR₂
  have hv : ContDiffOn ℝ ∞ v U := ((contDiffOn_const.mul hC).div (hR.pow 2) hR₂).neg
  refine ⟨u,v,hu,hv,?_⟩
  intro p hp
  have hAngular : 1 + p.2^2 * u p = E p / R p^2 := by
    change 1 + p.2^2 * (B p / R p^2) = _
    rw [← mul_div_assoc, ← hBF p hp]
    change 1 + (E p - R p^2) / R p^2 = _
    rw [sub_div, div_self (hR₂ p hp)]
    ring
  refine ⟨hAngular.symm ▸ div_pos (hPos p hp).1 (sq_pos_of_ne_zero (hRNe p hp)),?_⟩
  intro hx
  constructor
  · rw [hAngular,hFactor p hp,mul_pow,div_div,mul_comm (R p^2)]
  · change -(3 * C p / R p^2) = -(3 * G p / (r p)^2)
    rw [hFactor p hp,hCG p hp]
    field_simp [hx.ne',hRNe p hp]

end QG.Scalar.Measurements.Stations
