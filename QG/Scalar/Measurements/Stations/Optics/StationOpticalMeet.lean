import QG.Scalar.Measurements.NullFaces.Charts.SeedIncomingAreal
import QG.ScalarModel.NullFace

/-! A smooth common meeting date for two reflected incoming radii. -/

noncomputable section

open Metric Set
open QG.ScalarModel.Null (Param)
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open private incoming_fibre_chart from QG.Scalar.Measurements.NullFaces.Charts.SeedIncomingAreal

set_option autoImplicit false

theorem stationOpticalMeet {θ : Param} {O : Set (Param × ℝ × ℝ)}
    (ho : IsOpen O) (h₀ : (θ,0,0) ∈ O) {R : Param × ℝ × ℝ → ℝ}
    (hR : ContDiffOn ℝ ∞ R O)
    (hEq : ∀ p ∈ O, R (p.1,p.2.1,0) = p.2.1)
    (hn : deriv (fun s => R (θ,0,s)) 0 < 0) :
    ∃ ε > (0:ℝ), ∃ T : Param × ℝ × ℝ → ℝ,
      let I := Ioo (-ε) ε
      let U := ball θ ε ×ˢ I ×ˢ I
      ContDiffOn ℝ ∞ T U ∧
      ∀ p ∈ U, let a := (p.1,p.2.1+p.2.2,T p)
        let b := (p.1,p.2.1-p.2.2,T p)
        a ∈ O ∧ b ∈ O ∧ R a + R b = 0 ∧
        T (p.1,0,p.2.2) = 0 ∧ T (p.1,p.2.1,-p.2.2) = T p := by
  let X := Param × ℝ × ℝ
  let p₀ : X := (θ,0,0)
  let plus (q : X × ℝ) : Param × ℝ × ℝ := (q.1.1,q.1.2.1 + q.1.2.2,q.2)
  let minus (q : X × ℝ) : Param × ℝ × ℝ := (q.1.1,q.1.2.1 - q.1.2.2,q.2)
  have hPlus : ContDiff ℝ ∞ plus := by dsimp [plus, X]; fun_prop
  have hMinus : ContDiff ℝ ∞ minus := by dsimp [minus, X]; fun_prop
  let N := plus ⁻¹' O ∩ minus ⁻¹' O
  let S (q : X × ℝ) := R (plus q) + R (minus q)
  have hN : IsOpen N := (ho.preimage hPlus.continuous).inter (ho.preimage hMinus.continuous)
  have hN₀ : (p₀,0) ∈ N := by simpa [N, plus, minus, p₀] using And.intro h₀ h₀
  have hS : ContDiffOn ℝ ∞ S N :=
    (hR.comp hPlus.contDiffOn (fun _ h => h.1)).add
      (hR.comp hMinus.contDiffOn (fun _ h => h.2))
  have hLine : ContDiff ℝ ∞ (fun s : ℝ => (θ,(0 : ℝ),s)) := by fun_prop
  have hRLine : DifferentiableAt ℝ (fun s => R (θ,0,s)) 0 := by
    have h := (hR.contDiffAt (ho.mem_nhds h₀)).comp 0
      (f := fun s : ℝ => (θ,(0 : ℝ),s)) hLine.contDiffAt
    exact h.differentiableAt (by simp)
  have hDer : deriv (fun s => S (p₀,s)) 0 ≠ 0 := by
    have h := (hRLine.hasDerivAt.add hRLine.hasDerivAt).deriv
    change deriv (fun s => R (θ,0,s) + R (θ,0,s)) 0 = _ at h
    simp only [S, plus, minus, p₀, add_zero, sub_zero]
    rw [h]
    exact (add_neg hn hn).ne
  obtain ⟨H, hSource₀, hSub, hH, hInv⟩ :=
    incoming_fibre_chart hN hS hN₀ hDer
  have hR₀ : R (θ,0,0) = 0 := hEq _ h₀
  have hH₀ : H (p₀,0) = (p₀,0) := by simp [hH, S, plus, minus, p₀, hR₀]
  let zeroDate (p : X) : X × ℝ := (p,0)
  let V := zeroDate ⁻¹' H.target
  let T (p : X) := (H.symm (zeroDate p)).2
  let reflect (p : X) : X := (p.1,p.2.1,-p.2.2)
  let reflected (p : X) : X × ℝ := (reflect p,T p)
  have hZero : ContDiff ℝ ∞ zeroDate := contDiff_id.prodMk contDiff_const
  have hV : IsOpen V := H.open_target.preimage hZero.continuous
  have hT : ContDiffOn ℝ ∞ T V := (hInv.comp hZero.contDiffOn (fun _ h => h)).snd
  have hT₀ : T p₀ = 0 := by
    change (H.symm (p₀,0)).2 = 0
    nth_rw 1 [← hH₀]
    rw [H.left_inv hSource₀]
  have hReflect : Continuous reflect := by dsimp [reflect, X]; fun_prop
  let W := (V ∩ reflected ⁻¹' H.source) ∩ zeroDate ⁻¹' H.source
  have hW : IsOpen W :=
    ((hReflect.continuousOn.prodMk hT.continuousOn).isOpen_inter_preimage hV H.open_source).inter
      (H.open_source.preimage hZero.continuous)
  have hW₀ : p₀ ∈ W := by
    have ht : p₀ ∈ V := by
      change (p₀,0) ∈ H.target
      rw [← hH₀]
      exact H.map_source hSource₀
    have hr : reflected p₀ = (p₀,0) := by
      change (reflect p₀,T p₀) = (p₀,0)
      rw [hT₀]
      simp [reflect, p₀]
    refine ⟨⟨ht, ?_⟩, hSource₀⟩
    change reflected p₀ ∈ H.source
    rwa [hr]
  obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hW p₀ hW₀
  let I := Ioo (-ε) ε
  let U := ball θ ε ×ˢ I ×ˢ I
  have hU : U ⊆ W := by
    intro p hp
    apply hBall
    change dist p (θ,0,0) < ε
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨hp.1, ?_⟩
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa only [Real.dist_eq, sub_zero] using abs_lt.mpr hp.2.1,
      by simpa only [Real.dist_eq, sub_zero] using abs_lt.mpr hp.2.2⟩
  have hAt (p : X) (hp : p ∈ V) : (p,T p) ∈ H.source ∧ H (p,T p) = (p,0) := by
    have hRight := H.right_inv hp
    have hFst := congrArg Prod.fst ((hH _).symm.trans hRight)
    have hPoint : H.symm (zeroDate p) = (p,T p) := Prod.ext hFst rfl
    exact ⟨hPoint ▸ H.map_target hp, hPoint ▸ hRight⟩
  refine ⟨ε,hε,T,hT.mono (fun _ hp => (hU hp).1.1),?_⟩
  intro p hp
  obtain ⟨hSrc, hValue⟩ := hAt p (hU hp).1.1
  obtain ⟨hA, hB⟩ := hSub hSrc
  have hSum : S (p,T p) = 0 := congrArg Prod.snd ((hH _).symm.trans hValue)
  refine ⟨hA,hB,hSum,?_,?_⟩
  · let q : X := (p.1,0,p.2.2)
    have hqU : q ∈ U := ⟨hp.1,⟨neg_lt_zero.mpr hε,hε⟩,hp.2.2⟩
    have hqW := hU hqU
    have hqSrc : zeroDate q ∈ H.source := hqW.2
    have hqO := hSub hqSrc
    have hqSum : S (zeroDate q) = 0 := by
      unfold S
      rw [hEq _ hqO.1, hEq _ hqO.2]
      dsimp [plus, minus, zeroDate, q]
      ring
    have hqVal : H (zeroDate q) = (q,0) := by rw [hH, hqSum]
    obtain ⟨hSrc', hVal'⟩ := hAt q hqW.1.1
    have hSame := H.injOn hSrc' hqSrc (hVal'.trans hqVal.symm)
    exact congrArg Prod.snd hSame
  · have hRefU : reflect p ∈ U := by
      refine ⟨hp.1, hp.2.1, ?_⟩
      change -ε < -p.2.2 ∧ -p.2.2 < ε
      exact ⟨neg_lt_neg hp.2.2.2, by simpa only [neg_neg] using neg_lt_neg hp.2.2.1⟩
    have hSwap : S (reflect p,T p) = S (p,T p) := by
      simp only [S, plus, minus, reflect, ← sub_eq_add_neg, sub_neg_eq_add]
      exact add_comm _ _
    have hRefSrc : (reflect p,T p) ∈ H.source := (hU hp).1.2
    have hRefVal : H (reflect p,T p) = (reflect p,0) := by rw [hH, hSwap, hSum]
    obtain ⟨hSrc', hVal'⟩ := hAt (reflect p) (hU hRefU).1.1
    have hSame := H.injOn hSrc' hRefSrc (hVal'.trans hRefVal.symm)
    have hDate := congrArg Prod.snd hSame
    exact hDate

end QG.Scalar.Measurements.Stations
