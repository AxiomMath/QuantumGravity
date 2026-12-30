import QG.Scalar.Scattering.Trees.Vertices.WardVariation
import QG.Scalar.Scattering.Trees.Vertices.WardFlowSlots

/-! Quartic density cancellation on the stationary finite jet. -/

noncomputable section
open scoped BigOperators Matrix Matrix.Norms.Frobenius
namespace QG.Scalar.Scattering.WardJet
open ScalarModel WardFrame

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem quartic_product_zero (hcard : Fintype.card ι = 4) {l : ι} {q E : WardJet ι}
    (hs : SupportedAt l q) (hq : q {l} = 0)
    (hE : ∀ B, B.card ≤ 2 → E B = 0) : (q * E) Finset.univ = 0 := by
  rw [mul_apply]
  unfold jetMul
  apply Finset.sum_eq_zero
  intro B _
  by_cases hb : l ∈ B
  · by_cases he : B = {l}
    · rw [he, hq, zero_mul]
    · have hc : 2 ≤ B.card := by
        have hpos := Finset.card_pos.mpr ⟨l, hb⟩
        have hne : B.card ≠ 1 := by
          intro hh
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hh
          have heq : l = a := Finset.mem_singleton.mp (ha ▸ hb)
          exact he (heq ▸ ha)
        omega
      rw [hE _ (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, hcard]; omega),
        mul_zero]
  · rw [hs _ hb, zero_mul]

omit [Fintype ι] in
theorem inverse_is_symmetric {g h : Tensor (WardJet ι)} (hs : gᵀ = g)
    (gh : g * h = 1) : hᵀ = h := by
  have hh : hᵀ * g = 1 := by
    simpa only [Matrix.transpose_mul, hs, Matrix.transpose_one] using congrArg Matrix.transpose gh
  calc
    hᵀ = hᵀ * (g * h) := by rw [gh, mul_one]
    _ = h := by rw [← mul_assoc, hh, one_mul]

theorem quartic_density_ward (k : ι → Four) (l : ι) (α half : ℂ)
    (hcard : Fintype.card ι = 4) (htop : ∀ i, derivativeMultiplier k Finset.univ i = 0)
    (hh : (constant half : WardJet ι) + constant half = 1)
    {g h : Tensor (WardJet ι)} {φ V : WardJet ι}
    (hs : gᵀ = g) (hg : h * g = 1) (gh : g * h = 1) (hv : V * V = -g.det)
    (ξ : Index → WardJet ι) (hξ : ∀ i, SupportedAt l (ξ i))
    (hφ : φ {l} = 0)
    (hslot : let N := flowDerivatives (fun a => derivativeMultiplier k {a}) ξ
      matrixAtSlot {l} g =
        (matrixAtSlot {l} N)ᵀ * matrixAtSlot ∅ g + matrixAtSlot ∅ g * matrixAtSlot {l} N)
    (hE : ∀ B : Finset ι, B.card ≤ 2 →
      (∀ i j, (momentumFrame k).metricEuler (constant α) (constant half) V g h φ i j B = 0) ∧
      (V * (momentumFrame k).box h ((momentumFrame k).connection (constant half) g h) φ) B = 0) :
    (momentumFrame k).density (constant α) (constant half) g h φ V Finset.univ = 0 := by
  let D := momentumFrame k
  let p := fun a => derivativeMultiplier k {a}
  let P := omitLabel l
  let F := flowPull p ξ hξ
  let C : D.CoordinateChange := flowCoordinate p ξ hξ
  let J := C.jacobian
  let g₀ := g.map P
  let h₀ := h.map P
  let φ₀ := P φ
  let V₀ := P V
  let g' := C.pullTensor g₀
  let h' := C.pullInverse h₀
  let φ' := F φ₀
  let V' := J.det * F V₀
  have hsg₀ : g₀ᵀ = g₀ := by
    change gᵀ.map P = g.map P
    rw [hs]
  have hh₀ : h₀ * g₀ = 1 := by
    change P.mapMatrix h * P.mapMatrix g = 1
    rw [← map_mul, hg, map_one]
  have hgh₀ : g₀ * h₀ = 1 := by
    change P.mapMatrix g * P.mapMatrix h = 1
    rw [← map_mul, gh, map_one]
  have hv₀ : V₀ * V₀ = -g₀.det := by
    change P V * P V = -(P.mapMatrix g).det
    rw [← map_mul, hv, map_neg, P.map_det]
  have hsg' := C.pullTensor_symm hsg₀
  have hgh' := C.pullInverse_right hgh₀
  have hh' := C.pullInverse_left hh₀
  have hv' : V' * V' = -g'.det := by
    have hd : g'.det = J.det * F g₀.det * J.det := by
      change (Jᵀ * F.mapMatrix g₀ * J).det = _
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, ← F.map_det]
    change (J.det * F V₀) * (J.det * F V₀) = _
    calc
      _ = J.det * (F V₀ * F V₀) * J.det := by ring
      _ = -g'.det := by rw [← map_mul, hv₀, map_neg, hd]; ring
  have hV : IsUnit V := by
    have hd : IsUnit g.det := isUnit_iff_exists_inv.mpr
      ⟨h.det, by rw [← Matrix.det_mul, gh, Matrix.det_one]⟩
    apply isUnit_of_mul_isUnit_left (y := V)
    rw [hv]
    exact hd.neg
  have hpφ : P φ' = P φ := (omitLabel_flowPull p ξ hξ _).trans (omitLabel_idempotent l _)
  have hpV : P V' = P V := omitLabel_flow_volume p ξ hξ V
  have hpg : g'.map P = g.map P := omitLabel_flow_tensor p ξ hξ g
  have hph : h'.map P = h.map P := omitLabel_flow_inverse p ξ hξ h
  have hδg := (tensorSupportedAt_iff l _ _).mp hpg
  have hδφ := (omitLabel_eq_iff l _ _).mp hpφ
  have hsing : matrixAtSlot {l} g' = matrixAtSlot {l} g :=
    (flow_tensor_singleton p ξ hξ g).trans hslot.symm
  have hsingφ : (φ' - φ) {l} = 0 := by
    rw [sub_apply, hφ]
    change F (P φ) {l} - 0 = 0
    rw [flowPull_atSingleton, omitLabel_apply]
    simp
  have hmetric (i j : Index) :
      ((g' - g) i j * D.metricEuler (constant α) (constant half) V g h φ i j) Finset.univ = 0 := by
    exact quartic_product_zero hcard (hδg i j)
      (sub_eq_zero.mpr (congrArg (fun M : CTensor => M i j) hsing)) (fun B hb => (hE B hb).1 i j)
  have hscalar : ((φ' - φ) * (V * D.box h (D.connection (constant half) g h) φ)) Finset.univ = 0 :=
    quartic_product_zero hcard hδφ hsingφ (fun B hb => (hE B hb).2)
  have hvar := density_variation k l α half hh hs hsg' (inverse_is_symmetric hs gh) hg gh hh' hgh'
    hV hv hv' hpg hph hpφ hpV
  have hvarTop := congrArg (fun f : WardJet ι => f Finset.univ) hvar
  change (D.density (constant α) (constant half) g' h' φ' V' -
    D.density (constant α) (constant half) g h φ V) Finset.univ = _ at hvarTop
  have hsTop : D.density (constant α) (constant half) g' h' φ' V' Finset.univ =
      D.density (constant α) (constant half) g₀ h₀ φ₀ V₀ Finset.univ := by
    have he := C.pull_density (constant α) (constant half) (flowPull_constant p ξ hξ α)
      (flowPull_constant p ξ hξ half) hh hsg₀ hh₀ hgh₀ φ₀ V₀
    have hf := flow_density_top p ξ hξ (D.density (constant α) (constant half) g₀ h₀ φ₀ V₀)
      Finset.univ (fun i => (canonical_derivativeMultiplier k _ i).trans (htop i))
    exact (congrArg (fun f : WardJet ι => f Finset.univ) he).trans hf
  have hzTop : D.density (constant α) (constant half) g₀ h₀ φ₀ V₀ Finset.univ = 0 := by
    have he := omitCoordinate_density l k α half hh hs hg gh φ V
    rw [show D.density (constant α) (constant half) g₀ h₀ φ₀ V₀ =
      P (D.density (constant α) (constant half) g h φ V) from he, omitLabel_apply]
    simp
  simp only [sub_apply, hsTop, hzTop, add_apply, add_zero, sum_apply, momentumFrame_diff,
    jetD, htop, zero_mul, Finset.sum_const_zero, contract_entries] at hvarTop
  change 0 - D.density (constant α) (constant half) g h φ V Finset.univ =
    (∑ i, ∑ j, ((D.metricEuler (constant α) (constant half) V g h φ i j) *
      (g' - g) i j) Finset.univ) + ((φ' - φ) * (V * D.box h (D.connection (constant half) g h) φ))
      Finset.univ at hvarTop
  have hm (i j : Index) : ((D.metricEuler (constant α) (constant half) V g h φ i j) *
      (g' - g) i j) Finset.univ = 0 := (congrArg (fun q : WardJet ι => q Finset.univ)
        (mul_comm _ _)).trans (hmetric i j)
  simpa only [hm, hscalar, Finset.sum_const_zero, add_zero, zero_sub, neg_eq_zero] using hvarTop

end QG.Scalar.Scattering.WardJet
