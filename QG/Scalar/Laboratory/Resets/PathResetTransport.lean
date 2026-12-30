import QG.Scalar.Laboratory.Paths.PathPhysicalRotation
import QG.Scalar.Laboratory.Paths.ComovingPhysicalMean

/-! Field-coordinate transport of the actual reset at every angle. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Witness Recognition Records Boson
open scoped ENNReal

variable {H S Y : Hilbert}
  (F : Split pathMemory S H) (J : Split H pathMemory Y)
  (D : Split pathMemory pathMemory (Approximation.oscillatorSpace (4+4)))
  (T : Unitary H H)

/-- Apply the field chart on the joint carrier while keeping the memory fixed. -/
def pathResetFieldUnitary : Unitary Y Y :=
  QG.Scalar.Integration.splitUnitary J T (LinearIsometryEquiv.refl ℂ pathMemory.E)

private theorem fieldTransport_pair (h : H.E) (b : pathMemory.E) :
    pathResetFieldUnitary J T (J.pair h b) = J.pair (T h) b :=
  QG.Scalar.Integration.splitUnitary_pair J T _ h b

private theorem fieldTransport_rebracket (z : (Approximation.oscillatorSpace (4+4)).E) (s : S.E) :
    pathResetFieldUnitary J T ((pathRebracket (transportSplit F T) J D).pair z s) =
      (pathRebracket F J D).pair z s := by
  let K := pathRebracket (transportSplit F T) J D
  let K' := pathRebracket F J D
  let W := pathResetFieldUnitary J T
  have he : W.toLinearIsometry.toContinuousLinearMap.comp (pairWith K s) = pairWith K' s := by
    apply onTotal (pairTotal D)
    rintro ⟨a,b⟩
    change W (K.pair (D.pair a b) s) = K'.pair (D.pair a b) s
    rw [pathRebracket_pair, pathRebracket_pair, fieldTransport_pair]
    change J.pair (T (T.symm (F.pair a s))) b = J.pair (F.pair a s) b
    rw [T.apply_symm_apply]
  exact DFunLike.congr_fun he z

/-- Changing only the field chart conjugates the actual rotation on the
same joint carrier, with the memory coordinates and spectator untouched. -/
theorem pathResetTransport_rotation {c : Constants} {x : Realized c}
    (F : Split pathMemory S x.H) (J : Split x.H pathMemory Y)
    (D : Split pathMemory pathMemory (Approximation.oscillatorSpace (4+4)))
    (T : Unitary x.H x.H) (θ : Paths.Slot → ℝ) (v : Y.E) :
    pathPhysicalRotation F J D θ (pathResetFieldUnitary J T v) =
      pathResetFieldUnitary J T (pathPhysicalRotation (transportSplit F T) J D θ v) := by
  let K := pathRebracket (transportSplit F T) J D
  let K' := pathRebracket F J D
  let W := pathResetFieldUnitary J T
  have he : W.trans (pathPhysicalRotation F J D θ) =
      (pathPhysicalRotation (transportSplit F T) J D θ).trans W := by
    apply unitaryOnTotal (pairTotal K)
    rintro ⟨z,s⟩
    change pathPhysicalRotation F J D θ (W (K.pair z s)) =
      W (pathPhysicalRotation (transportSplit F T) J D θ (K.pair z s))
    rw [fieldTransport_rebracket F J D T z s]
    change pathLiftRotation K' _ (K'.pair z s) = W (pathLiftRotation K _ (K.pair z s))
    rw [pathLiftRotation_pair, pathLiftRotation_pair, fieldTransport_rebracket]
  exact DFunLike.congr_fun he v

private theorem fieldTransport_pull (A : Op H) :
    pullOp (pathResetFieldUnitary J T) (J.left.pull A) = J.left.pull (pullOp T A) := by
  apply onTotal (pairTotal J)
  rintro ⟨h,b⟩
  let W := pathResetFieldUnitary J T
  change W.symm (J.left.pull A (W (J.pair h b))) = J.left.pull (pullOp T A) (J.pair h b)
  rw [fieldTransport_pair, J.first, J.first]
  apply W.symm_apply_eq.mpr
  rw [fieldTransport_pair]
  change J.pair (A (T h)) b = J.pair (T (T.symm (A (T h)))) b
  rw [T.apply_symm_apply]

open scoped InnerProductSpace

/-- Reached physical field reads at every reset angle are those of the
ordinary rotated vector started on the exact inverse image of the cut
vacuum. The returned test carries the full field identification. -/
theorem pathResetTransport_read {c : Constants} {x : Realized c} {l : Layout} {r : ℝ}
    (R : Reset l r c) (F : Split pathMemory S x.H) (J : Split x.H pathMemory Y)
    (T : Unitary x.H x.H) (θ : Paths.Slot → ℝ) (ρ : State x.H)
    (hρ : Reduced (pullOp (pathPhysicalRotation F J D θ) ∘ J.left.pull) (pathResetStart R J) ρ)
    (A : Op x.H) :
    let y := pathPhysicalRotation (transportSplit F T) J D θ
      (J.pair (T.symm x.o) (pathPacketVector R))
    ρ.read A = ev y (J.left.pull (pullOp T A)) := by
  let U := pathPhysicalRotation F J D θ
  let W := pathResetFieldUnitary J T
  let v := J.pair x.o (pathPacketVector R)
  let v' := J.pair (T.symm x.o) (pathPacketVector R)
  let y := pathPhysicalRotation (transportSplit F T) J D θ v'
  have hv : W v' = v := by
    change pathResetFieldUnitary J T (J.pair (T.symm x.o) (pathPacketVector R)) = v
    rw [fieldTransport_pair, T.apply_symm_apply]
  have hy : U v = W y := by
    rw [← hv]
    exact pathResetTransport_rotation F J D T θ v'
  rw [hρ, Function.comp_apply, pathResetStart_read, ← fieldTransport_pull J T A]
  change ⟪v, U.symm (J.left.pull A (U v))⟫_ℂ =
    ⟪y, W.symm (J.left.pull A (W y))⟫_ℂ
  rw [← U.inner_map_map v, ← W.inner_map_map y,
    U.apply_symm_apply, W.apply_symm_apply, hy]

/-- The reached mean in any field chart is the positive spectral form on
the same joint vector. This identity also holds for an infinite mean. -/
theorem pathResetTransport_fieldMean {c : Constants} {x : Realized c} {l : Layout} {r : ℝ}
    (R : Reset l r c) (F : Split pathMemory S x.H) (J : Split x.H pathMemory Y)
    (T U : Unitary x.H x.H) (θ : Paths.Slot → ℝ)
    (ρ : State x.H)
    (hρ : Reduced (pullOp (pathPhysicalRotation F J D θ) ∘ J.left.pull) (pathResetStart R J) ρ)
    (B : Spectrum x.H) :
    let y := pathPhysicalRotation (transportSplit F T) J D θ
      (J.pair (T.symm x.o) (pathPacketVector R))
    (inFrame U ρ).mean B =
      ⨆ b : {b : ℝ // 0 < b}, ENNReal.ofReal
        (ev (pathResetFieldUnitary J (T.trans U) y) (J.left.pull (B.bounded (cost b)))).re := by
  let y := pathPhysicalRotation (transportSplit F T) J D θ
    (J.pair (T.symm x.o) (pathPacketVector R))
  let W := pathResetFieldUnitary J (T.trans U)
  change (⨆ b : {r : ℝ // 0 < r}, ENNReal.ofReal
    ((inFrame U ρ).read (B.bounded (cost b))).re) =
      (⨆ b : {r : ℝ // 0 < r}, ENNReal.ofReal (ev (W y) (J.left.pull (B.bounded (cost b)))).re)
  apply iSup_congr
  intro b
  let A := B.bounded (cost b)
  change ENNReal.ofReal ((inFrame U ρ).read A).re =
    ENNReal.ofReal (ev (W y) (J.left.pull A)).re
  have h := pathResetTransport_read D R F J T θ ρ hρ (pullOp U A)
  have hp : pullOp T (pullOp U A) = pullOp (T.trans U) A := by
    apply ContinuousLinearMap.ext
    intro v
    rfl
  rw [pushed U ρ A, h, hp, ← fieldTransport_pull J (T.trans U) A]
  congr 2
  change ⟪y, W.symm (J.left.pull A (W y))⟫_ℂ = ⟪W y, J.left.pull A (W y)⟫_ℂ
  rw [← W.inner_map_map y, W.apply_symm_apply]

/-- An upper bound on the ordinary representative of the true energy
form gives the physical inverse-scale price for the actual reached
marginal, at any angle on the same reset. -/
theorem pathResetTransport_physicalMeanBound {c : Constants} {x : Realized c}
    {l : Layout} {r L B : ℝ} (hL : 0 < L) (hB : 0 ≤ B)
    (s : Sectors x.H) (hs : x.F = s.fock c.hbar)
    (R : Reset l r c) (F : Split pathMemory S x.H) (J : Split x.H pathMemory Y)
    (T : Unitary x.H x.H) (θ : Paths.Slot → ℝ) (ρ : State x.H)
    (hρ : Reduced (pullOp (pathPhysicalRotation F J D θ) ∘ J.left.pull) (pathResetStart R J) ρ)
    (budget :
      let y := pathPhysicalRotation (transportSplit F T) J D θ
        (J.pair (T.symm x.o) (pathPacketVector R))
      let U := x.energyMap.trans (x.F.scaling L).symm
      ∀ b > (0 : ℝ), ENNReal.ofReal
        (ev (pathResetFieldUnitary J (T.trans U) y)
          (J.left.pull (x.F.energy.bounded (cost b)))).re ≤ ENNReal.ofReal B) :
    MeanBound ρ x.D.energy (B/L) := by
  apply physicalMeanBound_of_comoving s hs hL hB
  rw [pathResetTransport_fieldMean D R F J T _ θ ρ hρ]
  exact iSup_le fun b => budget b b.property

end QG.Scalar.Laboratory
