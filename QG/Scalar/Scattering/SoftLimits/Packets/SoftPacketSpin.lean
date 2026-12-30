import QG.Scalar.Scattering.AnnularFrames.CellAnnularCartesianCarrier
import QG.Scalar.Scattering.Radial.FockRadialAssembly
import QG.Scalar.Scattering.SoftLimits.Packets.SoftFormedPair

/-! Individual spin components on the invariant three-body packet space. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Scattering

open ScalarModel

open private packet_ac_volume from QG.Scalar.Scattering.AnnularFrames.CellAnnularCartesianCarrier

/-- Transport a Cartesian spin component to the invariant packet measure. -/
def softPacketSpin (c : Constants) (v : Sector 3) (j : Spins 3) :
    Lp ℂ 2 (occupationPacketMeasure 1) :=
  AnnularFrame.cartesianPacketLp c 1 (Recognition.sqRep volume (fun k => cartesian c v k j))

theorem softPacketSpin_ae (c : Constants) {v : Sector 3}
    (hv : ∀ i, MemLp (fun k => cartesian c v k i) 2 volume) (j : Spins 3) :
    ⇑(softPacketSpin c v j) =ᵐ[occupationPacketMeasure 1] fun p => v p j := by
  let f := Recognition.sqRep volume (fun k => cartesian c v k j)
  change ⇑(AnnularFrame.cartesianPacketLp c 1 f) =ᵐ[occupationPacketMeasure 1] _
  refine (AnnularFrame.ae_cartesianPacketLp (n := 1) c f).trans ?_
  have hPull := (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell 3))
    (inv_ne_zero c.quantum.ne')).ae (Recognition.sqCoe (hv j))
  filter_upwards [hPull.filter_mono (packet_ac_volume 1).ae_le, ae_invariant_cartesian c 1 v]
    with p hp hInvariant
  change (jac c p : ℂ) • f (c.hbar⁻¹ • p) = v p j
  have hEval : f (c.hbar⁻¹ • p) = cartesian c v (c.hbar⁻¹ • p) j := hp
  rw [hEval]
  exact congrFun hInvariant j

theorem softPacketSpin_read (c : Constants) {u v : Sector 3}
    (hu : ∀ i, MemLp (fun k => cartesian c u k i) 2 volume)
    (hv : ∀ i, MemLp (fun k => cartesian c v k i) 2 volume) :
    softRead u v = ∑ j, ⟪softPacketSpin c u j, softPacketSpin c v j⟫_ℂ := by
  have hInt (j : Spins 3) :
      Integrable (fun k => conj (cartesian c u k j) * cartesian c v k j) volume :=
    (hu j).star.integrable_mul (hv j)
  rw [softRead, (softBand_pairing_exact c u v).1, sectorInner,
    integral_finsetSum _ (fun j _ => hInt j)]
  apply Finset.sum_congr rfl
  intro j _
  simp only [softPacketSpin, LinearIsometryEquiv.inner_map_map, Recognition.sqInner (hu j) (hv j)]

/-- Convergence in the Cartesian sector norm implies convergence of each
invariant spin component in the packet L² norm. -/
theorem softPacketSpin_tendsto (c : Constants) {v : ℕ → Sector 3} {u : Sector 3}
    (hv : ∀ᶠ n in atTop, ∀ i, MemLp (fun k => cartesian c (v n) k i) 2 volume)
    (hu : ∀ i, MemLp (fun k => cartesian c u k i) 2 volume)
    (hlim : Tendsto (fun n => normSector (cartesian c (v n - u))) atTop (𝓝 0))
    (j : Spins 3) : Tendsto (fun n => softPacketSpin c (v n) j) atTop (𝓝 (softPacketSpin c u j)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [hv] with n hn
  have hSub (i : Spins 3) :
      (fun k => cartesian c (v n - u) k i) =
        (fun k => cartesian c (v n) k i) - (fun k => cartesian c u k i) := by
    funext k
    simp only [cartesian, Pi.sub_apply, sub_div]
  have hMem (i : Spins 3) : MemLp (fun k => cartesian c (v n - u) k i) 2 volume :=
    hSub i ▸ (hn i).sub (hu i)
  have hDist : dist (softPacketSpin c (v n) j) (softPacketSpin c u j) =
      ‖Recognition.sqRep volume (fun k => cartesian c (v n - u) k j)‖ := by
    rw [softPacketSpin, softPacketSpin, (AnnularFrame.cartesianPacketLp c 1).dist_map,
      dist_eq_norm, hSub j, Recognition.sqSub (hn j) (hu j)]
  rw [hDist, normSector, sectorInner_diag_re]
  apply Real.le_sqrt_of_sq_le
  rw [Recognition.sqNorm (hMem j),
    integral_finsetSum _ (fun i _ => Recognition.sqInt (hMem i))]
  exact Finset.single_le_sum (f := fun i : Spins 3 => ∫ k, ‖cartesian c (v n - u) k i‖ ^ 2)
    (fun i _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ j)

end QG.Scalar.Scattering
