import QG.Scalar.Scattering.LateTime.Groups.LateGroupInsertion
import QG.Scalar.Scattering.LateTime.Angles.LateAngularPassPrice
import QG.Scalar.Scattering.LateTime.Angles.LateAngularPrices

/-! Apply the row comparison on the exact physical lift. Only the
bounded angular operator sees the part removed by the incident trim. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass ActiveBands

set_option synthInstance.maxHeartbeats 140000

set_option maxHeartbeats 950000 in
theorem LateAngularPrices.pass {c : Constants} {x : Realized c} (P : Packets x)
    {A : CollisionData} {d : Data} {m l n : ℕ} {S : Set (KernelRS (2+m) (2+l))}
    (h : LateAngularPrices c n S) (hs : ∀ k, block d A c k (2+m) (2+l) ∈ S) :
    LateAngularPass P A d m l n := by
  intro B hB H hsum i j
  let M := ∑' k, (H k).price
  have hM : 0 ≤ M := tsum_nonneg fun k => (H k).nonneg
  have hnorm (k : ℕ) : ‖(H k).angular i j‖ ≤ M :=
    ((H k).angular_norm i j).trans (hsum.le_tsum k (fun u _ => (H u).nonneg))
  refine ⟨⟨M,hM,hnorm⟩,?_⟩
  obtain ⟨e,he,a,b,hrow⟩ := h
  obtain ⟨r,htrim⟩ := late_angular_trim c m l n
  intro F hF
  let E := min F (min (e/2) (gateActiveCap c B n))
  have hE : 0 < E := lt_min hF (lt_min (half_pos he) (gateActiveCap_pos hB n))
  have hEe : E < e := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self he)
  have hcap : E ≤ gateActiveCap c B n := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨E,hE,?_⟩
  intro p k
  obtain ⟨q,hq⟩ := late_angular_pass_price hM c.quantum a b r p k
  refine ⟨q,?_⟩
  intro z
  obtain ⟨s₀,h₀⟩ := hq z
  refine ⟨s₀,?_⟩
  intro N hN
  have hτ := late_group_power (b:=p+k+1) (by omega)
  have hε := (late_group_power (b:=8) (by decide)).comp hτ
  filter_upwards [h₀ N hN,hτ.eventually htrim,hε.eventually hrow,Ioc_mem_nhdsGT one_pos]
    with s hprice hcut hstep hpos t ht o u hu
  have hD : 0 ≤ (s^p)⁻¹ := by positivity [hpos.1]
  have hL : 0 ≤ |t| * s^s₀ := by positivity [hpos.1]
  obtain ⟨α,hα,η,hη,hfast,herr,hsize,hlip⟩ := hprice t ht
  obtain ⟨π,hπ,f,hf,hu⟩ := hu
  obtain ⟨v,g,huv,hg,hr,hcase,hv⟩ := hcut hD hL hπ hf hu
  have hL' := add_nonneg hL (mul_nonneg hD (inv_nonneg.mpr
    (pow_nonneg (pow_nonneg hpos.1.le (p+k+1)) r)))
  obtain ⟨w,hw,y,hy,hout⟩ := hstep α hα η hη hEe hD hL' hπ hg hr hcase hfast _ (hs o) i j
  let T := (H o).angular i j
  have hvw : T v = w := Lp.ext (((H o).angular_row
    (measurable_lowerClock_block d A c o _ _ (by omega) (by omega) i j)
    hcap hL' hg hv).trans hw.symm)
  refine ⟨y,?_,(LateGroupSum.linear c l n).mono hout (min_le_left _ _) hsize hlip⟩
  refine (norm_sub_le_norm_sub_add_norm_sub (T u) (T v) y).trans
    ((add_le_add ?_ (hvw.symm ▸ hy)).trans herr)
  rw [← T.map_sub]
  exact (T.le_opNorm _).trans (mul_le_mul (hnorm o) huv (norm_nonneg _) hM)

end QG.Scalar.Scattering
