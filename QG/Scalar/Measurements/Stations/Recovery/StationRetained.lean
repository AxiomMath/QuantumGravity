import QG.Scalar.BlackHoles.Records.Memory.Inverse
import QG.Scalar.Measurements.Stations.Readout.ReaderCollect
import QG.Scalar.Measurements.Stations.Recovery.StationCheckedProduct
import QG.Witness.WeakOperators

/-! Stock insertion and amplification on the actual station splits. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Recognition QG.Witness QG.Scalar.Records
open private station_split_left_mul from QG.Scalar.Measurements.Stations.Recovery.StationCheckedProduct

set_option autoImplicit false

variable {F H K L A R J O : Hilbert}

/-- Insert a unit stock column on the right of a physical split. -/
def stationStockInsert (S : Split H K L) (z : K.E) (hz : ‖z‖ = 1) : Iso H L where
  toLinearMap := (pairWith S z).toLinearMap
  norm_map' v := by
    change ‖S.pair v z‖ = ‖v‖
    rw [pairNorm, hz, mul_one]

/-- The installed fresh pull with pure stock is determined on all operators. -/
theorem stationFresh_stock_pull (S : Split H K L) (stock : State K)
    (Φ : Pull H L) (hFresh : Fresh S stock Φ) (z : K.E) (hz : ‖z‖ = 1)
    (hStock : ∀ B, stock.read B = ev z B) (B : Op L) :
    Φ B = isometry (stationStockInsert S z hz) B := by
  let V := stationStockInsert S z hz
  let Q : Op K := outer z z
  have hQ : stock.read Q = 1 := by
    rw [hStock, ev, show Q z = z from by
      change (outer z z) z = z
      rw [outer, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hz]
      simp]
    rw [inner_self_eq_norm_sq_to_K, hz]
    simp
  have hP : S.right.pull Q = projector V := right_outer S z z
  have hΦ (X : Op H) : Φ (S.left.pull X * projector V) = X := by
    rw [← hP, hFresh.2, hQ, one_smul]
  obtain ⟨C, hC⟩ := hFresh.1
  apply operatorReadExt
  intro ρ
  obtain ⟨τ, hτ⟩ := channelState C ρ
  have hτV : τ.read (projector V) = 1 := by
    rw [← hτ, ← hC, ← one_mul (projector V), ← S.left.total, hΦ, readOne]
  rw [hC, hτ, ← hΦ (isometry V B), hC, hτ]
  apply tsum_congr
  intro n
  obtain ⟨v, hv⟩ := vec_mem_range_of_read_projector V τ hτV n
  rw [← hv]
  have hFix : projector V (V v) = V v := by
    change V (V.toContinuousLinearMap.adjoint (V v)) = V v
    rw [adjointIso]
  rw [mul_apply_eq_comp, hFix]
  change ⟪V v, B (V v)⟫_ℂ = ⟪V v, S.left.pull (isometry V B) (S.pair v z)⟫_ℂ
  rw [S.first]
  change ⟪V v, B (V v)⟫_ℂ = ⟪V v, V (isometry V B v)⟫_ℂ
  rw [V.inner_map_map]
  exact (sandwichEntry V.toContinuousLinearMap B v v).symm

/-- Adding the fresh stock on the writer carrier preserves the full
product pullback after regrouping, including the old writer equipment. -/
theorem stationStockInsert_regroup (writer : Split F O H) (reader : Split F K L)
    (incoming : Split H K J) (run : Split L O J)
    (regroup : ∀ v u a, incoming.pair (writer.pair v u) a = run.pair (reader.pair v a) u)
    (z : K.E) (hz : ‖z‖ = 1) (B : Op L) (E : Op O) :
    isometry (stationStockInsert incoming z hz) (run.left.pull B * run.right.pull E) =
      writer.left.pull (isometry (stationStockInsert reader z hz) B) * writer.right.pull E := by
  apply onTotal (pairTotal writer)
  rintro ⟨v,u⟩
  apply eqByTotal (pairTotal writer)
  rintro ⟨v',u'⟩
  change ⟪writer.pair v' u', sandwich (pairWith incoming z)
    (run.left.pull B * run.right.pull E) (writer.pair v u)⟫_ℂ = _
  rw [sandwichEntry]
  change ⟪incoming.pair (writer.pair v' u') z,
    (run.left.pull B * run.right.pull E) (incoming.pair (writer.pair v u) z)⟫_ℂ = _
  rw [regroup, regroup, mul_apply_eq_comp, run.second, run.first, run.inner, mul_apply_eq_comp,
    writer.second, writer.first, writer.inner]
  rw [show isometry (stationStockInsert reader z hz) B = sandwich (pairWith reader z) B from rfl,
    sandwichEntry]
  rfl

/-- The pilot's single Kraus operator acts on the field factor only. -/
theorem stationOneKraus_split (S : Split H K L) (A X : Op H) (Y : Op K) :
    oneKraus (S.left.pull A) (S.left.pull X * S.right.pull Y) =
      S.left.pull (oneKraus A X) * S.right.pull Y := by
  change (S.left.pull A).adjoint * ((S.left.pull X * S.right.pull Y) * S.left.pull A) =
    S.left.pull (A.adjoint * (X * A)) * S.right.pull Y
  rw [← pullAdjoint, (split_commute S A Y).symm.right_comm,
    ← mul_assoc, ← station_split_left_mul, ← station_split_left_mul]

theorem stationLeftKraus_complete {ι : Type} [Fintype ι] (S : Split H K L) (A : ι → Op H)
    (hA : (∑ i, (A i).adjoint * A i) = 1) :
    (∑ i, (S.left.pull (A i)).adjoint * S.left.pull (A i)) = 1 := by
  simp_rw [← pullAdjoint, ← station_split_left_mul]
  rw [← map_sum, hA, S.left.total]

/-- Insert the public record in its given register, retaining both
other factors. The pulled observable is the literal record block. -/
theorem stationRetained_record {ι : Type} [Fintype ι] (record : Split (Register ι) K A)
    (before : Split K R J) (raw : Split A R O) (r : ι) :
    ∃ C : Channel J O, ∀ (B : Op A) (Z : Op R),
      C.pull (raw.left.pull B * raw.right.pull Z) =
        before.left.pull (readerBlockRead record B r) * before.right.pull Z := by
  obtain ⟨V, hV⟩ := station_product_isometry before raw (readerRecordInsert record r)
  exact ⟨inclusionChannel V, fun B Z => (station_inclusion_pull V _).trans (hV.2.2.2 B Z)⟩

/-- Apply the actual reader unitary on its joint field and equipment,
with the previous writer equipment as spectator. -/
theorem stationRetained_rotation (run : Split H R J) (U : Unitary H H) :
    ∃ C : Channel J J, ∀ (X : Op H) (Y : Op R),
      C.pull (run.left.pull X * run.right.pull Y) =
        run.left.pull (pullOp U X) * run.right.pull Y := by
  obtain ⟨V, hV⟩ := station_product_isometry run run U.toLinearIsometry
  refine ⟨inclusionChannel V, fun X Y => ?_⟩
  rw [station_inclusion_pull, hV.2.2.2, ← station_inclusion_pull, ← Witness.rotation, rotationPull]
  rfl

end QG.Scalar.Measurements.Stations
