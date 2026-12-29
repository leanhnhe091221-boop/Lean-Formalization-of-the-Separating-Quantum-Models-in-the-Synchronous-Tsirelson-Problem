import SynchronousBinary.Tsirelson.RestrictedIteration
import SynchronousBinary.Tsirelson.RestrictedAmplification
import SynchronousBinary.Tsirelson.RestrictedFactor

/-! Closure of the restricted model under finite amplifications and
further tracial ultraproducts. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Restricted
open Filter VonNeumannFactor
open scoped ComplexOrder Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 170000

universe u
variable {X Y Z : Space.{u}}

theorem InClass.of_map (h : InClass X Y) (f : Maps Z Y) : InClass X Z := by
  obtain ⟨k,hk,U,hU,g⟩ := h
  exact ⟨k,hk,U,hU,f.trans g⟩

theorem InClass.amp (h : InClass X Y) (l : ℕ) (hl : 0 < l) : InClass X (Y.amp l hl) := by
  obtain ⟨k,hk,U,hU,g⟩ := h
  refine ⟨fun n => l*k n,fun n => Nat.mul_pos hl (hk n),U,hU,?_⟩
  exact ((g.amp l hl).trans (amp_product _ U l hl hU)).trans
    (maps_product (fun n => X.flatten_amp (k n) (hk n) l hl) U hU)

theorem InClass.ultraproduct {A : ℕ → Space.{u}} (h : ∀ i, InClass X (A i))
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) : InClass X (product A U) := by
  unfold InClass at h
  choose k hk V hV g using h
  refine ⟨fun n => k n.unpair.1 n.unpair.2,fun n => hk n.unpair.1 n.unpair.2,
    Iterated.flatU V U, Iterated.flatU_free V U hU,?_⟩
  exact (maps_product g U hU).trans
    (Iterated.flatten (fun i j => X.amp (k i j) (hk i j)) V U hV hU)

theorem InClass.amplifications (X : Space) (k : ℕ) (hk : 0 < k) : InClass X (X.amp k hk) := by
  let Y := X.amp k hk
  exact ⟨fun _ => k,fun _ => hk,hyperfilter ℕ,Nat.hyperfilter_le_atTop,
    (mk _ (hyperfilter ℕ)).comp (constant Y),constant_trace Y _⟩

theorem Maps.into_amp (X : Space) (k : ℕ) (hk : 0 < k) : Maps X (X.amp k hk) := by
  let D : X.Alg →⋆ₐ[ℂ] Amplify.Block k X.Alg :=
    { Matrix.scalarAlgHom (Fin k) ℂ with
      map_star' := by
        intro a
        change Matrix.scalar (Fin k) (star a) = star (Matrix.scalar (Fin k) a)
        simp [Matrix.star_eq_conjTranspose,Matrix.scalar_apply] }
  refine ⟨(X.matrixEquiv k hk).toStarAlgHom.comp D,fun a => ?_⟩
  change (X.amp k hk).tr (X.matrixEquiv k hk (Matrix.scalar (Fin k) a)) = _
  rw [Space.matrix_trace]
  simp only [Matrix.scalar_apply,Matrix.diagonal_apply_eq,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast hk.ne')

theorem InClass.refl (X : Space) : InClass X X :=
  (InClass.amplifications X 1 zero_lt_one).of_map (Maps.into_amp X _ _)

theorem InClass.test (h : InClass X Y) {m : ℕ} (ht : AmplificationTest X.tr m) : Y.Test m := by
  obtain ⟨k,hk,U,hU,g⟩ := h
  exact g.test ((test_iff_amplificationTest X m).mpr ht k hk U hU)

theorem InClass.amplificationTest (h : InClass X Y) {m : ℕ} (ht : AmplificationTest X.tr m) :
    AmplificationTest Y.tr m :=
  (Y.test_iff m).mpr (fun l hl => (h.amp l hl).test ht)

theorem InClass.factor_extension (h : InClass X Y) (hf : IsFactor X.M) :
    ∃ Z : Space.{u}, InClass X Z ∧ IsFactor Z.M ∧ (∀ a, Z.tr (star a*a) = 0 → a = 0) ∧
      VonNeumannProjection.NormalOnPositive Z.M Z.tr ∧ Maps Y Z := by
  obtain ⟨k,hk,U,hU,g⟩ := h
  exact ⟨_,⟨k,hk,U,hU,Maps.refl _⟩,amplification_product_factor X hf k hk U hU,
    faithful _ _,normal _ _,g⟩

end SynchronousBinary.Tsirelson.Restricted
