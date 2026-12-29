import SynchronousBinary.Tsirelson.TiltMirror

/-! A finite-dimensional obstruction to the two tilted tests. On the orbit
of the state under the commutant, each positive sign space injects into its
negative sign space. The two cross constraints give the reverse inclusions
between tests. Equal finite dimensions would force the signs to cancel. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 130000
namespace SynchronousBinary.Tsirelson.Binary
open GrowthAnalysis QuantumCorrelations CommutingStrategy
open scoped TensorProduct ComplexOrder InnerProductSpace
variable {ι : Type}
namespace Tilt
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open Module
variable (A U Z W : Bool → Op H) (x : H)

structure PairTest : Prop where
  test : ∀ i, Test (A i) (U i) (Z i) (W i)
  cross : ∀ i j, Commute (A i) (Z j) ∧ Commute (A i) (W j) ∧
    Commute (U i) (Z j) ∧ Commute (U i) (W j)

def Success : Prop :=
  (∀ i, Perfect (A i) (U i) (Z i) (W i) x) ∧
  (∀ i, eval x ((1-A i)*(1-Z (!i))) = 0) ∧
  eval x (A false + A true) ≠ 0

def Remote (T : Op H) : Prop := ∀ i, Commute (A i) T ∧ Commute (U i) T

def orbit : Submodule ℂ H where
  carrier := {y | ∃ T, Remote A U T ∧ y = T x}
  zero_mem' := ⟨0, fun i => ⟨Commute.zero_right _,Commute.zero_right _⟩, rfl⟩
  add_mem' := by
    rintro _ _ ⟨T,hT,rfl⟩ ⟨S,hS,rfl⟩
    exact ⟨T+S,fun i => ⟨(hT i).1.add_right (hS i).1,(hT i).2.add_right (hS i).2⟩,rfl⟩
  smul_mem' := by
    rintro z _ ⟨T,hT,rfl⟩
    exact ⟨z • T, fun i => ⟨(hT i).1.smul_right z,(hT i).2.smul_right z⟩,rfl⟩

def high (i : Bool) : Submodule ℂ H :=
  orbit A U x ⊓ LinearMap.ker ((1-A i).toLinearMap)
def low (i : Bool) : Submodule ℂ H :=
  orbit A U x ⊓ LinearMap.ker ((1+A i).toLinearMap)

section
variable {A U Z W x}

omit [CompleteSpace H] in
lemma mem_high {y : H} {i : Bool} :
    y ∈ high A U x i ↔ y ∈ orbit A U x ∧ A i y = y := by
  change y ∈ orbit A U x ∧ y - A i y = 0 ↔ _
  rw [sub_eq_zero,eq_comm (a := y)]

omit [CompleteSpace H] in
lemma mem_low {y : H} {i : Bool} :
    y ∈ low A U x i ↔ y ∈ orbit A U x ∧ A i y = -y := by
  change y ∈ orbit A U x ∧ y + A i y = 0 ↔ _
  rw [add_comm y,add_eq_zero_iff_eq_neg]

variable (h : PairTest A U Z W) (s : Success A U Z W x)
include h s

lemma high_in_low (i : Bool) {y : H} (hy : y ∈ high A U x i) : U i y ∈ low A U x i := by
  obtain ⟨⟨T,hT,rfl⟩,he⟩ := mem_high.mp hy
  have hp := s.1 i
  have ht := h.test i
  apply mem_low.mpr
  constructor
  · refine ⟨T * mirror (Z i) (W i),?_,?_⟩
    · intro j
      obtain ⟨ha,hb,hc,hd⟩ := h.cross j i
      exact ⟨(hT j).1.mul_right (mirror_comm ha hb),(hT j).2.mul_right (mirror_comm hc hd)⟩
    rw [exchange (hT i).2,ht.mirror_eq hp]
    rfl
  · calc
      A i (U i (T x)) = T (A i (U i x)) := by rw [exchange (hT i).2,exchange (hT i).1]
      _ = -(U i (A i (T x))) := by
        rw [ht.flip hp,map_neg,exchange (hT i).1,exchange (hT i).2]
      _ = _ := by rw [he]

lemma across_low (i : Bool) : low A U x i ≤ high A U x (!i) := by
  have hn := zero_product (h.test (!i)).a (h.test i).z (h.cross (!i) i).1
    ((h.test i).twice (s.1 i)) (by simpa only [Bool.not_not] using s.2.1 (!i))
  have hn' : A (!i) (x - A i x) = x - A i x := by
    change (x - Z i x) - A (!i) (x-Z i x) = 0 at hn
    rw [← (s.1 i).1] at hn
    exact (sub_eq_zero.mp hn).symm
  intro y hy
  obtain ⟨ho,he⟩ := mem_low.mp hy
  refine mem_high.mpr ⟨ho,?_⟩
  obtain ⟨T,hT,rfl⟩ := ho
  have hz := congrArg T hn'
  rw [← exchange (hT (!i)).1,map_sub,← exchange (hT i).1,he,sub_neg_eq_add,map_add] at hz
  apply smul_right_injective _ (show (2:ℝ) ≠ 0 by norm_num)
  simpa only [two_smul] using hz

lemma flip_rank [FiniteDimensional ℂ H] (i : Bool) :
    finrank ℂ (high A U x i) ≤ finrank ℂ (low A U x i) := by
  let f : high A U x i →ₗ[ℂ] low A U x i :=
    ((U i).toLinearMap.comp (high A U x i).subtype).codRestrict _
      (fun y => high_in_low h s i y.property)
  apply LinearMap.finrank_le_finrank_of_injective (f := f)
  intro y z he
  have he' : U i y.val = U i z.val := congrArg Subtype.val he
  exact Subtype.ext (by rw [← (h.test i).u.twice y.val,he',(h.test i).u.twice])

theorem impossible [FiniteDimensional ℂ H] : False := by
  have eq : low A U x true = high A U x false := by
    apply Submodule.eq_of_le_of_finrank_le (across_low h s true)
    exact (flip_rank h s false).trans ((Submodule.finrank_mono (across_low h s false)).trans
      (flip_rank h s true))
  have hx : x ∈ orbit A U x :=
    ⟨1,fun _ => ⟨Commute.one_right _,Commute.one_right _⟩,rfl⟩
  have hA : A false x ∈ orbit A U x :=
    ⟨Z false,fun i => ⟨(h.cross i false).1,(h.cross i false).2.2.1⟩,(s.1 false).1⟩
  have hp : x + A false x ∈ high A U x false :=
    mem_high.mpr ⟨(orbit A U x).add_mem hx hA, by rw [map_add,(h.test false).a.twice,add_comm]⟩
  have hm : x - A false x ∈ low A U x false :=
    mem_low.mpr ⟨(orbit A U x).sub_mem hx hA, by rw [map_sub,(h.test false).a.twice,neg_sub]⟩
  rw [← eq] at hp
  have e₁ := (mem_low.mp hp).2
  have e₂ : A true (x-A false x) = x-A false x :=
    (mem_high.mp (across_low h s false hm)).2
  have he : A true x = -A false x := by
    apply smul_right_injective _ (show (2:ℝ) ≠ 0 by norm_num)
    dsimp only
    rw [two_smul,two_smul]
    calc
      _ = A true (x + A false x) + A true (x-A false x) := by rw [map_add,map_sub]; abel
      _ = _ := by rw [e₁,e₂]; abel
  apply s.2.2
  rw [eval_eq,add_apply,he,add_neg_cancel,inner_zero_right,Complex.zero_re]

end
end Tilt
end SynchronousBinary.Tsirelson.Binary
