import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Tactic.Ring

/-! First derivatives of algebraic functions along a line. A fixed
ultrafilter over the punctured neighborhoods lets us work in a field
while still recovering both the value and derivative of every smooth
representative. No analyticity of the chosen root functions is required. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.AppendixA.Branch
open Filter Topology
set_option maxHeartbeats 650000

abbrev U := Ultrafilter.of (𝓝[≠] (0 : ℝ))
abbrev G := Germ (U : Filter ℝ) ℝ

def scalar : ℝ →+* G where
  toFun := Germ.const
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

instance : CharZero G where
  cast_injective m n h := by
    apply Nat.cast_injective (R := ℝ)
    apply scalar.injective
    simpa only [map_natCast] using h

theorem ultra_le : (U : Filter ℝ) ≤ 𝓝 (0:ℝ) := (Ultrafilter.of_le _).trans nhdsWithin_le_nhds

def Jet (z : G) (a b : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, (f : G) = z ∧ f 0 = a ∧ HasDerivAt f b 0

namespace Jet
variable {z w : G} {a b c d : ℝ}

theorem of_deriv {f : ℝ → ℝ} (h : HasDerivAt f b 0) : Jet f (f 0) b :=
  ⟨f,rfl,rfl,h⟩

theorem unique (h : Jet z a b) (h' : Jet z c d) : a = c ∧ b = d := by
  obtain ⟨f,hf,rfl,hd⟩ := h
  obtain ⟨g,hg,rfl,he⟩ := h'
  have hfg := Germ.coe_eq.mp (hf.trans hg.symm)
  have h0 : f 0 = g 0 := tendsto_nhds_unique_of_eventuallyEq
    (hd.continuousAt.tendsto.mono_left ultra_le)
    (he.continuousAt.tendsto.mono_left ultra_le) hfg
  refine ⟨h0,tendsto_nhds_unique_of_eventuallyEq
    ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left (Ultrafilter.of_le _))
    ((hasDerivAt_iff_tendsto_slope.mp he).mono_left (Ultrafilter.of_le _)) ?_⟩
  exact hfg.mono fun t ht => by simp only [slope_def_field,h0,ht]

theorem const (a : ℝ) : Jet (scalar a) a 0 := of_deriv (hasDerivAt_const 0 a)

theorem zero : Jet 0 0 0 := by simpa using const 0

theorem one : Jet 1 1 0 := by simpa using const 1

theorem add (h : Jet z a b) (h' : Jet w c d) : Jet (z+w) (a+c) (b+d) := by
  obtain ⟨f,rfl,rfl,hf⟩ := h
  obtain ⟨g,rfl,rfl,hg⟩ := h'
  exact of_deriv (hf.add hg)

theorem mul (h : Jet z a b) (h' : Jet w c d) : Jet (z*w) (a*c) (b*c+a*d) := by
  obtain ⟨f,rfl,rfl,hf⟩ := h
  obtain ⟨g,rfl,rfl,hg⟩ := h'
  exact of_deriv (hf.mul hg)

theorem flat_div (h : Jet z a 0) (h' : Jet w c 0) (hc : c ≠ 0) :
    Jet (z/w) (a/c) 0 := by
  obtain ⟨f,rfl,rfl,hf⟩ := h
  obtain ⟨g,rfl,rfl,hg⟩ := h'
  have hd := hf.div hg hc
  rw [zero_mul,mul_zero,sub_zero,zero_div] at hd
  exact of_deriv hd

theorem flat_eval {ι : Type} {y : ι → G} {u : ι → ℝ} (hy : ∀ i, Jet (y i) (u i) 0)
    (p : MvPolynomial ι ℚ) : Jet (MvPolynomial.aeval y p) (MvPolynomial.aeval u p) 0 := by
  induction p using MvPolynomial.induction_on with
  | C q => simpa using const (q : ℝ)
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (hy i)

theorem independent {ι : Type} {y : ι → G} {u : ι → ℝ} (hy : ∀ i, Jet (y i) (u i) 0)
    (hi : AlgebraicIndependent ℚ u) : AlgebraicIndependent ℚ y := by
  apply algebraicIndependent_iff.mpr
  intro p hp
  have h := flat_eval hy p
  rw [hp] at h
  exact algebraicIndependent_iff.mp hi _ (h.unique zero).1

theorem flat_field {ι : Type} {y : ι → G} {u : ι → ℝ} (hy : ∀ i, Jet (y i) (u i) 0)
    (hi : AlgebraicIndependent ℚ u) (v : IntermediateField.adjoin ℚ (Set.range y)) :
    ∃ c, Jet (v : G) c 0 := by
  obtain ⟨p,q,hq⟩ := (IntermediateField.mem_adjoin_range_iff ℚ y v).mp v.property
  rw [hq]
  by_cases hq' : q = 0
  · rw [hq',map_zero,div_zero]; exact ⟨_,zero⟩
  exact ⟨_,(flat_eval hy p).flat_div (flat_eval hy q)
    (fun he => hq' (algebraicIndependent_iff.mp hi q he))⟩

end Jet
end SynchronousBinary.Tsirelson.AppendixA.Branch
