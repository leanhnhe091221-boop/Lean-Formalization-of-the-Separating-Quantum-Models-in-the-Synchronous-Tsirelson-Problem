import SynchronousBinary.Shared.Projections.POVMDirectSum
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecificLimits.Basic

/-! Convexity of the actual matrix POVM moment closure, using dyadic mixtures. -/
noncomputable section
namespace SynchronousBinary
open Filter Topology Set

theorem matrixPOVMRealizable_dyadic {ι : Type*} [Fintype ι] {x y : Moments ι}
    (hx : MatrixPOVMRealizable x) (hy : MatrixPOVMRealizable y) (n m : ℕ) (hm : m ≤ 2^n) :
    MatrixPOVMRealizable (fun i j => (m : ℝ)/2^n*x i j+(1-(m : ℝ)/2^n)*y i j) := by
  induction n generalizing m with
  | zero =>
    have hm' : m=0 ∨ m=1 := by norm_num at hm; omega
    rcases hm' with rfl | rfl
    · simpa using hy
    · simpa using hx
  | succ n ih =>
    by_cases hlow : m ≤ 2^n
    · have h := matrixPOVMRealizable_midpoint (ih m hlow) hy
      convert h using 1
      funext i j
      rw [pow_succ]
      field_simp
      ring
    · have hge : 2^n ≤ m := by omega
      have hsub : m-2^n ≤ 2^n := by rw [pow_succ] at hm; omega
      have h := matrixPOVMRealizable_midpoint (ih (m-2^n) hsub) hx
      convert h using 1
      funext i j
      rw [Nat.cast_sub hge,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
      field_simp
      ring

theorem matrixPOVMRealizable_mix_approximable {ι : Type*} [Fintype ι] {x y : Moments ι}
    (hx : MatrixPOVMRealizable x) (hy : MatrixPOVMRealizable y)
    (t : ℝ) (ht0 : 0≤t) (ht1 : t≤1) :
    MatrixPOVMApproximable (fun i j => t*x i j+(1-t)*y i j) := by
  let a (n : ℕ) := (⌊t*(2 : ℝ)^n⌋₊ : ℝ)/(2 : ℝ)^n
  have ha : Tendsto a atTop (nhds t) :=
    (tendsto_nat_floor_mul_div_atTop ht0).comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hm (n : ℕ) : ⌊t*(2 : ℝ)^n⌋₊ ≤ 2^n := by
    apply Nat.floor_le_of_le
    simpa using mul_le_mul_of_nonneg_right ht1 (by positivity : 0 ≤ (2 : ℝ)^n)
  apply isClosed_closure.mem_of_tendsto
    (show Tendsto (fun n => fun i j => a n*x i j+(1-a n)*y i j)
      atTop (nhds (fun i j => t*x i j+(1-t)*y i j)) from
      tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
        (ha.mul_const _).add ((tendsto_const_nhds.sub ha).mul_const _))
  exact Filter.Eventually.of_forall fun n => subset_closure
    (matrixPOVMRealizable_dyadic hx hy n _ (hm n))

theorem matrixPOVMApproximable_mix {ι : Type*} [Fintype ι] {x y : Moments ι}
    (hx : MatrixPOVMApproximable x) (hy : MatrixPOVMApproximable y)
    (t : ℝ) (ht0 : 0≤t) (ht1 : t≤1) :
    MatrixPOVMApproximable (fun i j => t*x i j+(1-t)*y i j) := by
  let S := {m : Moments ι | MatrixPOVMRealizable m}
  let f (p : Moments ι × Moments ι) := fun i j => t*p.1 i j+(1-t)*p.2 i j
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hxy : (x,y) ∈ closure (S ×ˢ S) := by
    rw [closure_prod_eq]
    exact ⟨hx,hy⟩
  have h := mem_closure_image hf.continuousAt hxy
  apply (closure_minimal (t := {m : Moments ι | MatrixPOVMApproximable m}) ?_
    isClosed_closure) h
  rintro _ ⟨⟨p,q⟩,⟨hp,hq⟩,rfl⟩
  exact matrixPOVMRealizable_mix_approximable hp hq t ht0 ht1

theorem matrixPOVMApproximable_convex {ι : Type*} [Fintype ι] :
    Convex ℝ {m : Moments ι | MatrixPOVMApproximable m} := by
  intro x hx y hy a b ha hb hab
  have hb' : b=1-a := by linarith
  change MatrixPOVMApproximable (fun i j => a*x i j+b*y i j)
  rw [hb']
  exact matrixPOVMApproximable_mix hx hy a ha (by linarith)

end SynchronousBinary
