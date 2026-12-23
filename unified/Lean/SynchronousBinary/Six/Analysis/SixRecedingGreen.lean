import SynchronousBinary.Six.Geometry.SixDeterminantPerturbation

/-! All fixed-position Green blocks converge in operator norm with an error
depending only on scalar boundary distances and the finite label counts.
The determinant perturbation is uniform even for a changing sequence of
coefficient algebras. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Path.BlockTrace
open Finset Matrix Real Filter Set LogTrace WallRemoval Dispersion
open scoped Real Topology CStarAlgebra ComplexOrder Ring Classical
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {K : Type} [Fintype K] [DecidableEq K] [Nonempty K]

lemma amp_bound (τ : A →L[ℝ] ℝ) (ht : ∀ b,|τ b|≤‖b‖) (x : Block K A) : |amp τ K x|≤(Fintype.card K:ℝ)*‖x‖ := by
  change |∑ i,τ (x i i)|≤_
  calc _ ≤ ∑ i,|τ (x i i)| := Finset.abs_sum_le_sum_abs _ _
       _ ≤ ∑ _ : K,‖x‖ := sum_le_sum (fun i _=>(ht _).trans CStarMatrix.norm_entry_le_norm)
       _ = _ := by simp

open CStarMatrix WithCStarModule in
lemma norm_block_le (M : Block K A) : ‖M‖≤∑ j,∑ i,‖M i j‖ := by
  rw [CStarMatrix.norm_def]; apply (CStarMatrix.toCLM M).opNorm_le_bound (by positivity); intro v
  simp only [toCLM_apply_eq_sum,Finset.sum_mul]; apply (pi_norm_le_sum_norm _).trans; gcongr with i _
  apply (norm_sum_le _ _).trans; gcongr with j _; apply (norm_mul_le ..).trans; rw [mul_comm]; gcongr; exact norm_apply_le_norm v j

variable {I : K→Type} [∀ k,Fintype (I k)]
def relativeRows (z : ℂ) (F : ∀ k,Resolution (I k) A) (offset : ∀ k,I k→ℤ) : Matrix K K A :=
  fun k l=>∑ i,∑ j,green z (offset k i-offset l j) • ((F k).proj i*(F l).proj j)

def edgeError {m : ℕ} (z : ℂ) (y : ℝ) (j : Fin m) := y⁻¹*‖(z⁻¹-z)⁻¹‖*(‖z‖^(j.val+1)+‖z‖^(m-j.val))
def rowBound {m : ℕ} (z : ℂ) (y : ℝ) (site : ∀ k,I k→Fin m) := ∑ l : K,∑ k : K,∑ _ : I k,∑ j : I l,edgeError z y (site l j)

lemma rows_bound {m : ℕ} {θ y : ℝ} (hy : 0<y) (z : ℂ) (nz : z≠0) (small : ‖z‖<1) (disp : z+z⁻¹=(2*cos θ:ℝ)+(y:ℂ)*Complex.I)
    (F : ∀ k,Resolution (I k) A) (site : ∀ k,I k→Fin m) (offset : ∀ k,I k→ℤ) (origin : ℤ) (coords : ∀ k i,((site k i).val:ℤ)=origin+offset k i) :
    ‖block (rowProduct (inverse m θ y) F site)-block (relativeRows z F offset)‖≤rowBound z y site := by
  have gc : rowProduct (kernel m z) F site=relativeRows z F offset := by
    apply Matrix.ext; intro k l; simp [rowProduct,relativeRows,kernel,coords]
  rw [←gc]; apply (norm_block_le _).trans; apply sum_le_sum; intro l _; apply sum_le_sum; intro k _
  change ‖rowProduct (inverse m θ y) F site k l-rowProduct (kernel m z) F site k l‖≤_; apply (row_error ..).trans
  apply sum_le_sum; intro i _; apply sum_le_sum; intro j _; exact interior_error hy z nz small disp _ _

lemma rowBound_zero {m : ℕ→ℕ} (site : ∀ n k,I k→Fin (m n)) {z : ℂ} (small : ‖z‖<1) (y : ℝ)
    (L : ∀ k i,Tendsto (fun n=>(site n k i).val+1) atTop atTop) (R : ∀ k i,Tendsto (fun n=>m n-(site n k i).val) atTop atTop) :
    Tendsto (fun n=>rowBound z y (site n)) atTop (𝓝 0) := by
  have pow := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg z) small
  have e (l) (j : I l) : Tendsto (fun n=>edgeError z y (site n l j)) atTop (𝓝 0) := by simpa only [Function.comp_def,edgeError,zero_add,mul_zero] using ((pow.comp (L l j)).add (pow.comp (R l j))).const_mul (y⁻¹*‖(z⁻¹-z)⁻¹‖)
  have e' (l k : K) (i : I k) := tendsto_finsetSum univ (fun (j : I l) _=>e l j)
  have e'' (l k : K) := tendsto_finsetSum univ (fun (i : I k) _=>e' l k i)
  have e''' (l : K) := tendsto_finsetSum univ (fun k _=>e'' l k)
  simpa only [sum_const_zero,rowBound] using tendsto_finsetSum univ (fun l _=>e''' l)

end SynchronousBinary.Six.Path.BlockTrace
