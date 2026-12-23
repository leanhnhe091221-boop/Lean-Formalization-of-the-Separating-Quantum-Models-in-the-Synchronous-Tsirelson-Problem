import SynchronousBinary.Six.Clocks.SixWordLayers
import Mathlib.RingTheory.Localization.FractionRing

/-! The leading jet of the reciprocal lift is a multiplicative invariant. For a
fixed degree, its first k coefficients recover the top k input coefficients by
an invertible triangular system with ones on the diagonal. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Word
open Polynomial Finset
open scoped Polynomial Classical
variable {K : Type*} [Field K]

lemma twist_mul (p q : K[X]) (n m : ℕ) (hp : p.natDegree≤n) (hq : q.natDegree≤m) : twist (n+m) (p*q)=twist n p*twist m q := by
  let F := FractionRing K[X]; let ρ := algebraMap K[X] F; let ι := ρ.comp (C : K →+* K[X])
  let z := ρ X
  have inj : Function.Injective ρ := IsFractionRing.injective K[X] F
  have nz : z≠0 := fun h=>X_ne_zero (inj (h.trans (map_zero ρ).symm))
  have zy : z^2+1=z*(z+z⁻¹) := by rw [mul_add,mul_inv_cancel₀ nz,sq]
  have eval (s : K[X]) : ρ s=s.eval₂ ι z := by simpa only [eval₂_C_X] using hom_eval₂ s C ρ X
  apply inj; rw [map_mul,eval,eval,eval,twist_eval ι z _ zy n p hp,twist_eval ι z _ zy m q hq,twist_eval ι z _ zy _ _ (natDegree_mul_le.trans (Nat.add_le_add hp hq)),eval₂_mul,pow_add]; ring

lemma twist_prefix {p q : K[X]} {n l : ℕ} (le : l≤n) (H : ∀ k≤l,(twist n p).coeff k=(twist n q).coeff k) : ∀ k≤l,p.coeff (n-k)=q.coeff (n-k) := by
  intro k; induction k using Nat.strong_induction_on with | h k ih =>
  intro kl
  let T (i : ℕ) (v : K) := C v*X^(n-i)*(X^2+1)^i
  have row (s : K[X]) : (twist n s).coeff k=∑ i∈range (n+1),(T i (s.coeff i)).coeff k := finsetSum_coeff ..
  have w (i : ℕ) (v : K) : (T i v).coeff k=v*(if n-i≤k then ((X^2+1 : K[X])^i).coeff (k-(n-i)) else 0) := by
    dsimp only [T]; rw [mul_assoc,coeff_C_mul,mul_comm (X^(n-i)),coeff_mul_X_pow']
  have diag (s : K[X]) : (T (n-k) (s.coeff (n-k))).coeff k=s.coeff (n-k) := by
    rw [w,show n-(n-k)=k by omega,if_pos le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero]; simp
  have m : n-k∈range (n+1) := mem_range.mpr (by omega)
  have omitOne : ∑ i∈(range (n+1)).erase (n-k),(T i (p.coeff i)).coeff k=∑ i∈(range (n+1)).erase (n-k),(T i (q.coeff i)).coeff k := by
    apply sum_congr rfl; intro i hi
    obtain ⟨ne,mem⟩ := mem_erase.mp hi; have il := mem_range.mp mem
    by_cases lt : n-i<k
    · have eq := ih (n-i) lt (by omega); rw [show n-(n-i)=i by omega] at eq; rw [eq]
    · rw [w,w,if_neg (by omega),mul_zero,mul_zero]
  have eq := H k kl; rw [row,row,←sum_erase_add _ _ m,←sum_erase_add _ _ m,omitOne,diag,diag] at eq
  exact add_left_cancel eq

end SynchronousBinary.Six.Word
