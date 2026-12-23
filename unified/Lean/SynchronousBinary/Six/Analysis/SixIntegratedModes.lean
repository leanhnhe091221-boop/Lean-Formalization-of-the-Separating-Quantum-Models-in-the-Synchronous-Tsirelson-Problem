import SynchronousBinary.Six.Analysis.SixEndpointPackets

/-! Exact integration at a fixed positive power n. The denominator is the total
length of that word. Absolute convergence across n is treated separately, and
no bound involving the number of paths is used in the perturbation. -/
noncomputable section
namespace SynchronousBinary.Six.ClockIntegral
open MeasureTheory Filter Set
open scoped Topology ComplexOrder
variable {I J : Type} [Fintype I] [Fintype J] {A : Type*} [CStarAlgebra A]

private lemma exp_additive (c x y : ℝ) : Real.exp (c*(x+y))=Real.exp (c*x)*Real.exp (c*y) := by rw [mul_add,Real.exp_add]

lemma endField_perturbed (F : Resolution I A) (a x : I → ℝ) (e h t : ℝ) :
    endField F (fun i => 1+e*a i) (fun i => h*x i) t =
      Real.exp (-t) • (endPacket F a x h).eval (fun d => Real.exp ((-e*t)*d)) := by
  change (∑ i,Complex.exp _ • F.proj i) = Real.exp (-t) • ∑ i,Real.exp ((-e*t)*a i) • cis (h*x i) • F.proj i
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [Complex.exp_add,← Complex.ofReal_exp, show -(1+e*a i)*t = -t+(-e*t)*a i by ring, Real.exp_add]
  simp only [cis,Complex.ofReal_mul,← Complex.coe_smul,smul_smul,mul_assoc]

private lemma trip_perturbed (F : Resolution I A) (E : Resolution J A) (a x : I → ℝ) (b y : J → ℝ) (e h t : ℝ) :
    roundTrip F E (fun i => 1+e*a i) (fun i => h*x i) (fun i => 1-e*b i) (fun i => h*y i) t =
    Real.exp (-2*t) • (PairPacket F E a x b y h).eval (fun d => Real.exp ((-e*t)*d)) := by
  unfold roundTrip PairPacket
  have eq : (fun i => 1-e*b i) = fun i => 1+e*(-b i) := by funext i; ring
  rw [eq,endField_perturbed,endField_perturbed,Packet.eval_mul _ _ _ (exp_additive _),smul_mul_assoc,mul_smul_comm,smul_smul,
    ← Real.exp_add, show -t + -t = -2*t by ring]

/-- The normalized-power integral as a finite-packet resolvent at ε/2. -/
theorem integrated_mode [Nontrivial A] (τ : A →ₗ[ℝ] ℝ) (F : Resolution I A) (E : Resolution J A)
    (a x : I → ℝ) (b y : J → ℝ) (e h : ℝ) (small : |e| * lengthBound a b ≤ 1) (n : ℕ) :
    let P := PairPacket F E a x b y h
    (∫ t in Ioi 0, term τ (roundTrip F E (fun i => 1+e*a i) (fun i => h*x i)
      (fun j => 1-e*b j) (fun j => h*y j)) n t) =
      (1/(2*((n:ℝ)+1)^2)) * τ ((P.average (n+1)).eval (fun d => (1+(e/2)*d)⁻¹)) := by
  let P := PairPacket F E a x b y h
  let R := P.rounds (n+1)
  let N := (n:ℝ)+1
  have hn : 0<N := by dsimp [N]; positivity
  let ℓ (i : R.Index) := 2*N+e*R.delay i
  have pos (i) : 0<ℓ i := by
    have hb := ((pair_control F E a x b y h).rounds (n+1)).2.1 i
    change |R.delay i| ≤ ((n+1:ℕ):ℝ)*lengthBound a b at hb
    push_cast at hb
    have bound : |e*R.delay i| ≤ N := by
      rw [abs_mul]; apply (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans
      calc |e| * (N*lengthBound a b) = N*(|e| *lengthBound a b) := by ring
           _ ≤ N := by simpa only [mul_one] using mul_le_mul_of_nonneg_left small hn.le
    dsimp only [ℓ]; linarith [(abs_le.mp bound).1]
  have integrand (t : ℝ) : term τ (roundTrip F E (fun i => 1+e*a i) (fun i => h*x i) (fun j => 1-e*b j) (fun j => h*y j)) n t =
      ∑ i : R.Index, Real.exp ((-ℓ i)*t)*(τ (R.op i)/N) := by
    rw [term,trip_perturbed,smul_pow,← Packet.eval_rounds _ _ (by simp) (exp_additive _),map_smul,smul_eq_mul,← Real.exp_nat_mul]
    change Real.exp (((n+1:ℕ):ℝ)*(-2*t))*τ (R.eval (fun d => Real.exp ((-e*t)*d)))/N = _
    rw [Packet.eval,map_sum, Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl; intro i _
    rw [map_smul,smul_eq_mul,←mul_assoc,← Real.exp_add,mul_div_assoc]; congr 2
    dsimp only [ℓ,N]; push_cast; ring
  simp_rw [integrand]
  rw [integral_finsetSum _ (fun i _ => (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (pos i)) 0).mul_const _)]
  simp only [integral_mul_const,integral_exp_mul_Ioi (neg_lt_zero.mpr (pos _)),mul_zero,Real.exp_zero,neg_div_neg_eq]
  change _ = (1/(2*N^2))*τ (∑ i : R.Index,(1+e/2*(((n+1:ℕ):ℝ)⁻¹*R.delay i))⁻¹ • R.op i)
  rw [map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [map_smul,smul_eq_mul]
  have den : 1+e/2*(N⁻¹*R.delay i) = ℓ i/(2*N) := by dsimp only [ℓ]; field_simp
  rw [Nat.cast_add_one]
  change (1/ℓ i)*(τ (R.op i)/N) = 1/(2*N^2)*((1+e/2*(N⁻¹*R.delay i))⁻¹*τ (R.op i))
  rw [den]; field_simp [(pos i).ne']

end SynchronousBinary.Six.ClockIntegral
