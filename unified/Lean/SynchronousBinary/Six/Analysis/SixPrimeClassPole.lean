import SynchronousBinary.Six.Analysis.SixPolynomialSeries

/-! Dirichlet's nonvanishing argument for polynomial coefficient classes.
Positive logarithmic coefficients rule out cancellation of the unique pole
in the product over all characters. No zero-free region or Riemann hypothesis
for function fields is needed for *unbounded* degrees. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
noncomputable section
namespace SynchronousBinary.Six.Word.Distribution
open Polynomial
open scoped Polynomial PowerSeries ComplexOrder
variable {G : Type*} [Fintype G] [AddCommGroup G]
private abbrev denominator : ℂ[X] := 1-C 2*X
private abbrev numerator : ℂ[X] := 1-X
private abbrev point : ℂ := 2⁻¹
private lemma den_eval : denominator.eval point=0 := by norm_num [denominator,point]
private lemma den_ne : (denominator : Series)≠0 := by
  intro e; have eq := congrArg (PowerSeries.coeff 0) e; norm_num [denominator] at eq
private lemma coe_product {J : Type*} (s : Finset J) (p : J → ℂ[X]) : ((∏ j∈s,p j : ℂ[X]):Series)=∏ j∈s,(p j:Series) :=
  map_prod (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) ..

/-- A multiplicative-class counting series, together with its degree-weighted
prime-power series. All the hypotheses are identities of formal series. -/
structure EulerLaw (G : Type*) [Fintype G] [AddCommGroup G] where
  L : AddChar G ℂ → Series
  weights : ℕ → G → ℕ
  P : AddChar G ℂ → ℂ[X]
  start : ∀ χ,PowerSeries.constantCoeff (L χ)=1
  principal : (denominator:Series)*L 0=numerator
  finite : ∀ χ,χ≠0 → (P χ:Series)=L χ
  factor : ∀ χ,deriv (L χ)=L χ*coefficients weights χ
  hit : ∃ n,0<weights n 0

namespace EulerLaw
variable (A : EulerLaw G)
private noncomputable def others (G : Type*) [Fintype G] [AddCommGroup G] : Finset (AddChar G ℂ) := by classical exact Finset.univ.erase 0
private lemma other_mem (χ : AddChar G ℂ) : χ∈others G ↔ χ≠0 := by classical simp [others]

/-- All nonprincipal counting polynomials are nonzero at 1/2. -/
theorem nonvanishing {χ : AddChar G ℂ} (ne : χ≠0) : (A.P χ).eval point≠0 := by
  classical
  let s := others G; let H := ∏ j∈s,A.P j; let B := ∑ j,coefficients A.weights j; let F := ∏ j,A.L j
  have sumB : B=PowerSeries.C (Fintype.card G:ℂ)*channel A.weights 0 := by simpa [B] using fourier_select A.weights (0:G)
  have cB (n) : coeff n B=(Fintype.card G:ℂ)*(A.weights n 0:ℂ) := by rw [sumB,coeff,PowerSeries.coeff_C_mul,channel,PowerSeries.coeff_mk]
  have pos (n) : 0≤coeff n B := by rw [cB]; exact_mod_cast Nat.zero_le _
  obtain ⟨k,hk⟩ := A.hit
  have hp : 0<coeff k B := by rw [cB]; exact_mod_cast Nat.mul_pos Fintype.card_pos hk
  have infinite := infinite_of_positive_log F B (by rw [coeff,PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [F,A.start]) (log_product A.L _ A.factor Finset.univ) pos ⟨k,hp⟩
  have eq : (denominator:Series)*F=((numerator*H:ℂ[X]):Series) := by
    change _*(∏ j,A.L j)=_; rw [←Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ 0),←mul_assoc,A.principal,Polynomial.coe_mul]; congr 1
    rw [coe_product]; exact Finset.prod_congr rfl (fun i hi=>(A.finite i ((other_mem i).mp hi)).symm)
  intro z
  have zh : H.eval point=0 := by rw [eval_prod]; exact Finset.prod_eq_zero ((other_mem χ).mpr ne) z
  have dvd : denominator ∣ X-C point := ⟨C (-point),by
    change X-C point=(1-C 2*X)*C (-point)
    rw [sub_mul,one_mul,mul_comm (C 2) X,mul_assoc,←map_mul,show (2:ℂ)*(-point)= -1 by norm_num [point],map_neg,map_neg,map_one]; ring⟩
  obtain ⟨Q,dQ⟩ := dvd.trans (dvd_iff_isRoot.mpr (show (numerator*H).eval point=0 by rw [eval_mul,zh,mul_zero]))
  rw [dQ,Polynomial.coe_mul] at eq
  exact infinite Q (mul_left_cancel₀ den_ne eq).symm

private lemma principal_weight : (denominator:Series)*(numerator:Series)*coefficients A.weights 0=1 := by
  have e := congrArg deriv A.principal
  change PowerSeries.derivative ℂ ((denominator:Series)*A.L 0)=PowerSeries.derivative ℂ (numerator:Series) at e
  rw [Derivation.leibniz,PowerSeries.derivative_coe,PowerSeries.derivative_coe,show PowerSeries.derivative ℂ (A.L 0)=_ from A.factor 0] at e
  have dn : numerator.derivative= -1 := by simp [numerator]
  have dd : denominator.derivative= -2 := by simp [denominator,map_ofNat]
  rw [dn,dd] at e
  change (denominator:Series)*(A.L 0*coefficients A.weights 0)+A.L 0*(((-2:ℂ[X])):Series)=((-1:ℂ[X]):Series) at e
  have two : ((-2:ℂ[X]):Series)= -2 := (Polynomial.coeToPowerSeries.ringHom (R := ℂ)).map_neg 2 |>.trans (congrArg Neg.neg (map_ofNat _ _))
  have one : ((-1:ℂ[X]):Series)= -1 := by norm_cast
  rw [two,one,←mul_assoc,A.principal] at e
  have linear : (2:Series)*(numerator:Series)-(denominator:Series)=1 := by simp only [numerator,denominator,Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_mul,Polynomial.coe_X,Polynomial.coe_C]; rw [show PowerSeries.C (2:ℂ)=(2:Series) from map_ofNat _ _]; ring
  linear_combination (denominator:Series)*e+2*A.principal+linear

/-- Divergence of the colored prime-power series at the binary pole. -/
theorem nonsummable_channel (g : G) : ¬ Summable (fun n=>‖coeff n (channel A.weights g)*point^n‖) := by
  classical
  let s := others G; let H := ∏ χ∈s,A.P χ; let h (χ : AddChar G ℂ) := ∏ j∈s.erase χ,A.P j
  let D := denominator*numerator
  let R := H+D*∑ χ∈s,C (χ (-g))*h χ*(A.P χ).derivative
  have prod (i : AddChar G ℂ) (hi : i∈s) : H=A.P i*h i := (Finset.mul_prod_erase s A.P hi).symm
  have side (i : AddChar G ℂ) (hi : i∈s) : (H:Series)*coefficients A.weights i=((h i*(A.P i).derivative:ℂ[X]):Series) := by
    rw [prod i hi,Polynomial.coe_mul,mul_comm ((A.P i):Series),mul_assoc,A.finite i ((other_mem i).mp hi),←A.factor,←A.finite i ((other_mem i).mp hi),deriv,PowerSeries.derivative_coe,Polynomial.coe_mul]
  have eq : ((D*H*C (Fintype.card G:ℂ):ℂ[X]):Series)*channel A.weights g=(R:Series) := by
    rw [Polynomial.coe_mul,Polynomial.coe_C,mul_assoc,←fourier_select,←Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0),mul_add]
    change _ + (↑(D*H):Series)*(∑ i∈s,_)=_
    have main : (↑(D*H):Series)*(PowerSeries.C ((0:AddChar G ℂ) (-g))*coefficients A.weights 0)=(H:Series) := by
      simp only [AddChar.zero_apply,map_one,one_mul,Polynomial.coe_mul,D]; calc _ = (denominator:Series)*numerator*coefficients A.weights 0*(H:Series) := by ring
                                                                          _ = _ := by rw [A.principal_weight,one_mul]
    rw [main,Finset.mul_sum]; change (H:Series)+_=((H+D*_:ℂ[X]):Series); rw [Polynomial.coe_add]; apply congrArg ((H:Series)+·)
    have co (p : ℂ[X]) : ((D*p:ℂ[X]):Series)=(D:Series)*Polynomial.coeToPowerSeries.ringHom p := Polynomial.coe_mul D p
    conv_rhs => rw [co]
    rw [map_sum,Finset.mul_sum]; apply Finset.sum_congr rfl; intro i hi
    change ((D*H:ℂ[X]):Series)*(PowerSeries.C (i (-g))*coefficients A.weights i)=(D:Series)*((C (i (-g))*h i*(A.P i).derivative:ℂ[X]):Series)
    rw [Polynomial.coe_mul D H]; calc _ = (D:Series)*PowerSeries.C (i (-g))*((H:Series)*coefficients A.weights i) := by ring
                                     _ = _ := by rw [side i hi]; simp only [Polynomial.coe_mul,Polynomial.coe_C]; ring
  intro hs
  have val := congrArg (fun f : Series=>sumAt f point) eq
  change sumAt _ point=sumAt _ point at val; rw [sumAt_poly_mul _ _ _ hs,sumAt_poly] at val
  have zeroD : D.eval point=0 := by rw [show D=denominator*numerator from rfl,eval_mul,den_eval,zero_mul]
  have nz : H.eval point≠0 := by rw [eval_prod]; exact Finset.prod_ne_zero_iff.mpr fun i hi=>A.nonvanishing ((other_mem i).mp hi)
  apply nz; simpa only [R,eval_add,eval_mul,zeroD,zero_mul,add_zero,eq_comm] using val

end EulerLaw
end SynchronousBinary.Six.Word.Distribution
