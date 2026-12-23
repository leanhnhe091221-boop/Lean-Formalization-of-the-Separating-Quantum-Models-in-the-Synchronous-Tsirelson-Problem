import SynchronousBinary.Eight.Clocks.MatchedClockPairColumns
import SynchronousBinary.Eight.Clocks.ClockOrbitReturn
import SynchronousBinary.Eight.Clocks.ClockCycleClosure
import SynchronousBinary.Eight.Clocks.ClockReturnColumns

/-! Both projection pairs and the sixth projection have full scalar column
expansions in the same raw-moment clock orbit; the return projection closes
and the preceding digit vanishes, without assuming trivial return holonomy. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.ProjectionDifference
open scoped ComplexOrder CStarAlgebra
open VonNeumannOrder VonNeumannFactor
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [Fintype I] [DecidableEq I]

theorem matched_clock_second_pair_columns (M : VonNeumannAlgebra H) (hfactor : IsFactor M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (hf : ∀ a, τ (star a*a)=0 → a=0) (hτ : τ 1=1)
    (P : Fin 6 → M.toStarSubalgebra) (hP : ∀ i, IsStarProjection (P i))
    (x : I → ℝ) (π : I ≃ I) (e : I → Bool) (r : ℝ) (hr : 1<r)
    (hx : ∀ i, 0<x i) (hx1 : ∀ i, x i≤1) (hlevels : Function.Injective x)
    (hrec : ∀ i, x (π.symm i)=2*x i-r*(if e i then 1 else 0))
    (i₀ : I) (h₀ : x i₀=1)
    (hcycle : Function.Injective (fun n : Fin (Fintype.card I) => (π.symm^(n:ℕ)) i₀))
    (hmatch : ∀ i j, τ (P i*P j)=ClockScalar.trace
      (ClockScalar.allSix x π e i₀ i*ClockScalar.allSix x π e i₀ j)) :
    let A₀ := (P 0-P 1)⁺
    let X := (P 2-P 3)⁺
    let Y := (P 0-P 1)⁻
    let E := support M A₀
    let F := support M Y
    ∃ V₀ V₁ U L : M.toStarSubalgebra,
      star V₀*V₀=E ∧ V₀*star V₀=F ∧ V₀*A₀*star V₀=Y ∧
      star V₁*V₁=E ∧ V₁*star V₁=F ∧ V₁*X*star V₁=Y ∧
      U=star V₀*V₁+(1-E) ∧ star U*U=1 ∧ U*star U=1 ∧
      IsStarProjection L ∧ L≤E ∧ A₀*L=L ∧ τ L=1/(2*Fintype.card I:ℂ) ∧
      P 1=pairColumn E A₀ V₀*star (pairColumn E A₀ V₀) ∧
      P 3=pairColumn E X V₁*star (pairColumn E X V₁) ∧
      P 5=pairColumn E X V₁*P 4*star (pairColumn E X V₁)+V₀*L*star V₀ ∧
      let Q := fun n : Fin (Fintype.card I) => U^(n:ℕ)*L*star (U^(n:ℕ))
      (∀ n, IsStarProjection (Q n) ∧ Q n≤E ∧
        A₀*Q n=x ((π.symm^(n:ℕ)) i₀) • Q n ∧
        P 4*Q n=(if e ((π.symm^(n:ℕ)) i₀) then Q n else 0) ∧
        τ (Q n)=1/(2*Fintype.card I:ℂ)) ∧
      (∀ i j, i≠j → Q i*Q j=0) ∧ (∑ n, Q n)=E ∧ E+F=1 ∧
      A₀=∑ n : Fin (Fintype.card I), x ((π.symm^(n:ℕ)) i₀) • Q n ∧
      P 4=(∑ n : Fin (Fintype.card I), if e ((π.symm^(n:ℕ)) i₀) then Q n else 0) ∧
      let z : Fin (Fintype.card I) → ℝ := fun i => x ((π.symm^(i:ℕ)) i₀)
      P 0=∑ i, (Real.sqrt ((1+z i)/2) • Q i+Real.sqrt ((1-z i)/2) • (V₀*Q i))*
        star (Real.sqrt ((1+z i)/2) • Q i+Real.sqrt ((1-z i)/2) • (V₀*Q i)) ∧
      P 1=∑ i, (Real.sqrt ((1-z i)/2) • Q i+Real.sqrt ((1+z i)/2) • (V₀*Q i))*
        star (Real.sqrt ((1-z i)/2) • Q i+Real.sqrt ((1+z i)/2) • (V₀*Q i)) ∧
      let t : Fin (Fintype.card I) → ℝ := fun i => x ((π.symm^((i:ℕ)+1)) i₀)
      P 2=∑ i, (Real.sqrt ((1+t i)/2) • Q i+Real.sqrt ((1-t i)/2) • (V₁*Q i))*
        star (Real.sqrt ((1+t i)/2) • Q i+Real.sqrt ((1-t i)/2) • (V₁*Q i)) ∧
      P 3=∑ i, (Real.sqrt ((1-t i)/2) • Q i+Real.sqrt ((1+t i)/2) • (V₁*Q i))*
        star (Real.sqrt ((1-t i)/2) • Q i+Real.sqrt ((1+t i)/2) • (V₁*Q i)) ∧
      P 5=(∑ i : Fin (Fintype.card I), if e ((π.symm^(i:ℕ)) i₀) then
        (Real.sqrt ((1-t i)/2) • Q i+Real.sqrt ((1+t i)/2) • (V₁*Q i))*
        star (Real.sqrt ((1-t i)/2) • Q i+Real.sqrt ((1+t i)/2) • (V₁*Q i)) else 0)+
          V₀*L*star V₀ ∧
      V₀*U=V₁ ∧ U^Fintype.card I*L*star (U^Fintype.card I)=L ∧
      (π.symm^Fintype.card I) i₀=i₀ ∧
      e ((π.symm^(Fintype.card I-1)) i₀)=false ∧
      ∀ n : Fin (Fintype.card I), (n:ℕ)+1=Fintype.card I →
        let C := Real.sqrt ((1+t n)/2) • Q n+Real.sqrt ((1-t n)/2) • (V₁*Q n)
        let D := Real.sqrt ((1-t n)/2) • Q n+Real.sqrt ((1+t n)/2) • (V₁*Q n)
        C*star C=Q n ∧ D*star D=V₀*L*star V₀ ∧
          (if e ((π.symm^(n:ℕ)) i₀) then D*star D else 0)=0 := by
  letI : Nonempty I := ⟨i₀⟩
  let A₀ := (P 0-P 1)⁺
  let X := (P 2-P 3)⁺
  let Y := (P 0-P 1)⁻
  let E := support M A₀
  let F := support M Y
  obtain ⟨V₀,V₁,U,L,hi₀,hf₀,hY₀,hi₁,hf₁,hY₁,hU,hUi,hUf,hL,hLE,hAL,htL,hq₀,hq₁,hZ,
      hQ,horth,hsum,hEFone,hAexp,hBexp,hp₀,hp₁⟩ := matched_clock_pair_columns M hfactor τ htr hf hτ
        P hP x π e r hr hx hx1 hlevels hrec i₀ h₀ hcycle hmatch
  obtain ⟨_,hXE,hBE,hc,hrecA,_⟩ := matched_clock_transition M hfactor τ htr hf
    P hP x π e r hr (fun i => (hx i).le) hx1 hrec i₀ h₀ hmatch
  change X=(2:ℝ) • A₀-r • P 4 at hrecA
  change V₁*X*star V₁=Y at hY₁
  let Q := fun i : Fin (Fintype.card I) => U^(i:ℕ)*L*star (U^(i:ℕ))
  let xn := fun n : ℕ => x ((π.symm^n) i₀)
  have hscalar (n : ℕ) : xn (n+1)=2*xn n-r*(if e ((π.symm^n) i₀) then 1 else 0) := by
    dsimp [xn]
    rw [pow_succ',Equiv.Perm.mul_apply]
    exact hrec _
  have hE : IsStarProjection E := support_isProjection M A₀
  have hX : 0≤X := CFC.posPart_nonneg _
  have hEX : E*X=X := (hE.mul_right_and_mul_left_of_nonneg_of_le hX hXE).2
  have hXE' : X*E=X := (hE.mul_right_and_mul_left_of_nonneg_of_le hX hXE).1
  have hXQ (i : Fin (Fintype.card I)) : X*Q i=xn ((i:ℕ)+1) • Q i := by
    have hAQ : A₀*Q i=xn (i:ℕ) • Q i := (hQ i).2.2.1
    have hBQ : P 4*Q i=(if e ((π.symm^(i:ℕ)) i₀) then Q i else 0) := (hQ i).2.2.2.1
    rw [hrecA,sub_mul,smul_mul_assoc,smul_mul_assoc,hAQ,hBQ,hscalar]
    dsimp [xn]
    split_ifs <;> module
  have hXexp : X=∑ i : Fin (Fintype.card I), xn ((i:ℕ)+1) • Q i := by
    calc
      X=X*E := hXE'.symm
      _=X*(∑ i, Q i) := by rw [hsum]
      _=_ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => hXQ i)
  obtain ⟨_,_,_,hSE,_,hCE,_⟩ := column_roots E X hE hX hXE
  have hJE : pairColumn E X V₁*E=pairColumn E X V₁ := by
    dsimp [pairColumn]
    rw [smul_mul_assoc,add_mul,hSE,mul_assoc,hCE]
  have hneg : (P 2-P 3)⁻=Y := by
    let P₅ : Fin 5 → M.toStarSubalgebra := fun i => P i.castSucc
    have hm₅ (i j : Fin 5) : τ (P₅ i*P₅ j)=ClockScalar.trace
        (ClockScalar.firstFive x π e i*ClockScalar.firstFive x π e j) := by
      simpa only [P₅,ClockScalar.allSix_castSucc] using hmatch i.castSucc j.castSucc
    exact (matched_clock_common M τ htr hf P₅ (fun i => hP i.castSucc) x π e r
      (lt_trans zero_lt_one hr) (fun i => (hx i).le) hx1 hrec hm₅).1.symm
  have hpq : P 2-P 3=X-V₁*X*star V₁ := by
    rw [hY₁,←hneg]
    exact (CFC.posPart_sub_negPart (P 2-P 3) ((hP 2).isSelfAdjoint.sub (hP 3).isSelfAdjoint)).symm
  have hpair := pair_spectral_columns (P 2) (P 3) E X V₁ hE hX hXE Q
    (fun i => (hQ i).1) (fun i => (hQ i).2.1) (fun i => xn ((i:ℕ)+1))
    (fun i => (hx _).le) (fun i => hx1 _) hXQ hsum hXexp hJE hq₁ hpq
  have hJQ (i : Fin (Fintype.card I)) := pair_column_on_eigenprojection E X V₁ (Q i)
    hE hX hXE (hQ i).1 (hQ i).2.1 (xn ((i:ℕ)+1)) (hx _).le (hx1 _) (hXQ i)
  have hZexp : P 5=(∑ i : Fin (Fintype.card I), if e ((π.symm^(i:ℕ)) i₀) then
      (Real.sqrt ((1-xn ((i:ℕ)+1))/2) • Q i+Real.sqrt ((1+xn ((i:ℕ)+1))/2) • (V₁*Q i))*
      star (Real.sqrt ((1-xn ((i:ℕ)+1))/2) • Q i+Real.sqrt ((1+xn ((i:ℕ)+1))/2) • (V₁*Q i))
      else 0)+V₀*L*star V₀ := by
    rw [hZ,hBexp,Finset.mul_sum,Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    split_ifs with he
    · change pairColumn E X V₁*Q i*star (pairColumn E X V₁)=_
      rw [←hJQ]
      rw [star_mul,(hQ i).1.isSelfAdjoint.star_eq]
      symm
      calc
        _=pairColumn E X V₁*(Q i*Q i)*star (pairColumn E X V₁) := by noncomm_ring
        _=_ := by rw [(hQ i).1.isIdempotentElem.eq]
    · simp
  have hEA : E*A₀=A₀ := support_mul M A₀
  have hUE : Commute U E := by
    rw [hU]
    exact (pair_transition_unitary E F A₀ X Y V₀ V₁ hE
      (CFC.posPart_nonneg _).isSelfAdjoint hX.isSelfAdjoint hEA hEX
      hi₀ hf₀ hi₁ hf₁ hY₀ hY₁).2.2.1
  have hreturn := ClockDynamics.unitary_orbit_return (Fintype.card I) E U L hUf hUE hsum
  have hperiod := ClockDynamics.full_orbit_period π.symm i₀ hcycle
  have hend : xn (Fintype.card I)=1 := by dsimp [xn]; rw [hperiod,h₀]
  have hlast : e ((π.symm^(Fintype.card I-1)) i₀)=false := by
    apply clock_endpoint_predecessor r (xn (Fintype.card I-1)) _ hr (hx1 _)
    rw [←hscalar,Nat.sub_add_cancel Fintype.card_pos,hend]
  have hV := ClockDynamics.transition_column E F U V₀ V₁ hE hi₀ hf₀ hi₁ hf₁ hU
  refine ⟨V₀,V₁,U,L,hi₀,hf₀,hY₀,hi₁,hf₁,hY₁,hU,hUi,hUf,hL,hLE,hAL,htL,hq₀,hq₁,hZ,
    hQ,horth,hsum,hEFone,hAexp,hBexp,hp₀,hp₁,hpair.1,hpair.2,hZexp,
    hV,hreturn,hperiod,hlast,?_⟩
  intro n hn
  have ht : x ((π.symm^((n:ℕ)+1)) i₀)=1 := by rw [hn,hperiod,h₀]
  have he : e ((π.symm^(n:ℕ)) i₀)=false := by
    have hnv : (n:ℕ)=Fintype.card I-1 := by omega
    rw [hnv]
    exact hlast
  dsimp only
  rw [ht]
  have hret : U^((n:ℕ)+1)*L*star (U^((n:ℕ)+1))=L := by rw [hn]; exact hreturn
  obtain ⟨hp,hq⟩ := ClockDynamics.endpoint_return_columns (n:ℕ) U L V₀ V₁ (hQ n).1 hV hret
  exact ⟨hp,hq,by simp only [he,Bool.false_eq_true,ite_false]⟩

end SynchronousBinary.ProjectionDifference
