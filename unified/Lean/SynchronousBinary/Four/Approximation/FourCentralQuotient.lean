import SynchronousBinary.Four.Approximation.FourUniversalGenerators
import SynchronousBinary.Four.Approximation.FourWordSpan
import SynchronousBinary.Four.Approximation.FourFiltration

/-! Quotienting the equal-weight algebra by its genuine central sum. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.FourGraded

section Principal
variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

def principalSpace (s : A) : Submodule K A := LinearMap.range (LinearMap.mulLeft K s)

theorem principalSpace_mul_left (s : A) (hs : ∀ a, Commute s a) (p q : A)
    (hq : q ∈ principalSpace (K := K) s) : p*q ∈ principalSpace (K := K) s := by
  obtain ⟨r,rfl⟩ := hq
  refine ⟨p*r,?_⟩
  change s*(p*r)=p*(s*r)
  rw [← mul_assoc,(hs p).eq,mul_assoc]

theorem principalSpace_mul_right (s : A) (p q : A)
    (hp : p ∈ principalSpace (K := K) s) : p*q ∈ principalSpace (K := K) s := by
  obtain ⟨r,rfl⟩ := hp
  exact ⟨r*q,mul_assoc s r q |>.symm⟩

def principalIdeal (s : A) (hs : ∀ a, Commute s a) : TwoSidedIdeal A :=
  TwoSidedIdeal.mk' (principalSpace (K := K) s)
    (Submodule.zero_mem _) (fun hp hq => Submodule.add_mem _ hp hq)
    (fun hp => Submodule.neg_mem _ hp)
    (fun {p q} hq => principalSpace_mul_left s hs p q hq)
    (fun {p q} hp => principalSpace_mul_right s p q hp)

abbrev CentralQuotient (s : A) (hs : ∀ a, Commute s a) :=
  (principalIdeal (K := K) s hs).ringCon.Quotient

def centralMap (s : A) (hs : ∀ a, Commute s a) : A →ₐ[K] CentralQuotient (K := K) s hs :=
  (principalIdeal (K := K) s hs).ringCon.mkₐ K

@[simp] theorem centralMap_eq_zero (s : A) (hs : ∀ a, Commute s a) (x : A) :
    centralMap (K := K) s hs x = 0 ↔ ∃ y, s*y=x := by
  change ((x : (principalIdeal (K := K) s hs).ringCon.Quotient) =
    ((0 : A) : (principalIdeal (K := K) s hs).ringCon.Quotient)) ↔ _
  rw [RingCon.eq]
  change x-0 ∈ principalSpace (K := K) s ↔ _
  rw [sub_zero]
  rfl

@[simp] theorem centralMap_self (s : A) (hs : ∀ a, Commute s a) :
    centralMap (K := K) s hs s=0 :=
  (centralMap_eq_zero s hs s).mpr ⟨1,mul_one s⟩

end Principal

variable {K : Type*} [Field K]

abbrev ZeroSumAlgebra (K : Type*) [Field K] :=
  CentralQuotient (K := K) (centralSum (K := K)) centralSum_commute

def zeroSumMap : QuadraticAlgebra (equalCoefficients K) →ₐ[K] ZeroSumAlgebra K :=
  centralMap (centralSum (K := K)) centralSum_commute

def zeroSumGenerator (i : Fin 4) : ZeroSumAlgebra K :=
  zeroSumMap (generator (equalCoefficients K) i)

theorem zeroSumGenerator_square (i : Fin 4) :
    zeroSumGenerator (K := K) i * zeroSumGenerator i=0 := by
  rw [zeroSumGenerator,← map_mul,generator_square,map_zero]

theorem zeroSumGenerator_sum :
    zeroSumGenerator (K := K) 0 + zeroSumGenerator 1 + zeroSumGenerator 2 + zeroSumGenerator 3 = 0 := by
  have h := centralMap_self (K := K) (centralSum (K := K)) centralSum_commute
  change zeroSumMap (centralSum (K := K))=0 at h
  simpa [centralSum,map_sum,Fin.sum_univ_succ,zeroSumGenerator,add_assoc] using h

theorem zeroSumGenerator_word (w : List (Fin 4)) :
    FourWordSpan.wordValue (zeroSumGenerator (K := K)) w =
      zeroSumMap (project (equalCoefficients K) (letterWord K w)) := by
  rw [← generator_word]
  simp only [FourWordSpan.wordValue,map_list_prod,List.map_map]
  rfl

def zeroSumDegree (k : ℕ) : Submodule K (ZeroSumAlgebra K) :=
  (universalDegree (equalCoefficients K) k).map zeroSumMap.toLinearMap

theorem zeroSumDegree_le_words (k : ℕ) :
    zeroSumDegree (K := K) k ≤ FourWordSpan.wordSpace (K := K) zeroSumGenerator k := by
  unfold zeroSumDegree universalDegree
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨w,hw,rfl⟩
  change zeroSumMap (project (equalCoefficients K) (letterWord K w)) ∈
    FourWordSpan.wordSpace (K := K) (zeroSumGenerator (K := K)) k
  rw [← zeroSumGenerator_word]
  exact Submodule.subset_span ⟨w,hw.le,rfl⟩

theorem zeroSumDegree_finrank_le (k : ℕ) :
    Module.finrank K (zeroSumDegree (K := K) k) ≤ 8*(k+1)^2 := by
  apply (Submodule.finrank_mono (zeroSumDegree_le_words (K := K) k)).trans
  have he : (zeroSumGenerator (K := K)) =
      ![zeroSumGenerator 0,zeroSumGenerator 1,zeroSumGenerator 2,zeroSumGenerator 3] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact FourWordSpan.four_wordSpace_finrank_le _ _ _ _
    (zeroSumGenerator_square 0) (zeroSumGenerator_square 1)
    (zeroSumGenerator_square 2) (zeroSumGenerator_square 3) zeroSumGenerator_sum k

end SynchronousBinary.FourGraded
