import SynchronousBinary.Six.Analysis.SixEndpointPackets

/-! At zero phase the first two averaged length moments coincide, under the
trace, with those of A−B. In the second moment the operator words AB and BA
are kept distinct until cyclicity is used. -/
noncomputable section
namespace SynchronousBinary.Six.ClockIntegral
open scoped CStarAlgebra ComplexOrder
variable {A : Type*} [CStarAlgebra A] {I J : Type} [Fintype I] [Fintype J]

namespace Packet
lemma concat_zero (P Q : Packet A) : (P.concat Q).moment 0 = P.moment 0*Q.moment 0 := by
  norm_num [moment_concat,Finset.sum_range_succ]
lemma concat_one (P Q : Packet A) : (P.concat Q).moment 1 = P.moment 0*Q.moment 1+P.moment 1*Q.moment 0 := by
  norm_num [moment_concat, Finset.sum_range_succ]
lemma concat_two (P Q : Packet A) : (P.concat Q).moment 2 = P.moment 0*Q.moment 2+(2:ℝ) • (P.moment 1*Q.moment 1)+P.moment 2*Q.moment 0 := by
  norm_num [moment_concat,Finset.sum_range_succ,Nat.choose,two_smul]

lemma rounds_zero (P : Packet A) (n : ℕ) : (P.rounds n).moment 0 = P.moment 0 ^ n := by
  induction n with
  | zero => change (∑ _ : Unit, (0:ℝ)^0 • (1:A)) = _; simp
  | succ n ih => rw [rounds,concat_zero,ih,pow_succ]

lemma rounds_one (P : Packet A) (hP : P.moment 0=1) (n : ℕ) : (P.rounds n).moment 1 = (n:ℝ) • P.moment 1 := by
  induction n with
  | zero => change (∑ _ : Unit,(0:ℝ)^1 • (1:A)) = _; simp
  | succ n ih => rw [rounds,concat_one,rounds_zero,hP,one_pow,one_mul,mul_one,ih,Nat.cast_add_one,add_smul,one_smul,add_comm]

lemma rounds_two_trace (τ : A →ₗ[ℝ] ℝ) (P : Packet A) (hP : P.moment 0=1)
    (h2 : τ (P.moment 2) = τ ((P.moment 1)^2)) (n : ℕ) : τ ((P.rounds n).moment 2) = (n:ℝ)^2*τ ((P.moment 1)^2) := by
  induction n with
  | zero => change τ (∑ _ : Unit,(0:ℝ)^2 • (1:A)) = _; simp
  | succ n ih => rw [rounds,concat_two,rounds_zero,hP,one_pow,one_mul,mul_one,rounds_one P hP,
      smul_mul_assoc,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,← sq,h2,ih,Nat.cast_add_one]; ring
end Packet

lemma pvmField_sq (F : Resolution I A) (a : I → ℝ) : pvmField F (fun i => a i ^ 2) = (pvmField F a)^2 := by
  have eq (v : I → ℝ) : pvmField F v = diagonalField F (fun i => (v i : ℂ)) := by
    change (∑ i,v i • F.proj i) = ∑ i,(v i : ℂ) • F.proj i
    simp only [Complex.coe_smul]
  rw [eq,eq,← map_pow]; congr 1; funext i; simp

lemma layer_zero_phase (F : Resolution I A) (a x : I → ℝ) (k : ℕ) :
    (endPacket F a x 0).moment k = pvmField F (fun i => a i ^ k) := by
  change (∑ i,(a i)^k • (cis (0*x i) • F.proj i)) = _; simp only [zero_mul,cis_zero,one_smul,pvmField]

/-- The zeroth phase mode is the product of the two endpoint phase unitaries. -/
lemma averaged_phase (F : Resolution I A) (E : Resolution J A) (a x : I → ℝ) (b y : J → ℝ) (h : ℝ) (n : ℕ) :
    ((PairPacket F E a x b y h).average n).moment 0 = (diagonalField F (fun i => cis (h*x i))*diagonalField E (fun j => cis (h*y j)))^n := by
  simp only [Packet.average,Packet.moment_dilate,pow_zero,one_smul,Packet.rounds_zero,PairPacket,Packet.concat_zero,endPacket_moment,one_mul]

lemma averaged_length_moments (τ : A →ₗ[ℝ] ℝ) (tr : ∀ z w, τ (z*w)=τ (w*z))
    (F : Resolution I A) (E : Resolution J A) (a x : I → ℝ) (b y : J → ℝ) {n : ℕ} (hn : 0 < n) :
    let P := (PairPacket F E a x b y 0).average n
    let D := pvmField F a-pvmField E b
    P.moment 1 = D ∧ τ (P.moment 2) = τ (D^2) := by
  let P := PairPacket F E a x b y 0
  let D := pvmField F a-pvmField E b
  have zero (H : Resolution I A) (v w : I → ℝ) : (endPacket H v w 0).moment 0 = 1 := by
    rw [layer_zero_phase,pvmField]; simpa only [pow_zero,one_smul] using H.total
  have zF := zero F a x
  have zE : (endPacket E (fun i => -b i) y 0).moment 0 = 1 := by rw [layer_zero_phase,pvmField]; simpa only [pow_zero,one_smul] using E.total
  have p0 : P.moment 0=1 := by change ((_ : Packet A).concat _).moment 0=1; rw [Packet.concat_zero,zF,zE,one_mul]
  have e1 : (endPacket E (fun i => -b i) y 0).moment 1 = -(pvmField E b) := by
    simp only [layer_zero_phase,pow_one,pvmField,neg_smul,Finset.sum_neg_distrib]
  have p1 : P.moment 1=D := by
    change ((_ : Packet A).concat _).moment 1 = _
    rw [Packet.concat_one,zF,zE,e1,layer_zero_phase,one_mul,mul_one]; simp [D,sub_eq_add_neg,add_comm]
  have p2 : τ (P.moment 2) = τ (P.moment 1 ^ 2) := by
    change τ ((_ : Packet A).concat _ |>.moment 2) = _
    rw [Packet.concat_two,zF,zE,e1,layer_zero_phase,layer_zero_phase,layer_zero_phase,one_mul,mul_one,p1]
    simp only [neg_sq,pow_one]
    rw [pvmField_sq E b,pvmField_sq F a]
    simp only [D,sq,sub_mul,mul_sub,map_add,map_sub,map_smul,smul_eq_mul,
      mul_neg,map_neg,tr (pvmField E b) (pvmField F a)]; ring
  have nz : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  change (P.average n).moment 1=D ∧ τ ((P.average n).moment 2)=τ (D^2)
  simp only [Packet.average,Packet.moment_dilate,pow_one,Packet.rounds_one P p0,smul_smul,inv_mul_cancel₀ nz,
    one_smul,map_smul,smul_eq_mul,Packet.rounds_two_trace τ P p0 p2,p1]
  field_simp; trivial

end SynchronousBinary.Six.ClockIntegral
