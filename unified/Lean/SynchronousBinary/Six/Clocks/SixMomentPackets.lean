import SynchronousBinary.Six.Geometry.SixPhaseCusp

/-! Finite operator-valued sums for the integrated powers in the resonant clock.
A packet represents a finite sum with one scalar length and one operator
amplitude per atom. Concatenation multiplies the amplitudes *in order*. Its
moment bounds follow the binomial law even for noncommuting amplitudes. -/
noncomputable section
namespace SynchronousBinary.Six.ClockIntegral
open Filter Set
open scoped Topology ComplexOrder

structure Packet (A : Type*) where
  Index : Type
  [fin : Fintype Index]
  delay : Index → ℝ
  op : Index → A

attribute [instance] Packet.fin
namespace Packet
variable {A : Type*} [CStarAlgebra A]

def eval (P : Packet A) (f : ℝ → ℝ) : A := ∑ i, f (P.delay i) • P.op i
def moment (P : Packet A) (k : ℕ) : A := P.eval (fun d => d^k)
def concat (P Q : Packet A) : Packet A :=
  { Index := P.Index × Q.Index, delay := fun ij => P.delay ij.1 + Q.delay ij.2,
    op := fun ij => P.op ij.1 * Q.op ij.2 }
def nil : Packet A := ⟨Unit, fun _ => 0, fun _ => 1⟩
def rounds (P : Packet A) : ℕ → Packet A | 0 => nil | n+1 => (P.rounds n).concat P

lemma eval_mul (P Q : Packet A) (f : ℝ → ℝ) (hf : ∀ x y, f (x+y)=f x*f y) :
    (P.concat Q).eval f = P.eval f * Q.eval f := by
  change (∑ ij : P.Index × Q.Index, f (P.delay ij.1+Q.delay ij.2) • (P.op ij.1*Q.op ij.2)) = _
  rw [Fintype.sum_prod_type]; unfold eval; rw [Finset.sum_mul]
  simp only [hf,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm (f (P.delay _)) (f (Q.delay _))]

lemma eval_rounds (P : Packet A) (f : ℝ → ℝ) (h0 : f 0=1) (hf : ∀ x y,f (x+y)=f x*f y) (n : ℕ) :
    (P.rounds n).eval f = (P.eval f)^n := by
  induction n with
  | zero => change (∑ _ : Unit, f 0 • (1:A)) = _; simp [h0]
  | succ n ih => rw [rounds,eval_mul _ _ _ hf, ih,pow_succ]

lemma moment_concat (P Q : Packet A) (k : ℕ) :
    (P.concat Q).moment k = ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) • (P.moment j*Q.moment (k-j)) := by
  change (∑ ij : P.Index × Q.Index, (P.delay ij.1+Q.delay ij.2)^k • (P.op ij.1*Q.op ij.2)) = _
  rw [Fintype.sum_prod_type]; unfold moment eval
  simp only [add_pow,Finset.sum_smul,Finset.sum_mul,Finset.mul_sum,
    smul_mul_assoc,mul_smul_comm,Finset.smul_sum,smul_smul]
  rw [show (∑ i,∑ j,∑ l ∈ Finset.range (k+1), ((P.delay i)^l*(Q.delay j)^(k-l)*(k.choose l:ℝ)) • (P.op i*Q.op j)) =
       ∑ l ∈ Finset.range (k+1), ∑ i,∑ j, ((P.delay i)^l*(Q.delay j)^(k-l)*(k.choose l:ℝ)) • (P.op i*Q.op j) by
         calc _ = ∑ i,∑ l ∈ Finset.range (k+1),∑ j, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = _ := Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.sum_comm (f := fun (q : Q.Index) (p : P.Index) => _)]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro l _; congr 1; ring

/-- Bounds on all signed length moments, with no factor for the number of atoms. -/
def Controlled (P : Packet A) (L : ℝ) : Prop := 0 ≤ L ∧
  (∀ i, |P.delay i| ≤ L) ∧ ∀ k, ‖P.moment k‖ ≤ L^k

def Close (P Q : Packet A) (L δ : ℝ) : Prop := ∀ k, ‖P.moment k-Q.moment k‖ ≤ δ*L^k

lemma Controlled.concat {P Q : Packet A} {L M : ℝ} (hP : P.Controlled L) (hQ : Q.Controlled M) :
    (P.concat Q).Controlled (L+M) := by
  refine ⟨add_nonneg hP.1 hQ.1,fun ⟨i,j⟩ => (abs_add_le ..).trans (add_le_add (hP.2.1 i) (hQ.2.1 j)), fun k => ?_⟩
  rw [moment_concat,add_pow]; apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum; intro j _
  rw [norm_smul,Real.norm_natCast,mul_comm]
  gcongr
  exact (norm_mul_le ..).trans (mul_le_mul (hP.2.2 _) (hQ.2.2 _) (norm_nonneg _) (pow_nonneg hP.1 _))

lemma Close.concat {P P' Q Q' : Packet A} {L M δ μ : ℝ} (hP : P'.Controlled L) (hQ : Q.Controlled M)
    (p : P.Close P' L δ) (q : Q.Close Q' M μ) (d0 : 0 ≤ δ) : (P.concat Q).Close (P'.concat Q') (L+M) (δ+μ) := by
  intro k; rw [moment_concat,moment_concat,← Finset.sum_sub_distrib,add_pow,Finset.mul_sum]
  apply (norm_sum_le ..).trans; apply Finset.sum_le_sum; intro j _
  rw [← smul_sub,norm_smul,Real.norm_natCast]
  have e : P.moment j*Q.moment (k-j)-P'.moment j*Q'.moment (k-j) =
      (P.moment j-P'.moment j)*Q.moment (k-j)+P'.moment j*(Q.moment (k-j)-Q'.moment (k-j)) := by noncomm_ring
  rw [e]
  have l := (norm_mul_le ..).trans (mul_le_mul (p j) (hQ.2.2 (k-j)) (norm_nonneg _) (mul_nonneg d0 (pow_nonneg hP.1 _)))
  have r := (norm_mul_le ..).trans (mul_le_mul (hP.2.2 j) (q (k-j)) (norm_nonneg _) (pow_nonneg hP.1 _))
  calc _ ≤ (k.choose j:ℝ)*(δ*L^j*M^(k-j)+L^j*(μ*M^(k-j))) :=
           mul_le_mul_of_nonneg_left ((norm_add_le ..).trans (add_le_add l r)) (Nat.cast_nonneg _)
       _ = _ := by ring

lemma nil_controlled [Nontrivial A] : (nil : Packet A).Controlled 0 := by
  refine ⟨le_rfl,fun _ => by simp [nil],fun k => ?_⟩
  change ‖∑ _ : Unit, (0:ℝ)^k • (1:A)‖ ≤ 0^k
  cases k <;> simp

lemma Controlled.rounds [Nontrivial A] {P : Packet A} {L : ℝ} (p : P.Controlled L) (n : ℕ) :
    (P.rounds n).Controlled (n*L) := by
  induction n with
  | zero => simpa [Packet.rounds] using (nil_controlled (A:=A))
  | succ n ih => simpa only [Packet.rounds,Nat.cast_add,Nat.cast_one,add_mul,one_mul] using ih.concat p

lemma Close.rounds [Nontrivial A] {P Q : Packet A} {L δ : ℝ} (p : P.Controlled L) (q : Q.Controlled L)
    (c : P.Close Q L δ) (hδ : 0 ≤ δ) (n : ℕ) : (P.rounds n).Close (Q.rounds n) (n*L) (n*δ) := by
  induction n with
  | zero => intro k; simp [Packet.rounds]
  | succ n ih =>
    simpa only [Packet.rounds,Nat.cast_add,Nat.cast_one,add_mul,one_mul] using ih.concat (q.rounds n) p c (by positivity)

end Packet
end SynchronousBinary.Six.ClockIntegral
