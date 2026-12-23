import SynchronousBinary.Six.Clocks.SixMomentPackets
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Uniform moment and phase bounds for the two endpoint packets. Averaging the
length over n round trips removes the n from *all* length moment bounds. -/
noncomputable section
namespace SynchronousBinary.Six.ClockIntegral
open Complex
open scoped ComplexOrder CStarAlgebra
variable {I J : Type} {A : Type*} [Fintype I] [Fintype J] [CStarAlgebra A]

def cis (t : ℝ) : ℂ := exp ((t:ℂ)*Complex.I)
@[simp] lemma cis_norm (t : ℝ) : ‖cis t‖ = 1 := by simp [cis,Complex.norm_exp]
@[simp] lemma cis_zero : cis 0=1 := by simp [cis]
lemma cis_near_one (t : ℝ) : ‖cis t-1‖ ≤ |t| := by simpa only [cis,mul_comm (t:ℂ), Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x:=t)

def endPacket (F : Resolution I A) (a x : I → ℝ) (h : ℝ) : Packet A :=
  { Index := I, delay := a, op i := cis (h*x i) • F.proj i }

lemma endPacket_moment (F : Resolution I A) (a x : I → ℝ) (h : ℝ) (k : ℕ) :
    (endPacket F a x h).moment k = diagonalField F (fun i => ((a i:ℂ)^k)*cis (h*x i)) := by
  change (∑ i, (a i)^k • (cis (h*x i) • F.proj i)) = _
  simp only [← Complex.coe_smul,smul_smul,Complex.ofReal_pow,diagonalField,StarAlgHom.coe_mk]

lemma diagonal_contraction (F : Resolution I A) (w : I → ℂ) : ‖diagonalField F w‖ ≤ ‖w‖ :=
  NNReal.coe_le_coe.mpr (NonUnitalStarAlgHom.nnnorm_apply_le (diagonalField F) w)

lemma endPacket_control (F : Resolution I A) (a x : I → ℝ) (h : ℝ) {L : ℝ} (hL : 0 ≤ L) (ha : ∀ i,|a i|≤L) :
    (endPacket F a x h).Controlled L := by
  refine ⟨hL, ha, fun k => ?_⟩
  rw [endPacket_moment]; apply (diagonal_contraction F _).trans ((pi_norm_le_iff_of_nonneg (pow_nonneg hL k)).mpr ?_)
  intro i
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,cis_norm,mul_one]
  exact pow_le_pow_left₀ (abs_nonneg _) (ha _) _

lemma endPacket_close (F : Resolution I A) (a x : I → ℝ) (h : ℝ) {L B : ℝ} (ha : ∀ i,|a i|≤L) (hx : ∀ i,|x i|≤B)
    (hl : 0≤L) (hb : 0≤B) : (endPacket F a x h).Close (endPacket F a x 0) L (|h| *B) := by
  intro k; rw [endPacket_moment,endPacket_moment,← map_sub]
  apply (diagonal_contraction F _).trans ((pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_)
  intro i
  simp only [Pi.sub_apply,zero_mul,cis_zero,← mul_sub,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  calc _ ≤ L^k*(|h| *B) := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (ha _) _) ((cis_near_one _).trans
        (by rw [abs_mul]; gcongr; exact hx _)) (norm_nonneg _) (pow_nonneg hl _)
       _ = _ := mul_comm ..

def PairPacket (F : Resolution I A) (E : Resolution J A) (a x : I → ℝ) (b y : J → ℝ) (h : ℝ) :=
  (endPacket F a x h).concat (endPacket E (fun i => -b i) y h)

/-- Includes zero, so the bound is also meaningful on an empty finite index type. -/
def arrayBound (u : I → ℝ) := ∑ i, |u i|
lemma arrayBound_nonneg (u : I → ℝ) : 0 ≤ arrayBound u := Finset.sum_nonneg fun _ _ => abs_nonneg _
lemma le_arrayBound (u : I → ℝ) (i : I) : |u i| ≤ arrayBound u := Finset.single_le_sum (fun k _ => abs_nonneg (u k)) (Finset.mem_univ i)

def lengthBound (a : I → ℝ) (b : J → ℝ) := arrayBound a+arrayBound b
lemma lengthBound_nonneg (a : I → ℝ) (b : J → ℝ) : 0 ≤ lengthBound a b := add_nonneg (arrayBound_nonneg _) (arrayBound_nonneg _)

lemma pair_control (F : Resolution I A) (E : Resolution J A) (a x : I → ℝ) (b y : J → ℝ) (h : ℝ) :
    (PairPacket F E a x b y h).Controlled (lengthBound a b) :=
  (endPacket_control F a x h (arrayBound_nonneg _) (le_arrayBound a)).concat
    (endPacket_control E _ y h (arrayBound_nonneg _) (fun j => (abs_neg (b j)).le.trans (le_arrayBound b j)))

lemma pair_close (F : Resolution I A) (E : Resolution J A) (a x : I → ℝ) (b y : J → ℝ) (h : ℝ) :
    (PairPacket F E a x b y h).Close (PairPacket F E a x b y 0) (lengthBound a b) (|h| *lengthBound x y) := by
  rw [show |h| *lengthBound x y = |h| *arrayBound x + |h| *arrayBound y by unfold lengthBound; ring]
  apply Packet.Close.concat (endPacket_control F a x 0 (arrayBound_nonneg _) (le_arrayBound a))
    (endPacket_control E _ y h (arrayBound_nonneg _) (fun i => (abs_neg _).le.trans (le_arrayBound b i)))
    (endPacket_close F a x h (le_arrayBound a) (le_arrayBound x) (arrayBound_nonneg _) (arrayBound_nonneg _))
    (endPacket_close E _ y h (fun j => (abs_neg _).le.trans (le_arrayBound b j)) (le_arrayBound y) (arrayBound_nonneg _) (arrayBound_nonneg _))
  exact mul_nonneg (abs_nonneg _) (arrayBound_nonneg _)

namespace Packet

def dilate (P : Packet A) (c : ℝ) : Packet A := {P with delay i := c*P.delay i}
lemma moment_dilate (P : Packet A) (c : ℝ) (k : ℕ) : (P.dilate c).moment k = c^k • P.moment k := by
  change (∑ i,(c*P.delay i)^k • P.op i) = _
  simp only [moment,eval,mul_pow,mul_smul,Finset.smul_sum]
lemma Controlled.dilate {P : Packet A} {L c : ℝ} (h : P.Controlled L) (hc : 0 ≤ c) :
    (P.dilate c).Controlled (c*L) := by
  refine ⟨mul_nonneg hc h.1,fun i => ?_,fun k => ?_⟩
  · change |c*P.delay i| ≤ _; rw [abs_mul,abs_of_nonneg hc]; exact mul_le_mul_of_nonneg_left (h.2.1 _) hc
  · rw [moment_dilate,norm_smul,Real.norm_of_nonneg (pow_nonneg hc _),mul_pow]; gcongr; exact h.2.2 _
lemma Close.dilate {P Q : Packet A} {L δ c : ℝ} (h : P.Close Q L δ) (hc : 0 ≤ c) :
    (P.dilate c).Close (Q.dilate c) (c*L) δ := by
  intro k; rw [moment_dilate,moment_dilate,← smul_sub,norm_smul,Real.norm_of_nonneg (pow_nonneg hc _),mul_pow]
  calc _ ≤ c^k*(δ*L^k) := mul_le_mul_of_nonneg_left (h k) (pow_nonneg hc _)
       _ = _ := by ring

def average (P : Packet A) (n : ℕ) := (P.rounds n).dilate (n:ℝ)⁻¹
lemma Controlled.average [Nontrivial A] {P : Packet A} {L : ℝ} (h : P.Controlled L) {n : ℕ} (hn : 0<n) :
    (P.average n).Controlled L := by
  have nz : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simpa only [Packet.average,← mul_assoc,inv_mul_cancel₀ nz,one_mul] using (h.rounds n).dilate (c := (n:ℝ)⁻¹) (by positivity)
lemma Close.average [Nontrivial A] {P Q : Packet A} {L δ : ℝ} (hp : P.Controlled L) (hq : Q.Controlled L)
    (c : P.Close Q L δ) {n : ℕ} (hn : 0<n) (hδ : 0 ≤ δ) : (P.average n).Close (Q.average n) L (n*δ) := by
  have nz : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simpa only [Packet.average,← mul_assoc,inv_mul_cancel₀ nz,one_mul] using (c.rounds hp hq hδ n).dilate (c := (n:ℝ)⁻¹) (by positivity)

end Packet
end SynchronousBinary.Six.ClockIntegral
