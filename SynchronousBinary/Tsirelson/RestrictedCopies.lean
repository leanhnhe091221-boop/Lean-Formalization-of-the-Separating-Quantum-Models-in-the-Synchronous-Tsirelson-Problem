import SynchronousBinary.Tsirelson.RestrictedFactor
import SynchronousBinary.ProjectionCornerDefinitions

/-! Orthogonal copies of a corner by comparison inside a finite
amplification. The number of copies is chosen independently of any
rationality assumption on the trace of the projection. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Restricted
open Filter VonNeumannFactor ProjectionCorner
open scoped ComplexOrder Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 170000

section Copies
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
variable (Y : Space) (hf : IsFactor Y.M)

private theorem add_copy (f g : A →⋆ₙₐ[ℂ] Y.Alg)
    (T : Y.Alg) (hT : star T*T = f 1) (hg : (1-g 1)*T = T) :
    ∃ h : A →⋆ₙₐ[ℂ] Y.Alg, ∀ a, Y.tr (h a) = Y.tr (g a) + Y.tr (f a) := by
  have he : g 1 * T = 0 := by rw [sub_mul,one_mul] at hg; exact sub_eq_self.mp hg
  have hz (a : A) : g a * T = 0 := by
    exact calc
      _ = g a * g 1 * T := by rw [← map_mul,mul_one]
      _ = 0 := by rw [mul_assoc,he,mul_zero]
  have hz' (a : A) : star T * g a = 0 := by
    simpa only [star_mul,map_star,star_star,star_zero] using congrArg star (hz (star a))
  let h : A →⋆ₙₐ[ℂ] Y.Alg :=
    { toFun := fun a => g a + T*f a*star T
      map_zero' := by simp
      map_add' := by intro a b; simp only [map_add,mul_add,add_mul]; abel
      map_smul' := by
        intro c a
        simp only [map_smul,mul_smul_comm,smul_mul_assoc,smul_add,MonoidHom.id_apply]
      map_mul' := by
        intro a b
        have e : T*f a*star T * (T*f b*star T) = T*f (a*b)*star T := by
          calc
            _ = T*f a*(star T*T)*f b*star T := by simp only [mul_assoc]
            _ = _ := by rw [hT,mul_assoc T,← map_mul,mul_one,mul_assoc T,← map_mul]
        rw [add_mul,mul_add,mul_add,e,← mul_assoc (g a),← mul_assoc (g a),hz,
          zero_mul,zero_mul,mul_assoc _ (star T) (g b),hz',mul_zero,map_mul,add_zero,zero_add]
      map_star' := by intro a; simp only [map_star,star_add,star_mul,star_star,mul_assoc] }
  refine ⟨h,fun a => ?_⟩
  change Y.tr (g a + T*f a*star T) = _
  rw [map_add,Y.cyc _ (star T),← mul_assoc,hT,← map_mul,one_mul]

include hf in
theorem copies (f : A →⋆ₙₐ[ℂ] Y.Alg) (n : ℕ)
    (hn : n * (Y.tr (f 1)).re < 1) :
    ∃ g : A →⋆ₙₐ[ℂ] Y.Alg, ∀ a, Y.tr (g a) = n * Y.tr (f a) := by
  have hp := (IsStarProjection.one A).map f
  induction n with
  | zero => exact ⟨0,fun a => by simp⟩
  | succ n ih =>
    have h0 : 0 ≤ (Y.tr (f 1)).re := (Y.tr.map_nonneg hp.nonneg).1
    rw [Nat.cast_succ,add_mul,one_mul] at hn
    obtain ⟨g,hg⟩ := ih (by linarith)
    have hlt : (Y.tr (f 1)).re < (Y.tr (1 - g 1)).re := by
      rw [map_sub,Y.one,hg,Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.natCast_re,
        Complex.natCast_im,zero_mul,sub_zero]
      linarith
    obtain ⟨T,hi,hf',_⟩ := ScalarTrace.compare_strict Y.M hf Y.tr Y.cyc _ _
      ((IsStarProjection.one A).map g).one_sub hp hlt
    obtain ⟨h,hh⟩ := add_copy Y f g T hi hf'
    exact ⟨h,fun a => by rw [hh,hg,Nat.cast_succ,add_mul,one_mul]⟩

end Copies

section MatrixCorner
variable (X : Space) (p : X.Alg) (hp : IsStarProjection p)

def singleMap (k : ℕ) (j : Fin k) : Corner p hp →⋆ₙₐ[ℂ] Amplify.Block k X.Alg where
  toFun a := Matrix.single j j (a : X.Alg)
  map_zero' := by simp
  map_add' a b := Matrix.single_add _ _ _ _
  map_mul' a b := by simp only [corner_coe_mul,Matrix.single_mul_single_same]
  map_smul' c a := by simp only [corner_coe_smul,MonoidHom.id_apply,Matrix.smul_single]
  map_star' a := by simp [Matrix.star_eq_conjTranspose]

def singleAmp (k : ℕ) (hk : 0 < k) : Corner p hp →⋆ₙₐ[ℂ] (X.amp k hk).Alg :=
  (X.matrixEquiv k hk).toNonUnitalStarAlgHom.comp (singleMap X p hp k ⟨0,hk⟩)

theorem singleAmp_trace (k : ℕ) (hk : 0 < k) (a : Corner p hp) :
    (X.amp k hk).tr (singleAmp X p hp k hk a) = X.tr (a : X.Alg) / k := by
  change (X.amp k hk).tr (X.matrixEquiv k hk (Matrix.single ⟨0,hk⟩ ⟨0,hk⟩ (a : X.Alg))) = _
  rw [X.matrix_trace]
  congr 1
  rw [← map_sum]
  change X.tr (Matrix.single (⟨0,hk⟩ : Fin k) ⟨0,hk⟩ (a : X.Alg)).trace = _
  simp

variable (hf : IsFactor X.M)
include hf in
theorem embed_copies (n k : ℕ) (hk : 0 < k) (hn : n * (X.tr p).re < k) :
    ∃ g : Corner p hp →⋆ₙₐ[ℂ] (X.amp k hk).Alg, ∀ a,
      (X.amp k hk).tr (g a) = ((n:ℂ) / k) * X.tr (a : X.Alg) := by
  have hlt : n * ((X.amp k hk).tr (singleAmp X p hp k hk 1)).re < 1 := by
    rw [singleAmp_trace,corner_coe_one,Complex.div_natCast_re,← mul_div_assoc]
    exact (div_lt_one (by exact_mod_cast hk : 0 < (k : ℝ))).mpr hn
  obtain ⟨g,hg⟩ := copies (X.amp k hk) (ScalarTrace.amplification_factor (J := Fin k) X.M hf)
    (singleAmp X p hp k hk) n hlt
  exact ⟨g,fun a => by rw [hg,singleAmp_trace]; ring⟩

end MatrixCorner
end SynchronousBinary.Tsirelson.Restricted
