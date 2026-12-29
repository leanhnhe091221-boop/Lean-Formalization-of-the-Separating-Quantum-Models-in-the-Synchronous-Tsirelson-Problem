import SynchronousBinary.Tsirelson.PermuteRatioRay
import SynchronousBinary.Tsirelson.RigidPermuteSmall
import SynchronousBinary.Tsirelson.PermuteTriple

/-! Permutations fixing the base root transport the leading identity
between diagonal coefficients to any ordered list of eight other roots. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Permute
open MvPolynomial
set_option maxHeartbeats 1300000

variable {ι L K : Type*} [Field L] [Field K] [CharZero L] [CharZero K]
    {f : Option (Fin 8) → ι} {i j : Fin 8} {P Q : MvPolynomial (Fin 8) ℚ}

def Leading (r m : ι → L) (f : Option (Fin 8) → ι)
    (i j : Fin 8) (P Q : MvPolynomial (Fin 8) ℚ) :=
  aeval (reciprocal r f) P * limitValue r m f j =
    aeval (reciprocal r f) Q * limitValue r m f i ∧
  aeval (reciprocal r f) P ≠ 0 ∧ aeval (reciprocal r f) Q ≠ 0

private theorem leading_map (φ : L →ₐ[ℚ] K) {r m : ι → L} :
    Leading (fun k => φ (r k)) (fun k => φ (m k)) f i j P Q ↔ Leading r m f i j P Q := by
  unfold Leading
  have hi : Function.Injective (fun t => φ t) := φ.injective
  simp only [Ne]
  rw [← hi.eq_iff (a := aeval (reciprocal r f) P * limitValue r m f j),
    ← hi.eq_iff (a := aeval (reciprocal r f) P) (b := 0),
    ← hi.eq_iff (a := aeval (reciprocal r f) Q) (b := 0)]
  simp only [comp_aeval_apply,map_mul,limitValue,reciprocal,map_add,map_sub,map_inv₀,map_zero]
  rfl

variable {r m : ι → ℝ} {b : ι → ι → ℝ}

private theorem leading_lift {B : Subfield ℝ} (s a : ι → B)
    (hs : ∀ k, (s k : ℝ) = r k) (ha : ∀ k, (a k : ℝ) = m k) :
    Leading s a f i j P Q ↔ Leading r m f i j P Q := by
  let φ : B →ₐ[ℚ] ℝ := { B.subtype with commutes' := by intro q; simp }
  rw [← leading_map φ,show (fun k => φ (s k)) = r from _root_.funext hs,
    show (fun k => φ (a k)) = m from _root_.funext ha]

theorem DiagonalOrbit.leading [Finite ι] (hd : DiagonalOrbit r (f none) m)
    (hf : Function.Injective f) (h : Leading r m f i j P Q)
    {g : Option (Fin 8) → ι} (hg : Function.Injective g) (ho : g none = f none) :
    Leading r m g i j P Q := by
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  obtain ⟨L,s,a,hs,ha,σ,hσ,hσa⟩ := hd π ((hπ none).trans ho)
  have h' := (leading_map σ.toAlgHom).mpr ((leading_lift s a hs ha).mpr h)
  rw [show (fun k => σ.toAlgHom (s k)) = s ∘ π from _root_.funext hσ,
      show (fun k => σ.toAlgHom (a k)) = a ∘ π from _root_.funext hσa] at h'
  apply (leading_lift s a hs ha).mp
  rw [← show π ∘ f = g from _root_.funext hπ]
  exact h'

def invDist (r : ι → ℝ) (o k : ι) := (r k - r o)⁻¹
def weighted (r m : ι → ℝ) (o k : ι) := m k * invDist r o k

theorem DiagonalOrbit.linear [Finite ι] (hd : DiagonalOrbit r (f none) m)
    (hf : Function.Injective f) (hr : Function.Injective r)
    (h : Leading r m f i j (homogeneousComponent P.totalDegree P)
      (homogeneousComponent Q.totalDegree Q))
    (hp : P ≠ 0) (hq : Q ≠ 0) (hdg : P.totalDegree = Q.totalDegree)
    (hsmall : Q.totalDegree ≤ 1) :
    ∃ U V, LinearEq (invDist r (f none)) (weighted r m (f none)) (f none) i j U V := by
  obtain ⟨U,hU⟩ := linear_of_small hp (hdg.trans_le hsmall)
  obtain ⟨V,hV⟩ := linear_of_small hq hsmall
  refine ⟨U,V,?_⟩
  intro g hg ho
  let g' : Option (Fin 8) → ι := fun y => Option.elim y (f none) g
  have hg' : Function.Injective g' := by
    rintro (_|k) (_|l) he
    · rfl
    · exact ((ho l) he.symm).elim
    · exact ((ho k) he).elim
    · exact congrArg some (hg he)
  obtain ⟨he,hp',hq'⟩ := hd.leading hf h hg' rfl
  let t := (reciprocal r g' 7)^(1-Q.totalDegree)
  have ht : t ≠ 0 := pow_ne_zero _ (inv_ne_zero (sub_ne_zero.mpr (hr.ne (ho 7))))
  have hu : linearValue U (invDist r (f none)) g =
      aeval (reciprocal r g') (homogeneousComponent P.totalDegree P) * t := by
    have h' := hU (reciprocal r g')
    rw [show 1 - P.totalDegree = 1 - Q.totalDegree by rw [hdg]] at h'
    exact h'.symm
  have hv : linearValue V (invDist r (f none)) g =
      aeval (reciprocal r g') (homogeneousComponent Q.totalDegree Q) * t :=
    (hV (reciprocal r g')).symm
  rw [hu,hv]
  refine ⟨?_,mul_ne_zero hp' ht,mul_ne_zero hq' ht⟩
  rw [mul_right_comm,mul_right_comm _ t]
  exact congrArg (· * t) he

theorem ratio_degree [Fintype ι] (hn : 10 ≤ Fintype.card ι)
    (hf : Function.Injective f) (hr : Function.Injective r)
    (hx : AlgebraicIndependent ℚ (reciprocal r f)) (hpos : ∀ k, 0 < reciprocal r f k)
    (hs : RatioScale r m b) (hd : DiagonalOrbit r (f none) m)
    (hsgn : 0 < limitValue r m f 0 ∧ ∀ k, k ≠ 0 → k ≠ 7 → limitValue r m f k < 0)
    (hij : i ≠ j) (hi : i ≠ 7) (hj : j ≠ 7)
    (hp : P ≠ 0) (hq : Q ≠ 0) (h : RatioRel r m b f i j P Q) :
    P.totalDegree = Q.totalDegree ∧ 2 ≤ Q.totalDegree := by
  have hne (k : Fin 8) (hk : k ≠ 7) : limitValue r m f k ≠ 0 := by
    by_cases h0 : k = 0
    · rw [h0]
      exact hsgn.1.ne'
    exact (hsgn.2 k h0 hk).ne
  obtain ⟨hdg,ht⟩ := hs.top h hx hp hq (hne i hi) (hne j hj)
  refine ⟨hdg,?_⟩
  by_contra! hsmall
  obtain ⟨U,V,hL⟩ := hd.linear hf hr ⟨ht,component_eval_ne hx hp,component_eval_ne hx hq⟩
    hp hq hdg (by omega)
  have hu : Function.Injective (invDist r (f none)) :=
    fun _ _ he => hr (sub_left_inj.mp (inv_injective he))
  have hv : Function.Injective (fun k => f (some k)) := hf.comp (Option.some_injective _)
  obtain ⟨_,_,_,_,_,_,hT⟩ := hL.triple hn hu hij hi hj _ hv
    (fun k => hf.ne (Option.some_ne_none k)) hsgn.1 hsgn.2
  exact hT.impossible (hu.comp hv) hpos hsgn.1 (hsgn.2 1 (by decide) (by decide))
    (hsgn.2 2 (by decide) (by decide))

end SynchronousBinary.Tsirelson.Permute
