import SynchronousBinary.Four.Exact.RationalPolynomial

/-!
# Square equations for the kernel in (4.8)

Write bᵢ for a basis matrix of Uᵢ, and t for the inverse permutation.
The unknown Aᵢ records the coordinates of Fᵢ = bᵢ Aᵢ. Introduce auxiliary
coordinates Tₖ for the condition that the weighted image of bₖ lands in
U_{t k}. The two equations at k are

* ∑ⱼ c_{t k,j} bⱼ Aⱼ bₖ = b_{t k} Tₖ,
* A_{t k} bₖ = 0.

There are exactly as many scalar equations as unknowns. This presentation
uses only the entries of the given bases and avoids choosing quotient bases.
-/
noncomputable section
namespace SynchronousBinary.FourExact.RationalTest
open Module LinearMap FourGraded

abbrev Variables (d : ℕ) (r : Fin 4 → ℕ) (t : Equiv.Perm (Fin 4)) :=
  (Σ i : Fin 4, Fin (r i) × Fin d) ⊕ (Σ k : Fin 4, Fin (r k) × Fin (r (t k)))

variable {d : ℕ} {U : System (Fin d → ℂ)} {r : Fin 4 → ℕ}
    (b : ∀ i, Basis (Fin (r i)) ℂ (U i)) (t : Equiv.Perm (Fin 4))

def columns (i : Fin 4) : (Fin (r i) → ℂ) →ₗ[ℂ] (Fin d → ℂ) :=
  (U i).subtype.comp (b i).equivFun.symm.toLinearMap

lemma columns_apply (i) (x : Fin (r i) → ℂ) (l) :
    columns b i x l = ∑ m, x m * (b i m).val l := by
  simp [columns,Basis.equivFun_symm_apply,Finset.sum_apply]

lemma columns_injective (i) : Function.Injective (columns b i) :=
  (U i).subtype_injective.comp (b i).equivFun.symm.injective

def rows (f : Variables d r t → ℂ) (i) : (Fin d → ℂ) →ₗ[ℂ] (Fin (r i) → ℂ) :=
  Matrix.mulVecLin (fun m l => f (.inl ⟨i,m,l⟩))

lemma rows_apply (f : Variables d r t → ℂ) (i) (x : Fin d → ℂ) (m) :
    rows t f i x m = ∑ l, f (.inl ⟨i,m,l⟩) * x l := rfl

def imageMaps (f : Variables d r t → ℂ) (i : Fin 4) : End ℂ (Fin d → ℂ) :=
  (columns b i).comp (rows t f i)

def auxiliary (f : Variables d r t → ℂ) (k) (m : Fin (r k)) : Fin (r (t k)) → ℂ :=
  fun n => f (.inr ⟨k,m,n⟩)

def residual (c : Fin 6 → ℂ) (f : Variables d r t → ℂ) : Variables d r t → ℂ
  | .inl ⟨k,m,l⟩ => (weighted c (imageMaps b t f) (t k) (b k m) -
      columns b (t k) (auxiliary t f k m)) l
  | .inr ⟨k,m,n⟩ => rows t f (t k) (b k m) n

lemma rows_add (f g : Variables d r t → ℂ) (i) :
    rows t (f + g) i = rows t f i + rows t g i := by
  ext x m
  simp [rows_apply,add_mul,Finset.sum_add_distrib]

lemma rows_smul (a : ℂ) (f : Variables d r t → ℂ) (i) :
    rows t (a • f) i = a • rows t f i := by
  ext x m
  simp [rows_apply,mul_assoc,Finset.mul_sum]

/-- The square matrix of the augmented system as an endomorphism. -/
def equations (c : Fin 6 → ℂ) : End ℂ (Variables d r t → ℂ) where
  toFun := residual b t c
  map_add' := by
    intro f g
    have he (k m) : auxiliary t (f + g) k m = auxiliary t f k m + auxiliary t g k m := rfl
    funext x
    rcases x with ⟨k,m,l⟩ | ⟨k,m,n⟩
    · simp only [residual, Pi.add_apply, weighted_apply, imageMaps, LinearMap.comp_apply,
        rows_add, LinearMap.add_apply, he, map_add, smul_add, Finset.sum_add_distrib, Pi.sub_apply]
      abel
    · simp [residual,rows_add]
  map_smul' := by
    intro a f
    have he (k m) : auxiliary t (a • f) k m = a • auxiliary t f k m := rfl
    funext x
    rcases x with ⟨k,m,l⟩ | ⟨k,m,n⟩
    · simp only [residual, weighted_apply, imageMaps, LinearMap.comp_apply, rows_smul,
        LinearMap.smul_apply, he, map_smul, RingHom.id_apply, smul_comm _ a,
        ← Finset.smul_sum, ← smul_sub, Pi.smul_apply]
    · simp [residual,rows_smul]

lemma equations_eq_zero {c : Fin 6 → ℂ} {f : Variables d r t → ℂ} :
    equations b t c f = 0 ↔
    (∀ k m, weighted c (imageMaps b t f) (t k) (b k m) =
      columns b (t k) (auxiliary t f k m)) ∧
    (∀ k m, rows t f (t k) (b k m) = 0) := by
  constructor
  · intro h
    exact ⟨fun k m => sub_eq_zero.mp (funext fun l => congrFun h (.inl ⟨k,m,l⟩)),
      fun k m => funext fun n => congrFun h (.inr ⟨k,m,n⟩)⟩
  · rintro ⟨h₁,h₂⟩
    funext z
    rcases z with ⟨k,m,l⟩ | ⟨k,m,n⟩
    · exact congrFun (sub_eq_zero.mpr (h₁ k m)) l
    · exact congrFun (h₂ k m) n

lemma equations_injective {c : Fin 6 → ℂ} (hg : Good c U (U ∘ t.symm)) :
    Function.Injective (equations b t c) := by
  rw [← ker_eq_bot, ker_eq_bot']
  intro f hf
  obtain ⟨hw,hk⟩ := (equations_eq_zero b t).mp hf
  have kill (k) (x) (hx : x ∈ U k) : imageMaps b t f (t k) x = 0 := by
    have hz : (rows t f (t k)).domRestrict (U k) = 0 :=
      (b k).ext (fun m => hk k m)
    have he : rows t f (t k) x = 0 := LinearMap.congr_fun hz ⟨x,hx⟩
    rw [imageMaps, LinearMap.comp_apply, he, map_zero]
  have lands (k) (x) (hx : x ∈ U k) :
      weighted c (imageMaps b t f) (t k) x ∈ U (t k) := by
    let g := weighted c (imageMaps b t f) (t k)
    have he : (U (t k)).mkQ.comp (g.domRestrict (U k)) = 0 := by
      apply (b k).ext
      intro m
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      change weighted c (imageMaps b t f) (t k) (b k m) ∈ U (t k)
      rw [hw]
      exact Subtype.property _
    exact (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun he ⟨x,hx⟩)
  have hzero : imageMaps b t f = 0 := by
    apply hg.vanish
    · exact fun _ _ => Subtype.property _
    · exact fun i x hx => by simpa only [Equiv.apply_symm_apply] using kill (t.symm i) x hx
    · intro i x hx
      simpa only [Equiv.apply_symm_apply,weighted_apply] using lands (t.symm i) x hx
  funext z
  rcases z with ⟨i,m,l⟩ | ⟨k,m,n⟩
  · have h : rows t f i (Pi.single l 1) = 0 := by
      apply columns_injective b i
      rw [map_zero]
      exact LinearMap.congr_fun (congrFun hzero i) _
    simpa [rows_apply,Pi.single_apply] using congrFun h m
  · have h : auxiliary t f k m = 0 := by
      apply columns_injective b (t k)
      rw [← hw, hzero,map_zero]
      simp [weighted]
    exact congrFun h n

lemma good_of_equations_injective {c : Fin 6 → ℂ}
    (hi : Function.Injective (equations b t c)) : Good c U (U ∘ t.symm) := by
  suffices hzero : ∀ F, pencil U (U ∘ t.symm) c F = 0 → F = 0 by
    intro F G h
    refine sub_eq_zero.mp (hzero (F - G) ?_)
    exact (map_sub (pencil U (U ∘ t.symm) c) F G).trans (sub_eq_zero.mpr h)
  intro F hF
  have hw (k) (m) : weighted c F.val (t k) (b k m) ∈ U (t k) := by
    have hb : (b k m).val ∈ (U ∘ t.symm) (t k) := by
      simpa only [Function.comp_apply,Equiv.symm_apply_apply] using (b k m).property
    rw [weighted_apply]
    exact pencil_eq_zero.mp hF _ _ hb
  let g (i) := (b i).equivFun.toLinearMap.comp
    ((F.val i).codRestrict (U i) (F.property.1 i))
  let f : Variables d r t → ℂ := fun z => match z with
    | .inl ⟨i,m,l⟩ => LinearMap.toMatrix' (g i) m l
    | .inr ⟨k,m,n⟩ => (b (t k)).equivFun ⟨_,hw k m⟩ n
  have hr (i) : rows t f i = g i := Matrix.toLin'_toMatrix' (g i)
  have he : imageMaps b t f = F.val := by
    funext i
    apply LinearMap.ext
    intro x
    rw [imageMaps, LinearMap.comp_apply, hr]
    exact congrArg Subtype.val ((b i).equivFun.symm_apply_apply
      (⟨F.val i x,F.property.1 i x⟩ : U i))
  have hz : equations b t c f = 0 := by
    apply (equations_eq_zero b t).mpr
    constructor
    · intro k m
      rw [he]
      exact (congrArg Subtype.val ((b (t k)).equivFun.symm_apply_apply
        (⟨_,hw k m⟩ : U (t k)))).symm
    · intro k m
      apply columns_injective b (t k)
      rw [map_zero]
      change imageMaps b t f (t k) (b k m) = 0
      rw [he]
      exact F.property.2 (t k) _ (by simp)
  have hf := hi (hz.trans (map_zero _).symm)
  apply Subtype.ext
  rw [← he,hf]
  funext i
  apply LinearMap.ext
  intro x
  have hz' : rows t (0 : Variables d r t → ℂ) i x = 0 := by
    funext m
    simp [rows_apply]
  rw [imageMaps,LinearMap.comp_apply,hz',map_zero]
  rfl

theorem good_iff_det_ne_zero (c : Fin 6 → ℂ) :
    Good c U (U ∘ t.symm) ↔ LinearMap.det (equations b t c) ≠ 0 := by
  rw [Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, ker_eq_bot]
  exact ⟨equations_injective b t, good_of_equations_injective b t⟩

end SynchronousBinary.FourExact.RationalTest
