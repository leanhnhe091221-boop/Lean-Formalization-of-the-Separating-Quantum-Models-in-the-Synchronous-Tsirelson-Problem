import SynchronousBinary.Tsirelson.ScalarSaturation

/-! ## Extracting the boundary projection and recovering the input column -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Tsirelson.ScalarTrace
variable {A I : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {c : I → ℝ} {H η r : ℝ} [Fintype (Lower c H)] [Fintype (TopWord c H)]

variable [Fintype I]

omit [Fintype I] in
lemma copy_orth (V : List I → A) (E : A)
    (total : (∑ u : Lower c H, V u.val * star (V u.val)) +
      (∑ t : TopWord c H, V t.val * star (V t.val)) = 1)
    (copy : ∀ w, cost c w < H → star (V w) * V w = E)
    (right : ∀ w, V w * E = V w)
    (past : ∀ w, H < cost c w → V w = 0)
    (w v : List I) (hw : cost c w < H) (ne : w ≠ v) :
    star (V w) * V v = 0 := by
  by_cases hv : H < cost c v
  · rw [past v hv,mul_zero]
  obtain ⟨j,rfl⟩ := node_of_cost (not_lt.mp hv)
  let R := fun i : Node c H => V (letters i)
  let i : Node c H := Sum.inl ⟨w,hw⟩
  have eq : (∑ j, R j * star (R j)) = 1 := by rw [Fintype.sum_sum_type]; exact total
  exact row_orth R eq i (by change V w * (star (V w) * V w) = V w; rw [copy _ hw,right])
    j (fun h => ne (congrArg letters h))

lemma extract_Frame (τ : A →ₗ[ℝ] ℝ)
    (cyc : ∀ a b, τ (a*b) = τ (b*a))
    (pos : ∀ x, 0 ≤ τ (star x * x)) (faith : ∀ x, τ (star x * x) = 0 → x = 0)
    (S : I → A) (D E : A) (e : IsStarProjection E) (te : τ E = r)
    (hc : ∀ i, 0 < c i) (hH : 0 < H) (hη : 0 < η)
    (hr : r * (Fintype.card (Lower c H) + η) = 1) (rp : 0 < r)
    (P : Option (Lower c H) → A) (hp : ∀ u, IsStarProjection (P u))
    (hs : (∑ u, P u) = 1) (hE : ∀ u, grade c H u = 0 ∨ P u * E = 0)
    (tr : ∀ u, τ (P (some u)) = r)
    (rec : D = 1 + ∑ i, star (S i) * D * S i) (de : r • (D * E) = E)
    (row : (∑ i, S i * star (S i)) = 1-E)
    (raise : ∀ i, Raises (energy P (grade c H)) (c i) (S i)) :
    ∃ F : Frame c H η A, F.p = 1 ∧ F.e = E ∧ F.shift = S ∧ F.D = D := by
  let V := fun w => walk S 1 w * E
  have z : ∀ w, H < cost c w → walk S 1 w = 0 := by
    have lo : ∀ u, 0 ≤ grade c H u := by
      rintro (_|u)
      · exact hH.le
      · exact cost_nonneg c hc u.val
    have hi : ∀ u, grade c H u ≤ H := by
      rintro (_|u)
      · exact le_rfl
      · exact u.property.le
    exact fun w h => zero_above P _ hp hs lo hi (raises_walk S _ raise w) h
  have right : ∀ w, V w * E = V w := by
    simp only [V,mul_assoc,e.isIdempotentElem.eq,implies_true]
  have past : ∀ w, H < cost c w → V w = 0 := by
    intro w h
    simp only [V,z w h,zero_mul]
  have total := telescope_row S hc hH z e row
  have eq := saturated_level P hp hs (walk S 1) E hE (raises_walk S _ raise) total
  have copy : ∀ w, cost c w < H → star (V w) * V w = E := by
    intro w h
    refine full_copy τ cyc pos faith (fun u : Lower c H => V u.val) E
      (fun u => row_contraction S e row u.val) ?_ ⟨w,h⟩
    dsimp only [V]
    rw [eq]
    simp only [map_sum,tr,te]
  have eqD := telescope_D S hc hH z D rec
  have top : (∑ t : TopWord c H, star (V t.val)*V t.val) = η • E := by
    have dh : D * E = (Fintype.card (Lower c H) + η) • E := by
      apply smul_right_injective _ rp.ne'
      dsimp only
      rw [de,smul_smul,hr,one_smul]
    have h : (∑ u : Lower c H, star (V u.val)*V u.val) +
        (∑ t : TopWord c H, star (V t.val)*V t.val) = star E * (D * E) := by
      rw [← eqD]
      simp only [V,star_mul,mul_assoc,add_mul,mul_add,Finset.sum_mul,Finset.mul_sum]
    rw [dh,mul_smul_comm,e.isSelfAdjoint.star_eq,e.isIdempotentElem.eq] at h
    simp only [fun u : Lower c H => copy u.val u.property,add_smul,Nat.cast_smul_eq_nsmul,
      Finset.sum_const,Finset.card_univ] at h
    exact add_left_cancel h
  let F : Frame c H η A := ⟨hc,hH,hη,1,E,e,IsStarProjection.one A,V,
    by simp [V,walk],fun w => one_mul _,right,past,copy,
    copy_orth V E total copy right past,total,top⟩
  have sh : F.shift = S := by
    funext i
    refine F.ext_on_words _ _ (F.shift_p i) (mul_one _) fun w => ?_
    rw [F.shift_V]
    change walk S 1 (i::w)*E = S i * (walk S 1 w * E)
    rw [walk,mul_assoc]
  refine ⟨F,rfl,rfl,sh,?_⟩
  simp only [Frame.D,Frame.gram,sh,show F.p = 1 from rfl,eqD]


/-- Every minimizing column is exactly the lift of its top frame. -/
theorem extract_column [DecidableEq I]
    (τ : A →ₗ[ℝ] ℝ) (one : τ 1 = 1) (cyc : ∀ a b, τ (a*b) = τ (b*a))
    (pos : ∀ x, 0 ≤ τ (star x * x)) (faith : ∀ x, τ (star x * x) = 0 → x = 0)
    (supports : TraceSupports τ)
    (W : I → A) (o E : A) (ho : 0 ≤ o) (e : IsStarProjection E)
    (hc : ∀ i, 0 < c i) (hH : 0 < H) (hη : 0 < η)
    (hr : r * (Fintype.card (Lower c H) + η) = 1) (rp : 0 < r)
    (sX : o * star o + (∑ i, X W i) = (1-r) • (1 : A))
    (sY : star o * o + (∑ i, Y W i) = 1-E)
    (eq : (∑ i, c i * τ (X W i)) =
      r^2 * ((∑ u : Lower c H, cost c u.val) + η * H)) :
    ∃ F : Frame c H η A, F.p = 1 ∧ τ F.e = r ∧ F.column r = withRoot o W := by
  have hf := flow W o E r (by rw [ho.isSelfAdjoint.star_eq]) sX sY
  have ht := initial_trace τ one cyc W E r hf
  obtain ⟨P,hp,hs,hE,tr,tri⟩ := exists_flag τ supports E e W c hc H hH
  rw [ht] at tr
  obtain ⟨te,raised⟩ := (word_bound τ one cyc pos faith W c E
    (fun u : Lower c H => cost c u.val) H η r (fun u => u.property)
    hr rp hf P hp hs hE tr tri).2.mp eq
  have he : ∀ i, W i * E = 0 := by
    have hy : (∑ j, Y (withRoot o W) j) = 1-E := by rw [Fintype.sum_option]; exact sY
    intro i
    have h : W i * (1-E) = W i :=
      Frame.column_support (withRoot o W) _ e.one_sub hy (some i)
    rw [mul_sub,mul_one,sub_eq_self] at h
    exact h
  obtain ⟨S,D,rec,de,row,raise,w,dd⟩ := normalize (c:=c) W E (energy P (grade c H)) e
    (energy_sa _ _ hp) rp hf he
    (fun i => intertwines P hs (grade c H) (W i) (c i) (raised i))
  obtain ⟨F,p,fe,sh,fd⟩ := extract_Frame τ cyc pos faith S D E e ht hc hH hη hr rp P hp hs
    hE te rec de row raise
  have sq : 1-r • D = o * o := by
    rw [ho.isSelfAdjoint.star_eq,sub_smul,one_smul,← eq_sub_iff_add_eq] at sX
    rw [sX,dd]
    abel
  refine ⟨F,p,fe ▸ ht,?_⟩
  have fo : F.o r = o := by rw [Frame.o,p,fd,sq,CFC.sqrt_mul_self _ ho]
  have fw : F.W r = W := by
    funext i
    rw [Frame.W,sh,fd,w]
  rw [Frame.column,fo,fw]

end SynchronousBinary.Tsirelson.ScalarTrace
