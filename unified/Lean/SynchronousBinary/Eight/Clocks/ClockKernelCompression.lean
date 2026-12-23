import SynchronousBinary.Eight.Clocks.ClockKernelNorm

/-! The exact horizontal compression to the kernel of the first clock projection. -/
noncomputable section
namespace SynchronousBinary.ClockCoordinates
open WithLp
variable {I H : Type*} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

@[simp] lemma horizontal_left (u : Space I H) (i : I) : horizontal u (Sum.inl i)=u (Sum.inl i) := rfl
@[simp] lemma horizontal_right (u : Space I H) (i : I) : horizontal u (Sum.inr i)=0 := rfl
@[simp] lemma levels_left (x : I → ℝ) (u : Space I H) (i : I) :
    levels x u (Sum.inl i)=(x i:ℂ) • u (Sum.inl i) := rfl
@[simp] lemma levels_right (x : I → ℝ) (u : Space I H) (i : I) :
    levels x u (Sum.inr i)=(x i:ℂ) • u (Sum.inr i) := rfl

lemma projection_complement (a b : I → ℝ) (hab : ∀ i, a i^2+b i^2=1) :
    (1-projection a b (Equiv.refl I) : Space I H →L[ℂ] Space I H)=
      projection b (fun i => -a i) (Equiv.refl I) := by
  ext u j
  have hi (i : I) : (a i:ℂ)*(a i:ℂ)+(b i:ℂ)*(b i:ℂ)=1 := by
    exact_mod_cast (by simpa only [pow_two] using hab i)
  rcases j with i | i
  · have he : (1:ℂ)-(a i:ℂ)*(a i:ℂ)=(b i:ℂ)*(b i:ℂ) := by linear_combination -(hi i)
    change u (Sum.inl i)-(a i:ℂ) • ((a i:ℂ) • u (Sum.inl i)+(b i:ℂ) • u (Sum.inr i)) =
      (b i:ℂ) • ((b i:ℂ) • u (Sum.inl i)+((-a i:ℝ):ℂ) • u (Sum.inr i))
    calc
      _ = (1-(a i:ℂ)*(a i:ℂ)) • u (Sum.inl i)-((a i:ℂ)*(b i:ℂ)) • u (Sum.inr i) := by module
      _ = _ := by rw [he]; simp only [Complex.ofReal_neg]; module
  · have he : (1:ℂ)-(b i:ℂ)*(b i:ℂ)=(a i:ℂ)*(a i:ℂ) := by linear_combination -(hi i)
    change u (Sum.inr i)-(b i:ℂ) • ((a i:ℂ) • u (Sum.inl i)+(b i:ℂ) • u (Sum.inr i)) =
      ((-a i:ℝ):ℂ) • ((b i:ℂ) • u (Sum.inl i)+((-a i:ℝ):ℂ) • u (Sum.inr i))
    calc
      _ = (1-(b i:ℂ)*(b i:ℂ)) • u (Sum.inr i)-((b i:ℂ)*(a i:ℂ)) • u (Sum.inl i) := by module
      _ = _ := by rw [he]; simp only [Complex.ofReal_neg]; module

lemma row_horizontal_column (a b : I → ℝ) (v : Fiber I H) (i : I) :
    row a b (Equiv.refl I) (horizontal (column a b (Equiv.refl I) v)) i=
      ((a i:ℂ)*(a i:ℂ)) • v i := by
  simp only [row_apply,horizontal_left,horizontal_right,column_left,Equiv.refl_apply,
    Equiv.refl_symm,smul_zero,add_zero,smul_smul]

lemma row_levels_column (a b x : I → ℝ) (hab : ∀ i, a i^2+b i^2=1)
    (v : Fiber I H) (i : I) :
    row a b (Equiv.refl I) (levels x (column a b (Equiv.refl I) v)) i=(x i:ℂ) • v i := by
  simp only [row_apply,levels_left,levels_right,column_left,column_right,Equiv.refl_apply,
    Equiv.refl_symm,smul_smul,← add_smul]
  have he : (a i:ℂ)*(a i:ℂ)+(b i:ℂ)*(b i:ℂ)=1 := by exact_mod_cast (by simpa only [pow_two] using hab i)
  congr 1
  calc
    _ = (x i:ℂ)*((a i:ℂ)*(a i:ℂ)+(b i:ℂ)*(b i:ℂ)) := by ring
    _ = _ := by rw [he,mul_one]

lemma projection_horizontal_compression (a b x : I → ℝ) (hab : ∀ i, a i^2+b i^2=1)
    (ha : ∀ i, a i^2=(1+x i)/2) :
    (projection a b (Equiv.refl I) : Space I H →L[ℂ] Space I H)*horizontal*projection a b (Equiv.refl I) =
      (1/2:ℂ) • (projection a b (Equiv.refl I)*(1+levels x)*projection a b (Equiv.refl I)) := by
  apply ContinuousLinearMap.ext
  intro u
  let v := row a b (Equiv.refl I) u
  change column a b (Equiv.refl I) (row a b (Equiv.refl I) (horizontal (column a b (Equiv.refl I) v))) =
    (1/2:ℂ) • column a b (Equiv.refl I)
      (row a b (Equiv.refl I) ((1+levels x : Space I H →L[ℂ] Space I H) (column a b (Equiv.refl I) v)))
  rw [← map_smul]
  congr 1
  have hcol : row a b (Equiv.refl I) (column a b (Equiv.refl I) v)=v :=
    congrArg (fun T : Fiber I H →L[ℂ] Fiber I H => T v) (row_column a b (Equiv.refl I) hab)
  ext i
  simp only [row_horizontal_column,add_apply,one_apply_eq_self,map_add,
    hcol,PiLp.smul_apply,PiLp.add_apply,row_levels_column a b x hab]
  have he : (a i:ℂ)*(a i:ℂ)=(1/2:ℂ)*(1+(x i:ℂ)) := by
    have hr : a i*a i=(1/2:ℝ)*(1+x i) := by nlinarith [ha i]
    have hh := congrArg (fun t : ℝ => (t : ℂ)) hr
    push_cast at hh
    norm_num at hh
    exact hh
  rw [he]
  module

theorem clock_kernel_horizontal_compression (x : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) :
    (1-q x (Equiv.refl I) : Space I H →L[ℂ] Space I H)*horizontal*(1-q x (Equiv.refl I)) =
      (1/2:ℂ) • ((1-q x (Equiv.refl I))*(1+levels x)*(1-q x (Equiv.refl I))) := by
  have hk : (1-q x (Equiv.refl I) : Space I H →L[ℂ] Space I H)=
      projection (fun i => c (x i)) (fun i => -s (x i)) (Equiv.refl I) :=
    projection_complement _ _ (fun i => coefficients_unit (hx i) (hx1 i))
  rw [hk]
  apply projection_horizontal_compression
  · intro i
    simpa only [neg_sq,add_comm] using coefficients_unit (hx i) (hx1 i)
  · exact fun i => c_sq (hx i)

end SynchronousBinary.ClockCoordinates
