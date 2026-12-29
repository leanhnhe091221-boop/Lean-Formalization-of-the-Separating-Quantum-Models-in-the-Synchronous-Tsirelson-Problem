import SynchronousBinary.Tsirelson.AppendixBForm
import SynchronousBinary.Tsirelson.AppendixBElimination

/-! The four exterior rows, and the exact Schur endpoint form on the window. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.AppendixB.Lattice
open Band Inertia
set_option maxHeartbeats 1200000

variable {x y : Vec}

theorem middle.domain (hx : middle x) : Domain x := by
  apply domain_finite (Finset.Ico (-48:ℤ) 48)
  intro i hi
  simp only [Finset.mem_Ico] at hi
  exact hx i (by omega)

theorem middle.rigidity {a σ : ℤ} {k : ℕ} (hx : middle x)
    (h : Certified a σ k) (hs : σ=1 ∨ σ= -1) (hz : constraints a σ x = 0)
    (he : (σ:ℝ)*energy a σ x = 0) : x = 0 := by
  rw [h.sum_gain x (hx _ (by omega)) (hx _ (by omega)), Finset.mul_sum,
    Finset.sum_eq_zero_iff_of_nonneg (h.row_signed hs x hz)] at he
  have hstep (i : ℕ) (hi : i < 96) (h1 : window x (i+1) = 0)
      (h2 : window x (i+2) = 0) : window x i = 0 := by
    have hs' : (σ:ℝ) ≠ 0 := by rcases hs with rfl|rfl <;> norm_num
    have hg := h.1 ⟨i,hi⟩
    have hc : ((state a σ i).c:ℝ) ≠ 0 := by exact_mod_cast hg.1
    have hd : ((state a σ i).d:ℝ) ≠ 0 := by exact_mod_cast hg.2.1
    have hz' := he i (Finset.mem_range.mpr hi)
    simpa [gain,State.gain,State.row,h1,h2,hs',hc,hd] using hz'
  have hzero (i : ℕ) (hi : i ≤ 96) : window x i = 0 ∧ window x (i+1) = 0 := by
    induction hi using Nat.decreasingInduction with
    | self => exact ⟨hx _ (by norm_num),hx _ (by norm_num)⟩
    | of_succ i hi ih => exact ⟨hstep i hi ih.1 ih.2,ih.1⟩
  ext i
  by_cases hi : i < -48 ∨ 48 ≤ i
  · exact hx i hi
  · have hi' := (hzero (i+48).toNat (by omega)).1
    rw [window,show ((i+48).toNat:ℤ)-48 = i by omega] at hi'
    exact hi'

def leak (x : Vec) (i : ℤ) := if i < -48 ∨ 48 ≤ i then infinite x i else 0

theorem middle.leak_sq (hx : middle x) : Sq (leak x) := by
  apply hx.domain.infinite_sq.less
  intro i
  unfold leak
  split <;> simp

theorem middle.leak_entries (hx : middle x) :
    len (leak x) =
      (89*x (-48)^2 + 25*x (-47)^2 + 25*x 46^2 + 89*x 47^2)/64 -
      (5/4)*(x (-48)*x (-47) + x 46*x 47) := by
  unfold len
  rw [tsum_eq_sum (s := {-50,-49,48,49})]
  · norm_num [leak,infinite,edge]
    rw [hx (-50) (by omega),hx (-51) (by omega),hx (-49) (by omega),hx (-52) (by omega),
      hx 48 (by omega),hx 49 (by omega),hx 50 (by omega), hx 51 (by omega)]
    ring
  · intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    unfold leak
    split
    · simp [infinite,hx i (by omega),hx (i-1) (by omega),hx (i+1) (by omega),
        hx (i-2) (by omega),hx (i+2) (by omega)]
    · norm_num

theorem middle.cross {σ : ℤ} (hx : middle x) (hy : outer σ y) (s : ℝ) :
    dot x y = 0 ∧ dot y (act s x) = dot y (leak x) := by
  constructor
  · unfold dot
    rw [tsum_eq_sum (s := ∅),Finset.sum_empty]
    intro i _
    by_cases h : y i = 0
    · simp [h]
    simp [hx i (hy i h).1]
  · apply tsum_congr
    intro i
    by_cases h : y i = 0
    · simp [h]
    simp [act,leak,(hy i h).1,hx i (hy i h).1]

theorem tsum_window {f : ℤ → ℝ} (hf : middle f) :
    ∑' i, f i = ∑ i ∈ Finset.range 96, f ((i:ℤ)-48) := by
  rw [tsum_eq_sum (s := Finset.Ico (-48:ℤ) 48)]
  · refine Finset.sum_bij' (fun i _ => (i+48).toNat) (fun i _ => (i:ℤ)-48)
      ?_ ?_ ?_ ?_ ?_ <;> intro i hi <;> simp only [Finset.mem_Ico,Finset.mem_range] at hi ⊢
      <;> first | omega | congr 1; omega
  · intro i hi
    simp only [Finset.mem_Ico] at hi
    exact hf i (by omega)

def center (a : ℤ) := (a:ℝ) / 10^15

def siteForm (a σ : ℤ) (x : Vec) (j : ℤ) :=
  x j * (zeta j * x j) + 2 * (x j * (edge j * x (j+1))) +
  2 * (x j * (-(5/8) * x (j+2))) - (center a + σ/20) * x j ^ 2

theorem middle.site_sum (hx : middle x) (a σ : ℤ) :
    (∑ i ∈ Finset.range 96, siteForm a σ x ((i:ℤ)-48)) =
    q (center a) x - (σ:ℝ)/20 * len x := by
  have win (y : Vec) : dot x y = ∑ i ∈ Finset.range 96, x ((i:ℤ)-48) * y ((i:ℤ)-48) :=
    tsum_window (fun i hi => by simp [hx i hi])
  have h := hx.domain
  rw [q,dot_act h h,dot_off h.1 h.1,← dot_self]
  simp only [win,siteForm,fwd,far,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ←Finset.mul_sum,sq]
  ring

def diagPart (i : ℕ) : ℝ := (diagCorrection i : ℝ)/64
def edgePart (i : ℕ) : ℝ := if i = 0 ∨ i = 94 then -(5/4) else 0
def wall (x : Vec) (i : ℕ) :=
  diagPart i * (window x i)^2 + edgePart i * window x i * window x (i+1)

theorem charge_eq (x : Vec) (a σ : ℤ) (i : ℕ) :
    charge a σ x i = (scale:ℝ) * (siteForm a σ x ((i:ℤ)-48) - σ/36 * wall x i) := by
  have hp : ((i:ℤ)-48)%2 = 0 ↔ i%2=0 := by omega
  have h1 : ((i+1:ℕ):ℤ)-48 = (i:ℤ)-48+1 := by omega
  have h2 : ((i+2:ℕ):ℤ)-48 = (i:ℤ)-48+2 := by omega
  simp only [charge,siteForm,wall,diag,first,second,scale,diagPart,edgePart,window,
    center,zeta,edge,hp,h1,h2]
  by_cases he : i%2=0 <;> by_cases hf : i=0 ∨ i=94 <;> norm_num [he,hf] <;> ring

theorem middle.wall_sum (hx : middle x) :
    (∑ i ∈ Finset.range 96, wall x i) = len (leak x) := by
  have ex (i : ℕ) : wall x i =
      (if i = 0 then 89/64*x (-48)^2 - (5/4)*x (-48)*x (-47) else 0) +
      (if i = 1 then 25/64*x (-47)^2 else 0) +
      (if i = 94 then 25/64*x 46^2 - (5/4)*x 46*x 47 else 0) +
      (if i = 95 then 89/64*x 47^2 else 0) := by
    by_cases h : i = 0 ∨ i = 1 ∨ i = 94 ∨ i = 95
    · rcases h with rfl|rfl|rfl|rfl <;>
        norm_num [wall,diagPart,edgePart,diagCorrection,window] <;> ring
    · simp only [not_or] at h
      simp [wall,diagPart,edgePart,diagCorrection,h]
  simp only [ex,Finset.sum_add_distrib,Finset.sum_ite_eq',hx.leak_entries]
  norm_num
  ring

theorem middle.energy_eq (hx : middle x) (a σ : ℤ) :
    energy a σ x = (scale:ℝ) *
      (q (center a) x - (σ:ℝ)/20 * len x - σ/36 * len (leak x)) := by
  simp only [energy,charge_eq,←Finset.mul_sum,Finset.sum_sub_distrib,hx.site_sum,hx.wall_sum]

/-- The index constraint forces a strict sign bound even in the full lattice.
The term involving the coupling is absorbed by one square. -/
theorem endpoint_strict {a σ : ℤ} {k : ℕ} (h : Certified a σ k)
    (hs : σ=1 ∨ σ= -1) (hb : |center a| ≤ 5) (hx : middle x)
    (hz : constraints a σ x = 0) (hy : Domain y) (ho : outer σ y)
    (hne : x+y ≠ 0) : len (x+y)/20 < (σ:ℝ)*q (center a) (x+y) := by
  have hc := hx.cross ho (center a)
  have he := h.signed hs x (hx _ (by omega)) (hx _ (by omega)) hz
  have hp := outer_bound hs hy ho hb
  have hu := len_nonneg ((36*(σ:ℝ)) • y + leak x)
  rw [len_add (hy.1.sm _) hx.leak_sq,len_sm,dot_sm] at hu
  by_contra! hf
  rw [q_add hx.domain hy,len_add hx.domain.1 hy.1,hc.1,hc.2] at hf
  have hzero : (σ:ℝ)*energy a σ x = 0 ∧ len y ≤ 0 := by
    have hn := len_nonneg y
    rw [hx.energy_eq] at he ⊢
    rcases hs with rfl|rfl <;>
      norm_num [scale] at he hp hu hf ⊢ <;>
      constructor <;> linarith only [he,hp,hu,hf,hn]
  exact hne (by rw [hx.rigidity h hs hz hzero.1,hy.1.eq_zero hzero.2,zero_add])

end SynchronousBinary.Tsirelson.AppendixB.Lattice
