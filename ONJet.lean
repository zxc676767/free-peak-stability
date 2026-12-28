import ONPoly

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ON
open Dimension NI ND
variable {n : ℕ} {ι κ : Type} {L : ι → Space n →L[ℝ] ℝ}
  {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}
  {A B W : Set (Space n)}

open Polynomial
variable {P : ℕ → Polynomial ℝ} {Q : Polynomial ℝ} {S : Set ℝ}

/-- Joint convergence of the values and first two derivatives, at
arbitrary moving evaluation points. -/
def Jet (P : ℕ → Polynomial ℝ) (Q : Polynomial ℝ) := ∀ (f : ℕ → ℝ) (t : ℝ), Tendsto f atTop (𝓝 t) →
  Tendsto (fun j => (P j).eval (f j)) atTop (𝓝 (Q.eval t)) ∧
  Tendsto (fun j => (P j).derivative.eval (f j)) atTop (𝓝 (Q.derivative.eval t)) ∧
  Tendsto (fun j => (P j).derivative.derivative.eval (f j)) atTop (𝓝 (Q.derivative.derivative.eval t))

def Limited (P : ℕ → Polynomial ℝ) (S : Set ℝ) :=
  ∀ x∈S, ∃ M : ℝ, ∀ j, |(P j).eval x|≤M

def step (a b : ℝ) (Q : Polynomial ℝ) := C b+(X-C a)*Q

theorem restore (Q : Polynomial ℝ) (a : ℝ) :
    step a (Q.eval a) (Q /ₘ (X-C a))=Q := by
  rw [step,←modByMonic_X_sub_C_eq_C_eval,modByMonic_add_div _ (monic_X_sub_C a)]

theorem step_degree (hd : Q.natDegree≤n) (a b : ℝ) :
    (step a b Q).natDegree≤n+1 := by
  apply (natDegree_add_le ..).trans
  refine max_le (by simp) ((natDegree_mul_le ..).trans ?_)
  rw [natDegree_X_sub_C]
  omega

theorem Jet.step_limit (h : Jet P Q) (a : ℝ) {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 u)) :
    Jet (fun j => step a (b j) (P j)) (step a u Q) := by
  intro f t hf
  obtain ⟨h₀,h₁,h₂⟩ := h f t hf
  have hr := hf.sub_const a
  simp only [step,derivative_add,derivative_mul,derivative_sub,derivative_X,derivative_C,
    zero_add,sub_zero,one_mul,eval_add,eval_C,eval_mul,eval_sub,eval_X]
  exact ⟨hb.add (hr.mul h₀),h₀.add (hr.mul h₁),h₁.add (h₁.add (hr.mul h₂))⟩

theorem Limited.scalar (h : Limited P S) (ha : a∈S) :
    ∃ b : ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun j => (P (φ j)).eval a) atTop (𝓝 b) := by
  obtain ⟨M,hM⟩ := h a ha
  obtain ⟨b,_,φ,hφ,hb⟩ := (show IsCompact (Icc (-M) M) from isCompact_Icc).tendsto_subseq
    (x:=fun j => (P j).eval a)  (fun j => abs_le.mp (hM j))
  exact ⟨b,φ,hφ,hb⟩

theorem Limited.next (h : Limited P S) (ha : a∈S) (φ : ℕ → ℕ) :
    Limited (fun j => P (φ j) /ₘ (X-C a)) (S \ {a}) := by
  rintro x ⟨hx,hx'⟩
  have hu : 0 < |x-a| := abs_pos.mpr (sub_ne_zero.mpr (show x≠a from hx'))
  obtain ⟨M,hM⟩ := h x hx
  obtain ⟨N,hN⟩ := h a ha
  refine ⟨(M+N)/|x-a|,fun j => (le_div_iff₀' hu).mpr ?_⟩
  have he := congrArg (fun p : Polynomial ℝ => p.eval x) (restore (P (φ j)) a)
  simp only [step,eval_add,eval_mul,eval_C,eval_sub,eval_X] at he
  rw [←abs_mul,show (x-a)*(P (φ j) /ₘ (X-C a)).eval x=(P (φ j)).eval x-(P (φ j)).eval a by
    linarith only [he]]
  exact (abs_sub ..).trans (add_le_add (hM _) (hN _))

end Planar.ON
