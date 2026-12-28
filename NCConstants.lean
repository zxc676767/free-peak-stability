import NCEndpoints
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NC
open Dimension ND Ref JS NA NL
variable {n : ℕ} {s u v a b r t x y : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ}

def ceiling (n : ℕ) (s u v : ℝ) :=
  sInf {c | Above (normalized (geometric n s u v)) c}

def floor (n : ℕ) (s u v : ℝ) :=
  sSup {c | Below (normalized (geometric n s u v)) c}

theorem comparison_gap {F : ℝ → ℝ} (ha : Below F a) (hb : Above F b) : a ≤ b := by
  by_contra! h
  obtain ⟨x,hx,hx'⟩ := exists_between h
  obtain ⟨_,hl,hu⟩ := ((ha x hx').and (hb x hx)).exists
  exact (not_le.mpr hl) hu.le

theorem bounds (hn : 2≤n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) :
    let F := normalized (FP.modulus n s)
    0 < floor n s u v ∧ floor n s u v ≤ ceiling n s u v ∧
      Below F (floor n s u v) ∧ Above F (ceiling n s u v) ∧
      (∀ c, Above F c → ceiling n s u v ≤ c) ∧
      (∀ c, Below F c → c ≤ floor n s u v) := by
  have hn' : 0<n := by omega
  let F := normalized (FP.modulus n s)
  let G := normalized (geometric n s u v)
  let A := {c | Below G c}
  let B := {c | Above G c}
  obtain ⟨L,hL,hl⟩ := HI.sharp_lower hn hs
  obtain ⟨U,_,hu⟩ := LU.global_modulus hn' hs
  have ha : L ∈ A := by
    apply (endpoints hn' hs h L).2.1.mp
    intro b hb
    filter_upwards [self_mem_nhdsWithin,hl] with ε he hv
    exact hb.trans_le ((le_div_iff₀ (Real.sqrt_pos.mpr (show 0<ε from he))).mpr hv)
  have hb : U ∈ B := by
    apply (endpoints hn' hs h U).1.mp
    intro b hb
    filter_upwards [self_mem_nhdsWithin] with ε he
    have hp : 0<ε := he
    exact lt_of_le_of_lt ((div_le_iff₀ (Real.sqrt_pos.mpr hp)).mpr (hu ε hp.le)) hb
  have h₁ (a) (h₁ : a∈A) (b) (h₂ : b∈B) : a ≤ b := comparison_gap h₁ h₂

  have hA : BddAbove A := ⟨U,fun _ hx => h₁ _ hx _ hb⟩
  have hB : BddBelow B := ⟨L,fun _ hx => h₁ _ ha _ hx⟩
  have hle : sSup A ≤ sInf B := csSup_le ⟨L,ha⟩
    (fun x hx => le_csInf ⟨U,hb⟩ (h₁ x hx))
  refine ⟨hL.trans_le (le_csSup hA ha),hle,?_,?_,?_,?_⟩
  · intro b hy
    obtain ⟨c,hc,hb'⟩ := exists_lt_of_lt_csSup (s:=A) ⟨L,ha⟩ hy
    exact (endpoints hn' hs h c).2.1.mpr hc b hb'
  · intro b hy
    obtain ⟨c,hc,hb'⟩ := exists_lt_of_csInf_lt (s:=B) ⟨U,hb⟩ hy
    exact (endpoints hn' hs h c).1.mpr hc b hb'
  · exact fun c hc => csInf_le hB ((endpoints hn' hs h c).1.mp hc)
  · exact fun c hc => le_csSup hA ((endpoints hn' hs h c).2.1.mp hc)

theorem convergence_iff (hn : 2≤n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) (c : ℝ) :
    Tendsto (normalized (FP.modulus n s)) (𝓝[>] (0:ℝ)) (𝓝 c) ↔
      floor n s u v = c ∧ ceiling n s u v = c := by
  obtain ⟨_,hle,hl,hu,ha,hb⟩ := bounds hn hs h
  rw [tendsto_order]
  constructor
  · rintro ⟨h₁,h₂⟩
    have h₃ := ha _ h₂
    have h₄ := hb _ h₁
    constructor <;> linarith
  rintro ⟨h₁,h₂⟩
  rw [h₁] at hl
  rw [h₂] at hu
  exact ⟨hl,hu⟩
end Planar.NC
