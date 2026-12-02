import PEqualNP.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.MvPolynomial.Basic

theorem PEqualNP.Outside.L_gct_166 : ∀ (d q : ℕ) (g : Fin q → MvPolynomial (Fin d) ℂ), 1 ≤ q → (∀ j, MvPolynomial.constantCoeff (g j) = 1) → ∑ j, g j = MvPolynomial.C (q : ℂ) → ∃ s : Finset (MvPolynomial (Fin d) ℂ), Ideal.span (s : Set (MvPolynomial (Fin d) ℂ)) = Ideal.span (Set.range fun j => g j - 1) ∧ s.card + 1 ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range g)) := by
  classical
  intro d q g hq hc hs
  let P := MvPolynomial (Fin d) ℂ
  let f := fun j => g j - 1
  let U := Submodule.span ℂ (Set.range f)
  let V := Submodule.span ℂ (Set.range g)
  let _ : Module.Finite ℂ U := Module.Finite.span_of_finite ℂ (Set.finite_range f)
  let _ : Module.Finite ℂ V := Module.Finite.span_of_finite ℂ (Set.finite_range g)
  have oneV : (1 : P) ∈ V := by
    have hm : (∑ j, g j) ∈ V := V.sum_mem (fun j _ => Submodule.subset_span (Set.mem_range_self (f := g) j))
    rw [hs] at hm
    have h := V.smul_mem (q : ℂ)⁻¹ hm
    have nz : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    rw [MvPolynomial.smul_eq_C_mul, ← map_mul, inv_mul_cancel₀ nz, map_one] at h
    exact h
  have incl : U ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact V.sub_mem (Submodule.subset_span (Set.mem_range_self j)) oneV
  have ann (x : P) (hx : x ∈ U) : MvPolynomial.constantCoeff x = 0 := by
    induction hx using Submodule.span_induction with
    | mem y hy => obtain ⟨j,rfl⟩ := hy; simp [f,hc]
    | zero => simp
    | add x y _ _ hx hy => simp [hx,hy]
    | smul c x _ hx =>
      change MvPolynomial.constantCoeff (c • x) = 0
      rw [MvPolynomial.constantCoeff_smul, hx, smul_zero]
  have ltUV : U < V := lt_of_le_of_ne incl (fun eq => by
    have := ann 1 (eq.symm ▸ oneV)
    simp at this)
  let B := Module.finBasis ℂ U
  let val := fun i => (B i : P)
  let s := Finset.univ.image val
  have spanS : U ≤ (Ideal.span (s : Set P)).restrictScalars ℂ := by
    intro x hx
    let J := (Ideal.span (s : Set P)).restrictScalars ℂ
    have hp : (⊤ : Submodule ℂ U) ≤ J.comap U.subtype := by
      rw [← B.span_eq]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Ideal.subset_span (show val i ∈ s from Finset.mem_image_of_mem _ (Finset.mem_univ i))
    exact hp (x := (⟨x,hx⟩ : U)) Submodule.mem_top
  have spanF : U ≤ (Ideal.span (Set.range f)).restrictScalars ℂ := by
    apply Submodule.span_le.mpr
    exact fun _ hx => Ideal.subset_span hx
  refine ⟨s, le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_), ?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact spanF (B i).property
  · rintro _ ⟨j,rfl⟩
    exact spanS (Submodule.subset_span (Set.mem_range_self j))
  · have hcard : s.card ≤ Module.finrank ℂ U := (Finset.card_image_le).trans (by simp)
    have := Submodule.finrank_lt_finrank_of_lt ltUV
    change s.card + 1 ≤ Module.finrank ℂ V
    omega
