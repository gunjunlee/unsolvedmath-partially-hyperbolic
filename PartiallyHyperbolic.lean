import Mathlib.Data.Complex.Norm
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace UnsolvedMath.PartiallyHyperbolic

open Polynomial Set

/-- The torus automorphism used in the lattice witness. -/
def matrix (R : Type*) [CommRing R] : Matrix (Fin 3) (Fin 3) R :=
  !![0, 0, 1; 1, 0, 1; 0, 1, 0]

theorem matrix_det : (matrix ℤ).det = 1 := by
  rw [Matrix.det_fin_three]
  norm_num [matrix]
  decide

theorem matrix_charpoly (R : Type*) [CommRing R] :
    (matrix R).charpoly = X ^ 3 - X - 1 := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [matrix, Matrix.charmatrix_apply_ne]
  ring

def cubic {K : Type*} [CommRing K] (x : K) : K := x ^ 3 - x - 1

theorem exists_expanding_root : ∃ r : ℝ, 6 / 5 < r ∧ r < 2 ∧ cubic r = 0 := by
  have continuousCubic : Continuous (cubic : ℝ → ℝ) := by
    unfold cubic
    fun_prop
  have h : (0 : ℝ) ∈ cubic '' Icc (6 / 5 : ℝ) 2 :=
    intermediate_value_Icc (by norm_num) continuousCubic.continuousOn
      (by norm_num [cubic])
  obtain ⟨r, hr, hroot⟩ := h
  have hlower : r ≠ 6 / 5 := by
    intro heq
    norm_num [heq, cubic] at hroot
  have hupper : r ≠ 2 := by
    intro heq
    norm_num [heq, cubic] at hroot
  exact ⟨r, lt_of_le_of_ne hr.1 (Ne.symm hlower), lt_of_le_of_ne hr.2 hupper, hroot⟩

theorem unique_real_root {r x : ℝ} (hr : 6 / 5 < r) (hroot : cubic r = 0)
    (hx : cubic x = 0) : x = r := by
  have hfactor : (x - r) * (x ^ 2 + r * x + r ^ 2 - 1) = 0 := by
    unfold cubic at hroot hx
    linear_combination hx - hroot
  have hr2 : (6 / 5 : ℝ) ^ 2 < r ^ 2 := by
    have : 0 < (r - 6 / 5) * (r + 6 / 5) := mul_pos (by linarith) (by linarith)
    nlinarith
  have hquadratic : 0 < x ^ 2 + r * x + r ^ 2 - 1 := by
    nlinarith [sq_nonneg (2 * x + r)]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right (ne_of_gt hquadratic))

theorem other_root_norm {r : ℝ} {z : ℂ} (hr : 6 / 5 < r)
    (hroot : cubic r = 0) (hz : cubic z = 0) (hne : z ≠ (r : ℂ)) :
    ‖z‖ ^ 2 = r⁻¹ ∧ ‖z‖ < 1 := by
  have hrRoot : cubic (r : ℂ) = 0 := by
    unfold cubic at hroot ⊢
    exact_mod_cast hroot
  have hfactor : (z - (r : ℂ)) * (z ^ 2 + (r : ℂ) * z + (r : ℂ) ^ 2 - 1) = 0 := by
    unfold cubic at hrRoot hz
    linear_combination hz - hrRoot
  have hq := (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr hne)
  have him : z.im ≠ 0 := by
    intro hzero
    have hreal : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hzero])
    rw [hreal] at hz
    have hrealRoot : cubic z.re = 0 := by
      unfold cubic at hz ⊢
      exact_mod_cast hz
    exact hne (hreal.trans (by rw [unique_real_root hr hroot hrealRoot]))
  have hqIm : z.im * (2 * z.re + r) = 0 := by
    have h := congrArg Complex.im hq
    simp [pow_two, Complex.mul_im, Complex.sub_im, Complex.add_im] at h
    linear_combination h
  have hre : 2 * z.re + r = 0 := (mul_eq_zero.mp hqIm).resolve_left him
  have hqRe := congrArg Complex.re hq
  simp [pow_two, Complex.mul_re, Complex.sub_re, Complex.add_re] at hqRe
  have hnorm : ‖z‖ ^ 2 = r ^ 2 - 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [congrArg (fun t : ℝ => t * z.re) hre]
  have hinv : r ^ 2 - 1 = r⁻¹ := by
    have hrne : r ≠ 0 := by linarith
    field_simp [hrne]
    unfold cubic at hroot
    nlinarith
  refine ⟨hnorm.trans hinv, ?_⟩
  have hlt : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  nlinarith [norm_nonneg z]

/-- The actual characteristic polynomial has one expanding real root and
all its other roots have norm strictly below one. -/
theorem matrix_spectral_gap :
    ∃ r : ℝ, 1 < r ∧ IsRoot (matrix ℝ).charpoly r ∧
      (∀ x : ℝ, IsRoot (matrix ℝ).charpoly x → x = r) ∧
      ∀ z : ℂ, IsRoot (matrix ℂ).charpoly z → z ≠ (r : ℂ) →
        ‖z‖ ^ 2 = r⁻¹ ∧ ‖z‖ < 1 := by
  obtain ⟨r, hr, _, hroot⟩ := exists_expanding_root
  simp only [matrix_charpoly, Polynomial.IsRoot, eval_sub, eval_pow, eval_X, eval_one]
  exact ⟨r, by linarith, hroot, fun _ hx => unique_real_root hr hroot hx,
    fun _ hz hne => other_root_norm hr hroot hz hne⟩

end UnsolvedMath.PartiallyHyperbolic
