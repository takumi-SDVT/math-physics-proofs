import JProof.Regular
import Kourovka.Analytic.FourierTailBounds

noncomputable section
namespace Kourovka.Analytic
open MeasureTheory Set

theorem J_b_eq : Cert.b = A17.b := rfl
theorem J_box_eq : Cert.box = A18.box := rfl
theorem J_L_eq : Cert.L = L1 := rfl

theorem J_mellin_eq (f g : ℝ → ℝ) (hg : ∀ u, u≤0 → g u=0) :
    Cert.mellin f g = A18.mellin f g := by
  funext x
  unfold Cert.mellin A18.mellin
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s:=Ioi (0:ℝ)) (f:=fun u => g u/u*f (x/u)) (fun u hu => by
      rw [hg u (le_of_not_gt hu),zero_div,zero_mul])]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u _
  ring

theorem J_eta_eq : Cert.eta2 = A18.eta := by
  unfold Cert.eta2 A18.eta
  rw [J_mellin_eq _ _ (fun u hu => by
    unfold Cert.box
    rw [indicator_of_notMem (by intro h; linarith [h.1])])]
  rw [J_box_eq]

theorem J_s_eq : Cert.s = A18.s := by
  unfold Cert.s A18.s
  rw [J_mellin_eq _ _ (fun u hu => Cert.etaZero (by intro h; linarith [h.1]))]
  rw [J_b_eq,J_eta_eq]

#print axioms J_eta_eq
#print axioms J_s_eq
end Kourovka.Analytic
