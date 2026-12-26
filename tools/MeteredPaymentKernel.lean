import MeteredPaymentClass
import MeteredPaymentKernelPaths
import MeteredPaymentKernelRead
import MeteredPaymentKernelCreate
import MeteredPaymentKernelDebit

/-! The original Payment class, including the static obligations, closed
in the Lean kernel. The import needs the generated proof modules from
test_metered_payment_kernel.py. No receipt, trace or static premise is needed. -/
open MeteredPayment MeteredPayment.Progress

namespace MeteredPayment.Original
set_option maxRecDepth 12288

theorem nonpayment_checks : Entries.covered contract := by
  unfold Entries.covered
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨by decide +kernel,MeteredPaymentKernel.Create.good⟩,MeteredPaymentKernel.Read.good⟩

theorem payment_check : recognized contract := MeteredPaymentKernel.Debit.good

/-- Exact instantiation of the original seven-route, all-entries predicate. -/
theorem static_checks : checked :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨MeteredPaymentKernel.constructed,payment_check⟩,nonpayment_checks⟩

/-- A closed consumer theorem, with the same funded and all-witness scopes
as Original.verified. This does not remove the external compiler boundary. -/
theorem closed : Verified := verified static_checks

#print axioms nonpayment_checks
#print axioms payment_check
#print axioms static_checks
#print axioms closed
end MeteredPayment.Original
