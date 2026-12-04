import LeanVerify.Transitions
namespace LeanVerify
def libertSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= libertMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
