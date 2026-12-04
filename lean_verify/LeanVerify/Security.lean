import LeanVerify.Invariants
namespace LeanVerify
theorem libert_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : libertMint st amt val = none := by
  simp [libertMint, hLock]

theorem libert_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * libertUnitCostWei) : libertMint st amt val = none := by
  unfold libertMint
  simp [Nat.not_le_of_lt hUnder]

theorem libert_zero_owner_rejected (st : ContractState) :
    libertAcceptOwner st 0 = none := by
  simp [libertAcceptOwner]
end LeanVerify
